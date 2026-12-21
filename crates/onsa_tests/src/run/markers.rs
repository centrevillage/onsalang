//! The markers against the diagnostics, and the fmt and parser checks of a file.

use std::fmt::Write as _;

use onsa_diag::{Code, Diagnostic, FileId, SourceMap};

use crate::Expected;

use onsa_driver::{Loaded, ManifestForm};

use super::{CaseRun, CheckedMarker, Problem, Stage, candidates};
use crate::case::{Case, Setup};
use crate::fragment::{GoldenKind, Mode, TestSettings};
use crate::golden::Update;

/// Compare the markers with the diagnostics, record every marker compared,
/// and report a difference. Whether they match. Every diagnostic is also
/// checked against the rules of diagnostics (a break is an internal error).
pub(super) fn compare(
    run: &mut CaseRun,
    sources: &SourceMap,
    expected: &[(FileId, Expected)],
    actual: &[Diagnostic],
    stage: Stage,
    target: Option<&str>,
) -> bool {
    compare_in(run, sources, expected, actual, stage, target, None)
}

/// [`compare`], where `toml` is the file `onsa.toml` (not Onsa, for the rules of diagnostics).
pub(super) fn compare_in(
    run: &mut CaseRun,
    sources: &SourceMap,
    expected: &[(FileId, Expected)],
    actual: &[Diagnostic],
    stage: Stage,
    target: Option<&str>,
    toml: Option<FileId>,
) -> bool {
    let actual_pos: Vec<(FileId, Code, u32, u32)> = actual
        .iter()
        .map(|d| {
            let lc = sources.file(d.span.file).line_col(d.span.start);
            (d.span.file, d.code, lc.line, lc.col)
        })
        .collect();
    for p in onsa_syntax::diagnostic_contract(sources, actual, toml) {
        run.problems.push(Problem::Internal(format!("a diagnostic breaks the rules of diagnostics (plan D-04): {p}")));
    }
    let mut used = vec![false; actual_pos.len()];
    // Markers with a column first, so a marker without one cannot take their diagnostic.
    let mut order: Vec<usize> = (0..expected.len()).collect();
    order.sort_by_key(|&i| expected[i].1.col.is_none());
    let mut all = true;
    let mut matched = vec![false; expected.len()];
    for i in order {
        let (f, e) = &expected[i];
        let hit = actual_pos.iter().enumerate().position(|(k, (af, code, line, col))| {
            !used[k] && af == f && *code == e.code && *line == e.line && e.col.is_none_or(|c| c == *col)
        });
        match hit {
            Some(k) => {
                used[k] = true;
                matched[i] = true;
            }
            None => all = false,
        }
    }
    for (i, (f, e)) in expected.iter().enumerate() {
        run.checked.push(CheckedMarker {
            code: e.code,
            file: sources.file(*f).name().to_string(),
            line: e.line,
            stage,
            target: target.map(str::to_string),
            matched: matched[i],
        });
    }
    let ok = all && used.iter().all(|u| *u);
    if !ok {
        let render_e = |(f, e): &(FileId, Expected)| {
            let col = e.col.map(|c| format!(":{c}")).unwrap_or_default();
            format!("{}@{}:{}{col}", e.code.as_str(), sources.file(*f).name(), e.line)
        };
        let render_a = |(f, code, line, col): &(FileId, Code, u32, u32)| {
            format!("{}@{}:{line}:{col}", code.as_str(), sources.file(*f).name())
        };
        let mut msg = match target {
            Some(t) => format!("the build of `{t}` differs from the markers\n"),
            None => format!("the {stage:?} diagnostics differ from the markers\n").to_lowercase(),
        };
        let none = |v: Vec<String>| if v.is_empty() { "(none)".to_string() } else { v.join(" ") };
        let _ = writeln!(msg, "  expected: {}", none(expected.iter().map(render_e).collect()));
        let _ = writeln!(msg, "  actual:   {}", none(actual_pos.iter().map(render_a).collect()));
        let _ = write!(msg, "  {}", onsa_diag::to_text(sources, actual).replace('\n', "\n  "));
        run.problems.push(Problem::Failed(msg.trim_end().to_string()));
    }
    ok
}

/// The manifest's diagnostics against its `#~` markers, in every mode and
/// before anything else reads the package (`tests/README.md`): a manifest
/// without markers expects none. `None`: the run stops here, as the manifest
/// has diagnostics or markers without a target (a command stops on them
/// before the sources, §18.1), and then a `//~` in a file of the case is an
/// error of the case. Else the markers of builds and of the deferred check of plugin flows.
/// The candidates of its diagnostics are checked as those of the check, with
/// their copies beside the manifest's file ([`crate::fix_contract::check_manifest`]).
pub(super) fn manifest_stage(
    run: &mut CaseRun,
    root: &std::path::Path,
    case: &Case,
    setup: &Setup,
    loaded: &Loaded,
    update: Update,
) -> Option<Vec<(FileId, Expected)>> {
    let (Some(source), Some(read)) = (&setup.input.manifest, &loaded.manifest) else { return Some(Vec::new()) };
    let (targeted, markers): (Vec<_>, Vec<_>) = match crate::parse_manifest_markers(&source.text) {
        Ok(m) => m.into_iter().partition(|m| m.targets.is_some()),
        Err(e) => {
            run.problems.push(Problem::Case(format!("{}: bad markers: {e}", source.path)));
            return None;
        }
    };
    let t = &setup.test;
    let c = [("a `#~` without a target", !markers.is_empty()), ("`golden` \"c\"", t.golden.contains(&GoldenKind::C))];
    let c = c.into_iter().chain([("`conformance`", t.conformance), ("`[[test.host]]`", !t.host.is_empty())]);
    for (what, _) in c.filter(|(_, set)| *set && !targeted.is_empty()) {
        run.problems.push(Problem::Case(format!(
            "{}: a `#~` names a target, whose build stops before its C, and the case has {what}",
            source.path
        )));
    }
    let actual = &read.diagnostics;
    // A plugin flow can fail only after the sources check (S-641).
    let deferred = matches!(t.mode, Mode::Check | Mode::Test) && !read.manifest.plugins.is_empty();
    if actual.is_empty() && (markers.is_empty() || deferred) {
        return run.problems.is_empty().then(|| targeted.into_iter().chain(markers).map(|m| (read.file, m)).collect());
    }
    let later = after_the_sources(&setup.test);
    if !later.is_empty() {
        run.problems.push(Problem::Case(format!(
            "{}: the manifest stops the commands before the sources, and `[test]` asks what comes after them: {}",
            source.path,
            later.join(", ")
        )));
    }
    let files = loaded.modules.iter().map(|(f, _)| *f).chain(loaded.root_tests.iter().copied());
    if let Some(f) = files.map(|f| loaded.sources.file(f)).find(|f| f.text().contains("//~")) {
        run.problems.push(Problem::Case(format!(
            "{}: holds `//~`, but the manifest stops the commands before the sources (its markers `#~`)",
            f.name()
        )));
    }
    if run.problems.is_empty() {
        run.ran = run.mode != Mode::None;
        let expected: Vec<(FileId, Expected)> = markers.into_iter().map(|m| (read.file, m)).collect();
        if compare_in(run, &loaded.sources, &expected, actual, Stage::Manifest, None, loaded.toml_file()) {
            negative_rules(run, &case.path, actual);
        }
        let copies = setup.test.fixes.zip(manifest_file(root, case, setup, loaded)).map(|(n, file)| {
            let guard = |old: &_, new: &_| crate::copy_guard::manifest(setup, loaded, old, new);
            crate::fixes::compare(&loaded.sources, &[file], actual, n, update, &guard)
        });
        candidates(run, root, crate::fix_contract::check_manifest(case, setup, loaded), copies);
    }
    None
}

/// The manifest's file of a case and where it is on disk: `onsa.toml`, or
/// the file of a fragment (the copies of its candidates are beside it).
pub(super) fn manifest_file(
    root: &std::path::Path,
    case: &Case,
    setup: &Setup,
    loaded: &Loaded,
) -> Option<(FileId, std::path::PathBuf)> {
    let (source, read) = (setup.input.manifest.as_ref()?, loaded.manifest.as_ref()?);
    let disk = match read.form {
        ManifestForm::File => root.join(&case.path).join(&source.path),
        ManifestForm::Fragment => root.join(&case.path),
    };
    Some((read.file, disk))
}

/// The settings of `[test]` compared after the sources are read
/// (`tests/README.md`), which a case the manifest stops never reaches
/// (`fixes` and `[[test.fix]]` are of the manifest's candidates there).
fn after_the_sources(t: &TestSettings) -> Vec<&'static str> {
    [
        ("`mode = \"test\"`", t.mode == Mode::Test),
        ("`golden`", !t.golden.is_empty()),
        ("`golden_graph`", !t.golden_graph.is_empty()),
        ("`conformance`", t.conformance),
        ("`[[test.host]]`", !t.host.is_empty()),
    ]
    .into_iter()
    .filter_map(|(name, set)| set.then_some(name))
    .collect()
}

/// A code only the syntax stage reports: its markers come from the parser alone.
fn syntax_only(c: Code) -> bool {
    c.stages() == [onsa_diag::Stage::Syntax]
}

/// The diagnostics of the parser alone (before the later stages; one per
/// unit, as `check` chooses, `onsa_driver::reduce`) against the markers of the
/// file: each one
/// matches a marker of its line and code, and every marker of a code only
/// the syntax stage reports is one of them. Markers of a code that later
/// stages report too (E0020, E0408, ...) are compared by the check only.
pub(super) fn parser_markers(run: &mut CaseRun, sources: &SourceMap, file: FileId, markers: &[(FileId, Expected)]) {
    let f = sources.file(file);
    let parsed = onsa_syntax::parse(file, f.text());
    let reduced = onsa_driver::reduce::per_unit([(file, &parsed.units)], parsed.diagnostics.clone()).diagnostics;
    let mut actual: Vec<(u32, Code)> = reduced.iter().map(|d| (f.line_col(d.span.start).line, d.code)).collect();
    let mut expected: Vec<(u32, Code)> =
        markers.iter().filter(|(mf, _)| *mf == file).map(|(_, m)| (m.line, m.code)).collect();
    expected.sort();
    actual.sort();
    // Each parser diagnostic takes a marker of its line and code.
    let mut free = expected.clone();
    let mut unmatched = Vec::new();
    for a in &actual {
        match free.iter().position(|e| e == a) {
            Some(i) => {
                free.remove(i);
            }
            None => unmatched.push(*a),
        }
    }
    let missing: Vec<(u32, Code)> = free.into_iter().filter(|(_, c)| syntax_only(*c)).collect();
    if !unmatched.is_empty() || !missing.is_empty() {
        let show = |v: &[(u32, Code)]| {
            if v.is_empty() {
                "(none)".to_string()
            } else {
                v.iter().map(|(l, c)| format!("{}@{l}", c.as_str())).collect::<Vec<_>>().join(" ")
            }
        };
        run.problems.push(Problem::Failed(format!(
            "{}: the parser's diagnostics differ from the markers\n  without a marker: {}\n  markers of syntax-only codes the parser does not report: {}\n  {}",
            f.name(),
            show(&unmatched),
            show(&missing),
            onsa_diag::to_text(sources, &reduced).replace('\n', "\n  ")
        )));
    }
}

/// A file without markers is already canonical: `fmt` leaves it unchanged
/// and is idempotent (M1, T1-9). A case that says `canonical = false` (a line
/// break fmt moves, W3-11) is not compared with the normal form, and only
/// that: fmt takes it, its output parses with no diagnostic and is taken
/// again unchanged, and fmt changes one of the files of the case at least
/// (else the setting is to go; the caller judges it from the result: whether
/// fmt changed this file). That the output is the program of the input is
/// checked by `onsa_syntax::format` itself (R-204, `spec/tools.md`
/// §3.5); a failed check is a problem of the case.
pub(super) fn canonical(run: &mut CaseRun, name: &str, text: &str, normal: bool) -> bool {
    // `of` names the input of the format that failed: the file, or fmt's own output.
    let unverified = |of: &str, text: &str, d: &onsa_syntax::diff::Difference| {
        let line = text[..d.at.start as usize].matches('\n').count() + 1;
        Problem::Failed(format!("{name}: fmt changes the program of {of}: {} (line {line})", d.place))
    };
    let parsed = onsa_syntax::parse(FileId(0), text);
    let out = match onsa_syntax::format(&parsed, text) {
        Ok(out) => out,
        Err(onsa_syntax::fmt::FormatError::Syntax) => {
            run.problems.push(Problem::Failed(format!("{name}: fmt refused it (diagnostics)")));
            return false;
        }
        Err(onsa_syntax::fmt::FormatError::Unverified(d)) => {
            run.problems.push(unverified("the file", text, &d));
            return true;
        }
    };
    if normal && out != text {
        run.problems.push(Problem::Failed(format!("{name}: fmt changes it\n{}", first_diff(text, &out))));
        return true;
    }
    let again = onsa_syntax::parse(FileId(0), &out);
    if !normal && !again.diagnostics.is_empty() {
        run.problems.push(Problem::Failed(format!("{name}: the output of fmt does not parse\n{out}")));
        return true;
    }
    match onsa_syntax::format(&again, &out) {
        Ok(twice) if twice == out => {}
        Err(onsa_syntax::fmt::FormatError::Unverified(d)) => run.problems.push(unverified("its own output", &out, &d)),
        _ => run.problems.push(Problem::Failed(format!("{name}: fmt is not idempotent on it"))),
    }
    out != text
}

fn first_diff(a: &str, b: &str) -> String {
    let (al, bl): (Vec<&str>, Vec<&str>) = (a.lines().collect(), b.lines().collect());
    for i in 0..al.len().max(bl.len()) {
        let x = al.get(i).copied().unwrap_or("<eof>");
        let y = bl.get(i).copied().unwrap_or("<eof>");
        if x != y {
            return format!("  line {}:\n  - {x}\n  + {y}", i + 1);
        }
    }
    String::from("  (no line diff; whitespace at end?)")
}

/// T2-12: every diagnostic of a negative example carries the offending source
/// (`found`, §18.1), but one whose main range is empty: there `found` is not
/// given (§18.1: an empty range or one of blanks has none; a line that ends
/// where it cannot is reported at the end of its code, W3-06). Whether a code
/// needs a fix candidate is the registry's (`Code::fix_rule`), checked on
/// every diagnostic by [`compare`].
pub(super) fn negative_rules(run: &mut CaseRun, path: &str, diags: &[Diagnostic]) {
    if !path.contains("negative") {
        return;
    }
    for d in diags.iter().filter(|d| lacks_found(d)) {
        run.problems.push(Problem::Failed(format!("{} at {} has no `found` text", d.code.as_str(), d.span.start)));
    }
}

/// The diagnostic has a main range with text but no `found` ([`negative_rules`]).
pub(super) fn lacks_found(d: &Diagnostic) -> bool {
    !d.span.is_empty() && d.found.as_deref().is_none_or(str::is_empty)
}
