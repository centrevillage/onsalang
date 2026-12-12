//! The net of the candidates of a parenthesized input (W8-23 H-1; §3.1, §18.1): a pair of parentheses that only
//! groups, put around an expression whose start or end is within [`NEAR`] bytes of an end of an edit of a candidate
//! of a case, leaves the candidates of the copy that have the code and the title of that candidate (its parentheses
//! taken out) and an edit near the expression keeping the contract of §18.1 when the candidate of the case keeps it.
//! The judge of the contract is the one of the cases and of `onsa_cases --fix-contract`
//! ([`onsa_tests::fix_contract::check_candidate`]): a candidate that leaves `(x` or a `()` with the error kept breaks
//! it, whether or not the syntax stage sees it.
//!
//! The candidates are those the run of the cases checked in single files ([`onsa_tests::run::CaseRun::single`]), so
//! the net checks no case but its copies: of each `(code, title)`, [`PER_KEY`] sites drawn from [`SEED`], and the
//! sites of [`ROOTS`]. The sites are those of the net of the redundant parentheses
//! ([`super::redundant_parens::sites`]). The whole sweep stays the break side's (`fixsweep.py`).

use std::collections::BTreeMap;

use onsa_diag::{Code, Fix};
use onsa_tests::fix_contract::{TextCheck, check_candidate, check_text};
use onsa_tests::run::Report;

use super::redundant_parens::{Site, mix, sites};

const SEED: u64 = 823;
/// The sites drawn of each `(code, title)`.
const PER_KEY: usize = 2;
/// How near an end of an edit the start or the end of the expression is, in bytes.
const NEAR: usize = 2;

/// The roots of H-1 (`target/notes/228/w823/h1adv_report.md`), each at a site of a case: the case, the family of the
/// site, the start of its text, the code of the candidate, and the root.
const ROOTS: &[(&str, &str, &str, &str, &str)] = &[
    ("tests/spec/fixes/e0821_at_expression.onsa", "cast", "x", "E0821", "1 the clock taken off"),
    ("tests/spec/negative/e0806_right_operand.onsa", "stmt", "match x > 0.0", "E0806", "1 a new `let`"),
    ("tests/spec/fixes/e0503_reread_candidate_kept.onsa", "stmt", "0", "E0503", "1 the last item"),
    ("tests/spec/negative/fixed_str_write_to_neg.onsa", "arg", "out", "E0703", "1 `inout`"),
    ("tests/spec/fixes/e0418_joined_reread_kept.onsa", "prefix", "n", "E0418", "1 the line joined"),
    ("tests/spec/fixes/e0418_joined_reread_kept.onsa", "stmt", "-n", "E0418", "2 `(-x)` joined"),
    ("tests/spec/flow_clock/e0815_event_delay_slow_candidates_clean.onsa", "binop", "m.note", "E0815", "3 `at`"),
    ("tests/spec/types/type_args_prelude_qualified.onsa", "recv", "Option::[I32]", "E0302", "4 take off"),
    // W8-18 C4: the forms of a candidate at the edge of a form, in the text that `tests/spec/*/paren_range_*.onsa` has with no pair.
    ("tests/spec/fixes/paren_range_type_clock.onsa", "ptype", "F32", "E0821", "R-571 the clock of a parameter"),
    ("tests/spec/fixes/paren_range_type_clock.onsa", "rtype", "F32", "E0821", "R-571 the clock of a result"),
    ("tests/spec/fixes/paren_range_if_match_tilde.onsa", "stmt", "if~ c { x }", "E0812", "the `~` of an `if~`"),
    ("tests/spec/fixes/paren_range_if_match_tilde.onsa", "let", "if c { lp~(x) }", "E0811", "the `~` after `if`"),
    (
        "tests/spec/flow/paren_range_delay_one.onsa",
        "stmt",
        "delay~(x, 1)",
        "E0807",
        "the name and the length of a `delay~` of 1",
    ),
    (
        "tests/spec/fixes/paren_range_unit_variant.onsa",
        "stmt",
        "E.V()",
        "E0412",
        "the parentheses of a unit variant called",
    ),
    (
        "tests/spec/fixes/paren_range_type_args_square.onsa",
        "indexbase",
        "Wrap",
        "E0020",
        "the `::` of the type arguments of a name",
    ),
    ("tests/spec/flow/paren_range_feedback_caret.onsa", "arg", "^y", "E0020", "the `^` of a name visible in a delay"),
    ("tests/spec/fixes/paren_range_cast_candidates.onsa", "stmt", "a as I32", "E0411", "an `as` that is no conversion"),
];

/// A candidate: the code of its diagnostic and its title, its parentheses taken out.
type Key = (Code, String);

fn key(code: Code, fix: &Fix) -> Key {
    (code, fix.title().replace(['(', ')'], ""))
}

/// Whether an edit of `fix` has an end within [`NEAR`] bytes of the start or the end of `at`.
fn near(fix: &Fix, at: (usize, usize)) -> bool {
    let near = |x: usize, y: u32| x.abs_diff(y as usize) <= NEAR;
    fix.edits().iter().any(|e| [e.span.start, e.span.end].iter().any(|&y| near(at.0, y) || near(at.1, y)))
}

/// Whether the candidates of `key` of `run` near `at` keep the contract: none when `run` has no such candidate.
fn keeps(run: &TextCheck, key: &Key, at: (usize, usize)) -> Option<Result<(), String>> {
    let mut found = None;
    for d in &run.analyzed.diagnostics {
        for fix in d.fixes.iter().filter(|f| self::key(d.code, f) == *key && near(f, at)) {
            let problems = check_candidate(run, d, fix).map_or_else(|e| vec![e], |c| c.problems);
            found = Some(match problems.first() {
                Some(p) => Err(p.lines().next().unwrap_or_default().to_string()),
                None => found.unwrap_or(Ok(())),
            });
        }
    }
    found
}

/// The single files whose candidates the run checked: their paths, texts and candidates.
type Files<'r> = Vec<(&'r str, &'r str, &'r [(Code, Fix)])>;

/// The copies to compare: the file, the site and the key of the candidate.
fn draw(files: &Files) -> Vec<(usize, Site, Key)> {
    let found = onsa_tests::single_files::on_stacks(files.len(), |i| sites(files[i].1));
    let (mut out, mut keys) = (Vec::new(), BTreeMap::<Key, Vec<(usize, Site)>>::new());
    for (i, all) in found.into_iter().enumerate() {
        let (path, text, candidates) = files[i];
        for (code, fix) in candidates {
            let k = key(*code, fix);
            for s in all.iter().filter(|s| near(fix, s.at)) {
                let named = |r: &&(&str, &str, &str, &str, &str)| {
                    r.0 == path && r.1 == s.family && r.3 == code.as_str() && text[s.at.0..].starts_with(r.2)
                };
                if ROOTS.iter().any(|r| named(&r)) {
                    out.push((i, s.clone(), k.clone()));
                }
                keys.entry(k.clone()).or_default().push((i, s.clone()));
            }
        }
    }
    for r in ROOTS {
        let named = |(i, _, k): &(usize, Site, Key)| files[*i].0 == r.0 && k.0.as_str() == r.3;
        assert!(out.iter().any(named), "the root {} at {}: no site", r.4, r.0);
    }
    for (k, list) in keys {
        let (h, n) = (format!("{k:?}").bytes().fold(mix(SEED), |h, b| mix(h ^ u64::from(b))), list.len());
        out.extend((0..PER_KEY.min(n)).map(|j| {
            let (i, s) = list[(h as usize + j * n / PER_KEY) % n].clone();
            (i, s, k.clone())
        }));
    }
    out.sort_by(|a, b| (a.0, a.1.at, &a.2).cmp(&(b.0, b.1.at, &b.2)));
    out.dedup_by(|a, b| (a.0, a.1.at, &a.2) == (b.0, b.1.at, &b.2));
    out
}

/// A pair of redundant parentheses near an edit of a candidate does not make it break the contract of §18.1: what
/// is broken, a line each, and a line of the counts.
pub(super) fn check(report: &Report) -> (Vec<String>, String) {
    let started = std::time::Instant::now();
    let files: Files = (report.cases.iter())
        .filter_map(|c| c.run.single.as_ref().map(|(text, list)| (c.run.path.as_str(), text.as_str(), &list[..])))
        .collect();
    let copies = draw(&files);
    let found = onsa_tests::single_files::on_stacks(copies.len(), |c| {
        let ((path, text, _), s, k) = (&files[copies[c].0], &copies[c].1, &copies[c].2);
        let (before, inner, after) = (&text[..s.at.0], &text[s.at.0..s.at.1], &text[s.at.1..]);
        let copy = format!("{before}({inner}){after}");
        if onsa_syntax::parse(onsa_diag::FileId(0), &copy).syntax_errors() {
            return None;
        }
        let theirs = check_text(text).ok().and_then(|run| keeps(&run, k, s.at));
        let ours = check_text(&copy).map_or_else(|e| Some(Err(e)), |run| keeps(&run, k, (s.at.0, s.at.1 + 2)));
        let line = before.matches('\n').count() + 1;
        Some(match (theirs, ours) {
            (Some(Ok(())), Some(Err(e))) => Some(format!("{path}:{line} {} `{}` `({inner})`: {e}", k.0.as_str(), k.1)),
            _ => None,
        })
    });
    let syntax = found.iter().filter(|f| f.is_none()).count();
    let mut broken: Vec<String> = found.into_iter().flatten().flatten().collect();
    if copies.len() - syntax < 50 {
        broken.push(format!("{} copies compared, fewer than 50", copies.len() - syntax));
    }
    let counts = format!(
        "paren-fix-net: {} copies of {} files ({syntax} of a syntax error) in {:?}",
        copies.len() - syntax,
        files.len(),
        started.elapsed()
    );
    (broken, counts)
}
