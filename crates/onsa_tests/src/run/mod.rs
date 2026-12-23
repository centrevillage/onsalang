//! Running the cases and applying the list of pending tests.
//!
//! A case runs through the same driver functions as the CLI command of its
//! mode, and its targets through the build's own entry
//! (`onsa_driver::build_analyzed`, R-89 (3)):
//!
//! - `mode = "parse"`: `parse_only`; the markers are compared with it.
//! - `"check"` / `"test"`: `onsa check`, the analysis and the lowering of
//!   independent units to Core (S-224, `onsa_driver::check_analyzed_with`;
//!   `[test] unlowered` leaves out the E0200 of lowering of the features it
//!   names). When it reports a diagnostic, or the case has no target, the
//!   markers are compared with it and no build runs. Otherwise every target
//!   is built and its diagnostics are compared with the markers that apply to it (no `[targets]`, or
//!   naming it). A target that builds is compared with its golden C and kept
//!   in [`CaseRun::builds`]: the gate items of the C checks compile it with
//!   each compiler and, with `conformance`, run it in both the interpreter
//!   and C ([`crate::ccheck`], Q-07, W1-06). Then the goldens of `onsa dump
//!   --core`, `interface` and `graph`, and in `"test"` every `test` block
//!   (`onsa test`). The host sequences of `[[test.host]]` run on the builds
//!   of their targets ([`crate::host`], K-14).
//! - Every mode but `"none"`: a file without markers is canonical under `fmt`
//!   (with `canonical = false`, fmt changes it into a text that parses and
//!   that it keeps), and the parser's diagnostics match markers
//!   ([`parser_markers`]).
//! - `[test] fixes = N`: the candidates of the check's diagnostics give the
//!   files `<file>.fixK` ([`crate::fixes`]: compared token by token, ignoring
//!   the whitespace tokens); a written `fixes = 0`: no diagnostic has a candidate.
//! - `"check"` / `"test"`: every candidate of every diagnostic of the check,
//!   applied alone and checked again, keeps the contract of §18.1 and the
//!   promises of its `[[test.fix]]` entry ([`crate::fix_contract`], S-236,
//!   W3-17). A candidate of the build or of `onsa test` cannot be checked
//!   again and fails.
//! - Every diagnostic compared with markers follows the rules of diagnostics
//!   (`onsa_syntax::diagnostic_contract`: a required fix and note, edits on
//!   token boundaries that do not overlap). A break is an internal error of
//!   the compiler, which the pending list does not silence (plan D-04).
//!
//! Every Core a case makes comes from the driver's stage functions, which run
//! the Core verifier at their boundaries (R-82); a failure fails the case.
//!
//! An internal error of the compiler (S-67: a panic, a lowering failure that
//! is not an unsupported feature, a Core the verifier rejects) is a problem
//! of its own, [`Problem::Internal`]: the pending list does not silence it,
//! unless a `test-case` entry says `expect = "internal"` (W1-04).
//!
//! The results are kept as structures ([`CaseRun`], [`CaseReport`]): which
//! markers were compared at which stage, and whether the case is pending.

use std::borrow::Cow;
use std::path::Path;
use std::sync::Arc;

use onsa_diag::{Code, Diagnostic, FileId, SourceMap};
use onsa_driver::{Analyzed, BuildError, BuildOutput, Checked, Interface, InternalError, Loaded, LowerError};

use crate::case::{self, Case, Setup};
use crate::fixes::CopyCheck;
use crate::fragment::{GoldenKind, Mode, TestSettings};
use crate::golden::{self, Update};
use crate::{Expected, PanicMark, parse_markers};

mod all;
mod build;
mod flow_reads;
pub mod graph_props;
mod markers;
mod report;
mod test_blocks;
#[cfg(test)]
mod tests;

pub use all::{run_all, run_all_with, run_each, run_heavy, runs_json};
use build::{BuildCtx, build_target, conformance_scope, disk_files, host_not_run, manifest_of_target, run_hosts};
use markers::{canonical, compare, manifest_stage, negative_rules, parser_markers};
pub use report::{CaseReport, Report, reconcile};
use test_blocks::run_tests;

/// The stage a marker was compared at.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Stage {
    /// The manifest's check, before the sources are read (`#~`).
    Manifest,
    Parse,
    Check,
    Build,
    /// `onsa test` before the tests run: E0200 for what the interpreter
    /// cannot run (S-224), in a `mode = "test"` case without targets.
    Test,
}

/// A marker that was compared with the diagnostics of a run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedMarker {
    pub code: Code,
    pub file: String,
    pub line: u32,
    pub stage: Stage,
    /// The target, for the build stage.
    pub target: Option<String>,
    /// A diagnostic of the run matched it.
    pub matched: bool,
}

/// One `test` block of a `mode = "test"` case, identified as `onsa test`
/// identifies it: its module path and its name (§11.8, R-184).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestResult {
    pub module: String,
    pub name: String,
    pub failed: bool,
    pub message: Option<String>,
    /// Marked `//~ TESTFAIL`.
    pub testfail: bool,
    /// Marked `//~ PANIC`.
    pub panic: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Problem {
    /// A `test` block failed without `TESTFAIL` (`<path>::<name>` may list
    /// it). `full` is its full name text (`dsp.voice "decays"`, §11.8).
    TestFailed { full: String, message: String },
    /// The case does not give what it expects (the list may hold it as pending).
    Failed(String),
    /// The case itself is wrong (its fragment, markers or settings): never pending.
    Case(String),
    /// An internal error of the compiler (S-67): pending only by a `test-case`
    /// entry with `expect = "internal"`.
    Internal(String),
    /// A host sequence (K-14, [`crate::host`]) did not give what it must
    /// (`<path>::<name>` may list it). The message names it.
    Host { name: String, message: String },
    /// The harness of the host steps cannot run (no compiler, a file it cannot
    /// write, records it cannot read): never pending.
    Harness(String),
    /// A fix candidate breaks the contract of §18.1 (S-236) or a promise of
    /// its `[[test.fix]]` entry ([`crate::fix_contract`]). Only an entry of
    /// kind `fix-contract` naming `target` silences it (not one of the whole case).
    FixContract { target: String, message: String },
    /// A fix candidate the runner cannot check against the contract (it edits
    /// a file outside the case, it cannot be applied, the check after it ends
    /// in an internal error, its stage is not a check): never pending.
    FixUnchecked(String),
    /// A copy of the text after the candidates (`.fixK`, [`crate::fixes`];
    /// Q-04) differs or is missing, or the guard refused rewriting it
    /// ([`crate::copy_guard`]): never a failure of the contract. A case listed
    /// as a whole does not judge, rewrite or count its copies as a reason to
    /// wait ([`reconcile`] drops them and counts them,
    /// [`Report::unjudged_copies`]); no other entry silences it
    /// (`UPDATE_GOLDEN=1` rewrites it).
    FixCopy(String),
}

impl Problem {
    /// The kind, as the JSON report names it.
    pub fn kind(&self) -> &'static str {
        match self {
            Problem::TestFailed { .. } => "test-failed",
            Problem::Failed(_) => "failed",
            Problem::Case(_) => "case",
            Problem::Internal(_) => "internal",
            Problem::Host { .. } => "host-failed",
            Problem::Harness(_) => "harness",
            Problem::FixContract { .. } => "fix-contract",
            Problem::FixUnchecked(_) => "fix-unchecked",
            Problem::FixCopy(_) => "fix-copy",
        }
    }

    pub fn text(&self) -> String {
        match self {
            Problem::TestFailed { full, message } => format!("test {full} failed: {message}"),
            Problem::Failed(m) => m.clone(),
            Problem::Case(m) => format!("error in the case: {m}"),
            Problem::Internal(m) => m.clone(),
            Problem::Host { message, .. } => message.clone(),
            Problem::Harness(m) => format!("the host steps cannot run: {m}"),
            Problem::FixContract { message, .. } => message.clone(),
            Problem::FixUnchecked(m) => format!("the contract of a fix candidate cannot be checked: {m}"),
            Problem::FixCopy(m) => m.clone(),
        }
    }
}

/// The run of one case.
#[derive(Debug, Clone, Default)]
pub struct CaseRun {
    pub path: String,
    pub mode: Mode,
    /// `false` for `mode = "none"` and for a case that cannot be read.
    pub ran: bool,
    pub checked: Vec<CheckedMarker>,
    pub tests: Vec<TestResult>,
    pub problems: Vec<Problem>,
    /// The targets that built as the case expects (no build marker applies),
    /// for the C checks (Q-07).
    pub builds: Vec<Built>,
    /// The names of the case's host sequences (`[[test.host]]`), run or not.
    pub host_names: Vec<String>,
    /// The host sequences that the run reached (K-14).
    pub hosts: Vec<crate::host::SeqResult>,
    /// Information for the reader (where `ONSA_C_KEEP` kept files).
    pub notes: Vec<String>,
    /// The fix candidates checked against the contract of §18.1, by their
    /// names in `tests/pending.toml` ([`crate::fix_contract`], W3-17).
    pub fix_targets: Vec<String>,
    /// The edits of those candidates whose tokens the check of the minimal
    /// edit compared ([`crate::fix_contract::Checked::edits_compared`]).
    pub edits_compared: usize,
    /// The units after those candidates that held no diagnostic before them
    /// ([`crate::fix_contract::Checked::clean_units`]).
    pub clean_units: usize,
    /// Of a single file, its text and the candidates checked
    /// ([`crate::fix_contract::Checked::single`]).
    pub single: Option<(String, Vec<(onsa_diag::Code, onsa_diag::Fix)>)>,
    /// The copies `.fixK` compared, and those `UPDATE_GOLDEN=1` rewrote or
    /// removed ([`crate::fixes::CopyCheck`]).
    pub fix_copies: usize,
    pub copies_rewritten: Vec<String>,
    /// Those of `copies_rewritten` the guard refused and `UPDATE_GOLDEN=worse`
    /// wrote: `<path> (<what only the new texts report>)`.
    pub copies_forced: Vec<String>,
    /// The candidates K whose copies went through the guard.
    pub copies_guarded: usize,
    /// The flows whose graphs were checked for a cycle of solid edges
    /// (`spec/tools.md` §1.2, [`onsa_driver::graph::check_graphs`]).
    pub graph_flows: usize,
    /// The frames of those graphs, whose properties ([`graph_props`]) were checked.
    pub graph_frames: usize,
}

/// A target of a case that built: its C, for the C checks ([`crate::ccheck`]).
#[derive(Clone)]
pub struct Built {
    pub target: String,
    pub output: Arc<BuildOutput>,
    /// `[test] conformance`: run it in both the interpreter and C.
    pub conformance: bool,
    /// Emitted while the analysis is available, only for c-clang.
    pub(crate) wasm: Option<Result<Vec<u8>, String>>,
}

impl std::fmt::Debug for Built {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Built").field("target", &self.target).field("conformance", &self.conformance).finish()
    }
}

/// The driver's stages that make Core, as the runner calls them. Each runs
/// the Core verifier at its boundary (R-82). The runner uses
/// [`Stages::DRIVER`]; a test gives stages that fail, to check that every
/// failure reaches the problems of the case ([`stage_problem`]).
#[derive(Clone, Copy)]
pub struct Stages {
    pub lower_core: fn(&Analyzed, onsa_driver::Purpose<'_>) -> Result<Checked, LowerError>,
    pub build: fn(&Loaded, &Analyzed, &str) -> Result<BuildOutput, BuildError>,
    /// Of the check of the analysis, not lowered again (S-224).
    pub interface: fn(&SourceMap, &Analyzed, &Checked) -> Result<Interface, LowerError>,
}

impl Stages {
    pub const DRIVER: Stages = Stages {
        lower_core: onsa_driver::lower_for_check,
        build: onsa_driver::build_analyzed,
        interface: onsa_driver::checked_interface,
    };
}

/// A stage that gave no output, other than build diagnostics (those are
/// compared with the markers).
#[derive(Debug, Clone, Copy)]
pub enum StageFailure<'a> {
    /// `interface`, for its golden (the check's `lower_core` goes through
    /// `onsa_driver::check_analyzed_with`).
    Lower(&'a LowerError),
    /// The build of a target.
    Build { target: &'a str, error: &'a BuildError },
}

/// The problem of the case for a failed stage: the one place every arm of
/// the runner turns a stage's failure into a problem (R-82). An internal
/// error (S-67) is [`Problem::Internal`] with its report (for a verifier
/// failure: the stage, the item, the rule and the item's Core).
pub fn stage_problem(sources: &SourceMap, failure: StageFailure<'_>) -> Problem {
    match failure {
        StageFailure::Lower(LowerError::Diagnostics(diags)) => {
            Problem::Failed(format!("lowering failed:\n{}", onsa_diag::to_text(sources, diags).replace('\n', "\n  ")))
        }
        StageFailure::Lower(LowerError::Internal(e)) => internal_problem(sources, e, None),
        StageFailure::Build { target, error: BuildError::Internal { sources, error } } => {
            internal_problem(sources, error, Some(target))
        }
        // The settings of the case itself are wrong.
        StageFailure::Build { target, error: BuildError::Usage(m) } => {
            Problem::Case(format!("build of `{target}`: {m}"))
        }
        StageFailure::Build {
            target,
            error: BuildError::Diagnostics { sources, diagnostics } | BuildError::Manifest { sources, diagnostics, .. },
        } => Problem::Failed(format!(
            "build of `{target}`:\n{}",
            onsa_diag::to_text(sources, diagnostics).replace('\n', "\n  ")
        )),
    }
}

/// The problem of an internal error (S-67), with its report.
pub fn internal_problem(sources: &SourceMap, e: &InternalError, target: Option<&str>) -> Problem {
    let at = target.map(|t| format!("build of `{t}`: ")).unwrap_or_default();
    Problem::Internal(format!("{at}{}", e.render(sources).trim_end().replace('\n', "\n  ")))
}

/// Whether a run makes the host sequences of its cases (K-14, [`crate::host`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostSteps {
    Run,
    /// The C checks and the marker counts only want the builds and the markers.
    Skip,
    /// Skip the host steps and prepare WASM for conformance.
    Conformance,
}

/// How a case runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RunOptions {
    /// Whether the case's golden files and copies are rewritten (`Off` for a pending case).
    pub golden: Update,
    pub host_steps: HostSteps,
}

/// Run one case.
pub fn run_case(root: &Path, case: &Case, opts: RunOptions) -> CaseRun {
    run_case_with(&Stages::DRIVER, root, case, opts)
}

/// What the contract of the candidates found, and the copies of `fixes = N`, in the run.
fn candidates(run: &mut CaseRun, root: &Path, contract: crate::fix_contract::Checked, copies: Option<CopyCheck>) {
    run.fix_targets = contract.targets;
    run.edits_compared = contract.edits_compared;
    run.clean_units = contract.clean_units;
    run.single = contract.single;
    run.problems.extend(contract.problems);
    if let Some(copies) = copies {
        run.problems.extend(copies.problems);
        run.fix_copies = copies.copies;
        run.copies_guarded = copies.guarded;
        run.copies_rewritten = copies.rewritten.iter().map(|p| case::rel_path(root, p)).collect();
        run.copies_forced = copies.forced.iter().map(|(p, f)| format!("{} ({f})", case::rel_path(root, p))).collect();
    }
}

/// [`run_case`] through `stages`: the case's settings and markers
/// ([`validate`]), fmt and the parser on its files ([`canonical_pass`]), the
/// check ([`check_stage`]) or the builds ([`build_stage`]), and the outputs
/// of a check without diagnostics ([`outputs`]).
pub fn run_case_with(stages: &Stages, root: &Path, case: &Case, opts: RunOptions) -> CaseRun {
    let RunOptions { golden: update, host_steps } = opts;
    let hosts = host_steps == HostSteps::Run;
    let mut run = CaseRun { path: case.path.clone(), ..Default::default() };
    let setup = match &case.setup {
        Ok(s) => s,
        Err(e) => {
            run.problems.push(Problem::Case(e.clone()));
            return run;
        }
    };
    run.mode = setup.test.mode;
    run.host_names = setup.test.host.iter().map(|h| h.name.clone()).collect();
    let mut loaded = match Loaded::from_input(setup.input.clone()) {
        Ok(l) => l,
        Err(e) => {
            run.problems.push(Problem::Case(e));
            return run;
        }
    };
    let Some(manifest) = manifest_stage(&mut run, root, case, setup, &loaded, update) else { return run };
    let (on_targets, deferred): (Vec<_>, Vec<_>) = manifest.into_iter().partition(|(_, m)| m.targets.is_some());
    let targets = case::target_names(&loaded);
    let t = &setup.test;
    let Some(CaseMarkers { mut markers, testfails, panics }) = validate(&mut run, t, &loaded, &targets, &on_targets)
    else {
        return run;
    };
    canonical_pass(&mut run, t, &loaded, &markers);

    if t.mode == Mode::Parse {
        match onsa_driver::parse_only(&loaded) {
            Ok(result) => {
                compare(&mut run, &loaded.sources, &markers, &result.diagnostics, Stage::Parse, None);
                // Candidates are checked again only in `check` and `test` (W3-17): one here fails.
                run.problems.extend(crate::fix_contract::unchecked_in_parse(&loaded.sources, &result.diagnostics));
            }
            Err(e) => run.problems.push(internal_problem(&loaded.sources, &e, None)),
        }
        return run;
    }

    let analyzed = match onsa_driver::analyze_loaded(&mut loaded) {
        Ok(a) => a,
        Err(e) => {
            run.problems.push(internal_problem(&loaded.sources, &e, None));
            return run;
        }
    };
    run.problems.extend(unconverted_view(&loaded.sources, &analyzed));
    // The runner's self-tests may change the candidates (`tests::Repo::changing_candidates`).
    #[cfg(test)]
    let analyzed = tests::changed_candidates(root, analyzed);
    let purpose = if t.mode == Mode::Test { onsa_driver::Purpose::Test } else { onsa_driver::Purpose::Check };
    let checked = match onsa_driver::check_analyzed_with(&loaded, &analyzed, |a| (stages.lower_core)(a, purpose)) {
        Ok(c) => Some(c),
        // The builds and the outputs still run, each reporting its own failure.
        Err(e) => {
            run.problems.push(internal_problem(&loaded.sources, &e, None));
            None
        }
    };
    let check = checked.as_ref().map_or(&[][..], Checked::diagnostics);
    // A marker of the manifest without a target cannot be satisfied by a build.
    if check.is_empty() && !deferred.is_empty() {
        compare(&mut run, &loaded.sources, &deferred, check, Stage::Check, None);
        return run;
    }
    markers.extend(deferred);
    let cx = Cx {
        stages,
        root,
        case,
        setup,
        loaded: &loaded,
        analyzed: &analyzed,
        checked: checked.as_ref(),
        targets: &targets,
        update,
        hosts,
    };
    // A `mode = "test"` case without targets that checks compares its markers
    // with what `onsa test` reports before the tests run ([`run_tests`]).
    let test_stage = check.is_empty() && targets.is_empty() && t.mode == Mode::Test;
    if !check.is_empty() || targets.is_empty() {
        if !check_stage(&cx, &mut run, &markers, &on_targets, test_stage) {
            return run;
        }
    } else {
        build_stage(&cx, &mut run, &mut markers, on_targets);
    }
    outputs(&cx, &mut run, &markers, &testfails, &panics, test_stage);
    if host_steps == HostSteps::Conformance && t.conformance {
        for b in &mut run.builds {
            if !b.output.settings.fp_ftz {
                b.wasm = Some(crate::conformance::emit_wasm(&analyzed, &loaded.sources, &b.output));
            }
        }
    }
    run
}

/// The first tail of a value at a view that the types stage left
/// unconverted, in every body, of a function, a test, a `const` and a flow
/// ([`onsa_sema::BodyInfo::unconverted_view_tail`]): a state the lowering
/// cannot be in. A body of no module is one too.
fn unconverted_view(sources: &SourceMap, a: &Analyzed) -> Option<Problem> {
    let an = &a.analysis;
    let at = |(&d, info): (_, &onsa_sema::BodyInfo)| match an.ast(&a.pkg, an.def(d).module) {
        Some(m) => info.unconverted_view_tail(&m.parsed.ast).map(|x| Ok(m.parsed.ast.expr(x).span)),
        None => Some(Err(an.def(d).span)),
    };
    let flows = an.flows.read_all().map(|(d, f)| (d, &f.body));
    let found = an.bodies.read_all().chain(flows).filter_map(at).min()?;
    let (span, message) = match found {
        Ok(s) => (s, "a tail of a value at a view the types stage did not convert (S-1113)"),
        Err(s) => (s, "a checked body of no module"),
    };
    Some(internal_problem(sources, &InternalError::lowering(span, message.into()), None))
}

/// The markers of a case's files ([`validate`]).
struct CaseMarkers {
    /// The markers of diagnostics, each with its file.
    markers: Vec<(FileId, Expected)>,
    /// `//~ TESTFAIL "name"`: the module of the file, and the test.
    testfails: Vec<(String, String)>,
    /// `//~ PANIC "name"`: the module and the file, and the mark.
    panics: Vec<(String, FileId, PanicMark)>,
}

/// The settings of the case against its targets, and the markers of its
/// files. `None`: the case is `mode = "none"`, or has a problem of its own
/// and does not run.
fn validate(
    run: &mut CaseRun,
    t: &TestSettings,
    loaded: &Loaded,
    targets: &[String],
    on_targets: &[(FileId, Expected)],
) -> Option<CaseMarkers> {
    if !targets.is_empty() && matches!(t.mode, Mode::None | Mode::Parse) {
        run.problems.push(Problem::Case(format!("targets need `mode = \"check\"` or `\"test\"` (not {:?})", t.mode)));
    }
    if t.golden.contains(&GoldenKind::C) && targets.is_empty() {
        run.problems.push(Problem::Case("`golden = [\"c\"]` needs a target".into()));
    }
    if t.conformance && targets.is_empty() {
        run.problems.push(Problem::Case("`conformance` needs a target".into()));
    }
    for h in &t.host {
        if !targets.contains(&h.target) {
            run.problems.push(Problem::Case(format!(
                "line {}: host \"{}\": `target = \"{}\"` is not a target of the case",
                h.line, h.name, h.target
            )));
        }
    }

    // Markers of every file of the case (line numbers are per file); read in
    // every mode, so a case that does not run cannot hold a broken marker.
    let mut markers: Vec<(FileId, Expected)> = Vec::new();
    // `//~ TESTFAIL "name"` names a test of the module of its file (R-184).
    let mut testfails: Vec<(String, String)> = Vec::new();
    // `//~ PANIC "name"` too, with the file of its line.
    let mut panics: Vec<(String, FileId, PanicMark)> = Vec::new();
    for (file, segments) in loaded.modules.clone() {
        let module = segments.join(".");
        let f = loaded.sources.file(file);
        match parse_markers(f.text()) {
            Ok(m) => {
                markers.extend(m.expected.into_iter().map(|e| (file, e)));
                testfails.extend(m.testfails.into_iter().map(|name| (module.clone(), name)));
                panics.extend(m.panics.into_iter().map(|p| (module.clone(), file, p)));
            }
            Err(e) => run.problems.push(Problem::Case(format!("{}: bad markers: {e}", f.name()))),
        }
    }
    // The files of the root's `tests/` are not modules (their E0200, §15.1):
    // their diagnostic markers are read; they hold no test to name.
    for &file in &loaded.root_tests {
        let f = loaded.sources.file(file);
        match parse_markers(f.text()) {
            Ok(m) if m.testfails.is_empty() && m.panics.is_empty() => {
                markers.extend(m.expected.into_iter().map(|e| (file, e)));
            }
            Ok(_) => run.problems.push(Problem::Case(format!(
                "{}: `//~ TESTFAIL` and `//~ PANIC` name tests, and a file of the root's tests/ is not a module",
                f.name()
            ))),
            Err(e) => run.problems.push(Problem::Case(format!("{}: bad markers: {e}", f.name()))),
        }
    }
    for (mark, used) in [("TESTFAIL", !testfails.is_empty()), ("PANIC", !panics.is_empty())] {
        if used && t.mode != Mode::Test {
            run.problems.push(Problem::Case(format!(
                "`//~ {mark}` needs `mode = \"test\"` (the case is {:?}); the test blocks do not run",
                t.mode
            )));
        }
    }
    if !run.problems.is_empty() || t.mode == Mode::None {
        return None;
    }
    run.ran = true;
    for (file, m) in markers.iter().chain(on_targets) {
        for name in m.targets.iter().flatten() {
            if !targets.contains(name) {
                run.problems.push(Problem::Case(format!(
                    "{}:{}: the marker names `{name}`, which is not a target of the case",
                    loaded.sources.file(*file).name(),
                    m.line
                )));
            }
        }
    }
    if !run.problems.is_empty() {
        run.ran = false;
        return None;
    }
    Some(CaseMarkers { markers, testfails, panics })
}

/// fmt on the files without markers (canonical, or with `canonical = false`
/// changed by it), and the parser's diagnostics against the markers.
fn canonical_pass(run: &mut CaseRun, t: &TestSettings, loaded: &Loaded, markers: &[(FileId, Expected)]) {
    let unmarked = loaded.modules.iter().filter(|(file, _)| !loaded.sources.file(*file).text().contains("//~")).count();
    if !t.canonical() && unmarked == 0 {
        run.problems.push(Problem::Case(
            "`canonical = false` asks nothing of a case whose files all hold markers (fmt is not asked about them)"
                .into(),
        ));
    }
    // Whether fmt changed some file of the case (`canonical = false` asks it of one at least).
    let mut changed = false;
    for (file, _) in &loaded.modules {
        let f = loaded.sources.file(*file);
        // The parser and fmt run here outside the driver's stages: guard them.
        let r = onsa_driver::guard(|| {
            let mut problems = CaseRun::default();
            let changed = !f.text().contains("//~") && canonical(&mut problems, f.name(), f.text(), t.canonical());
            parser_markers(&mut problems, &loaded.sources, *file, markers);
            (problems.problems, changed)
        });
        match r {
            Ok((p, c)) => {
                run.problems.extend(p);
                changed |= c;
            }
            Err(e) => run.problems.push(internal_problem(&loaded.sources, &e, None)),
        }
    }
    if !t.canonical() && unmarked > 0 && !changed {
        run.problems.push(Problem::Failed(
            "fmt leaves every file of the case unchanged; take `canonical = false` out of the case".into(),
        ));
    }
}

/// What the stages after the analysis of a case read.
struct Cx<'a> {
    stages: &'a Stages,
    root: &'a Path,
    case: &'a Case,
    setup: &'a Setup,
    loaded: &'a Loaded,
    analyzed: &'a Analyzed,
    /// `None`: lowering in the check failed with an internal error.
    checked: Option<&'a Checked>,
    targets: &'a [String],
    update: Update,
    /// Whether the host sequences run ([`HostSteps`]).
    hosts: bool,
}

/// Every candidate, applied alone and checked again (§18.1, S-236, W3-17).
fn of_check(cx: &Cx<'_>, run: &mut CaseRun) {
    let Cx { root, case, setup, loaded, analyzed, update, .. } = *cx;
    let (t, check) = (&setup.test, &analyzed.diagnostics);
    let contract = crate::fix_contract::check(case, setup, loaded, analyzed);
    // A written `fixes = 0` counts the candidates too: none is expected (X-15).
    let copies = t.fixes.map(|n| {
        let guard = |old: &_, new: &_| crate::copy_guard::case(setup, loaded, old, new);
        crate::fixes::compare(&loaded.sources, &disk_files(root, case, setup, loaded), check, n, update, &guard)
    });
    candidates(run, root, contract, copies);
}

/// The check that reports diagnostics, or of a case without targets: its
/// candidates and its markers. `false`: it reports diagnostics, and the
/// case stops here (no build runs, §18.1); but for those `unlowered` leaves
/// out ([`compared`]), after which the graphs are still checked.
fn check_stage(
    cx: &Cx<'_>,
    run: &mut CaseRun,
    markers: &[(FileId, Expected)],
    on_targets: &[(FileId, Expected)],
    test_stage: bool,
) -> bool {
    let Cx { case, setup, loaded, analyzed, checked, targets, hosts, .. } = *cx;
    let t = &setup.test;
    let check = checked.map_or(&[][..], Checked::diagnostics);
    let targeted = markers.iter().filter(|(_, m)| m.targets.is_some()).count();
    of_check(cx, run);
    if checked.is_some() {
        run.problems.extend(crate::fix_contract::unchecked(&loaded.sources, &check[analyzed.diagnostics.len()..]));
    }
    let compared = compared(run, t, checked, check);
    if targeted > 0 {
        run.problems.push(Problem::Case(if targets.is_empty() {
            "markers name targets, but the case has none".into()
        } else {
            format!(
                "markers name targets, but the build stage does not run (check reports {} diagnostics); \
                 a code of the check takes no `[targets]`",
                check.len()
            )
        }));
    }
    // After an internal error of lowering (reported) the check has no diagnostics to compare.
    if !test_stage
        && checked.is_some()
        && markers::compare_in(run, &loaded.sources, markers, &compared, Stage::Check, None, loaded.toml_file())
    {
        negative_rules(run, &case.path, &compared);
    }
    if !check.is_empty() {
        // A build stops on its manifest before the sources (§18.1), whatever the check reports.
        for target in targets {
            manifest_of_target(run, loaded, on_targets, target);
        }
        let golden = !t.golden.is_empty() || !t.golden_graph.is_empty() || t.conformance;
        if golden {
            run.problems.push(Problem::Case("golden files and conformance need a check without diagnostics".into()));
        }
        if hosts {
            let why = format!("the check reports {} diagnostics", check.len());
            for h in &t.host {
                host_not_run(run, h, &why);
            }
        }
        return compared.is_empty() && !golden;
    }
    true
}

/// The diagnostics of the check the markers are compared with: without the
/// E0200 of lowering of the features `[test] unlowered` names, each of which
/// must have one (no key is left when its feature lowers). Not read after
/// an internal error of lowering (reported).
fn compared<'d>(
    run: &mut CaseRun,
    t: &TestSettings,
    checked: Option<&Checked>,
    check: &'d [Diagnostic],
) -> Cow<'d, [Diagnostic]> {
    let (Some(names), Some(_)) = (&t.unlowered, checked) else { return Cow::Borrowed(check) };
    let named =
        |d: &Diagnostic, n: &str| d.stage == onsa_diag::Stage::Build && d.feature.is_some_and(|f| f.name() == n);
    for n in names.iter().filter(|n| !check.iter().any(|d| named(d, n))) {
        run.problems
            .push(Problem::Case(format!("`unlowered` names `{n}`, which lowering does not report; take it out")));
    }
    Cow::Owned(check.iter().filter(|d| !names.iter().any(|n| named(d, n))).cloned().collect())
}

/// The builds of the targets after a check without diagnostics, the
/// candidates of the check or of the manifest's diagnostics a build reports
/// after the sources, and the host sequences.
fn build_stage(
    cx: &Cx<'_>,
    run: &mut CaseRun,
    markers: &mut Vec<(FileId, Expected)>,
    on_targets: Vec<(FileId, Expected)>,
) {
    let Cx { stages, root, case, setup, loaded, analyzed, targets, update, hosts, .. } = *cx;
    let t = &setup.test;
    if t.conformance {
        conformance_scope(run, analyzed);
    }
    markers.extend(on_targets);
    let mut late = Vec::new();
    for target in targets {
        let ctx = BuildCtx { stages, root, case, setup, loaded, analyzed, markers };
        let after = build_target(&ctx, target, update, run);
        late.extend(after.filter(|ds| ds.iter().any(|d| !d.fixes.is_empty())).map(|ds| (target, ds)));
    }
    // The candidates of the manifest's that a build reports after the sources are the case's (`tests/README.md`).
    match &late[..] {
        [] => of_check(cx, run),
        [(target, ds)] if targets.len() == 1 => {
            let contract = crate::fix_contract::check_build(case, setup, loaded, ds, (target, stages.build));
            let copies = t.fixes.zip(markers::manifest_file(root, case, setup, loaded)).map(|(n, file)| {
                let guard = |old: &_, new: &_| crate::copy_guard::manifest(setup, loaded, old, new);
                crate::fixes::compare(&loaded.sources, &[file], ds, n, update, &guard)
            });
            candidates(run, root, contract, copies);
        }
        _ => run.problems.push(Problem::Case(
            "a build reports a candidate of the manifest after the sources, which a case with one target checks".into(),
        )),
    }
    if hosts {
        run_hosts(run, &t.host);
    }
}

/// The check reports nothing: the outputs of the analysis (the goldens of
/// Core, the interface and the graphs), and the tests.
fn outputs(
    cx: &Cx<'_>,
    run: &mut CaseRun,
    markers: &[(FileId, Expected)],
    testfails: &[(String, String)],
    panics: &[(String, FileId, PanicMark)],
    test_stage: bool,
) {
    let Cx { stages, root, case, setup, loaded, analyzed, checked, update, .. } = *cx;
    let t = &setup.test;
    // The check's Core. A case that wants one (a Core
    // golden, `mode = "test"`) has it here but after an internal error of
    // that lowering (reported): `unlowered` needs `mode = "check"`, and a
    // golden stops the case at the check.
    let module = checked.and_then(Checked::core);
    let gold = |run: &mut CaseRun, rel: String, actual: &str| {
        if let Some(p) = golden::compare(root, &rel, actual, update) {
            run.problems.push(Problem::Failed(p));
        }
    };
    if t.golden.contains(&GoldenKind::Core)
        && let Some(m) = module
    {
        // A test may also have a golden for `dump --core`, which binds soft only for constants.
        let dump = |run: &mut CaseRun, m| gold(run, golden::core_path(&case.name), &onsa_core::dump(m));
        if t.mode != Mode::Test || m.soft.is_empty() {
            dump(run, m);
        } else {
            match onsa_driver::lower_evaluated(analyzed, onsa_driver::Purpose::Dump) {
                Ok(plain) => dump(run, &plain),
                Err(e) => run.problems.push(stage_problem(&loaded.sources, StageFailure::Lower(&e))),
            }
        }
    }
    // After an internal error of lowering (reported) there is no check to make it of.
    if t.golden.contains(&GoldenKind::Interface)
        && let Some(checked) = checked
    {
        match (stages.interface)(&loaded.sources, analyzed, checked) {
            Ok(iface) => {
                gold(run, golden::interface_path(&case.name), &onsa_driver::render_text(&iface));
                // The JSON form must parse and name the package.
                match serde_json::from_str::<serde_json::Value>(&onsa_driver::render_json(&iface)) {
                    Ok(json) if json["package"] == loaded.name.as_str() => {}
                    Ok(json) => {
                        run.problems.push(Problem::Failed(format!("interface JSON names package {}", json["package"])))
                    }
                    Err(e) => run.problems.push(Problem::Failed(format!("interface JSON does not parse: {e}"))),
                }
            }
            Err(e) => run.problems.push(stage_problem(&loaded.sources, StageFailure::Lower(&e))),
        }
    }
    // No graph has a cycle of solid edges (spec/tools.md §1.2), of every flow.
    match onsa_driver::graph::check_graphs(analyzed) {
        Ok(check) => {
            run.graph_flows = check.flows;
            let problems = flow_reads::check(loaded, analyzed, check.flows);
            run.problems.extend(problems.into_iter().map(Problem::Failed));
            run.problems.extend(check.problems.into_iter().map(|p| Problem::Failed(format!("graph: {p}"))));
            // The properties of the text (spec/tools.md §1.1, §1.3), and the flows complete against those drawn.
            let found = graph_props::check(analyzed, check.flows);
            run.graph_frames = found.frames;
            run.problems.extend(found.problems.into_iter().map(|p| Problem::Failed(format!("graph: {p}"))));
        }
        Err(e) => run.problems.push(internal_problem(&loaded.sources, &e, None)),
    }
    for flow in &t.golden_graph {
        match onsa_driver::graph(analyzed, flow, None) {
            Ok(dot) => gold(run, golden::graph_path(&case.name, flow), &dot),
            Err(onsa_driver::GraphError::Usage(e)) => {
                run.problems.push(Problem::Failed(format!("graph `{flow}`: {e}")))
            }
            Err(onsa_driver::GraphError::Internal(e)) => run.problems.push(internal_problem(&loaded.sources, &e, None)),
        }
    }
    if t.mode == Mode::Test
        && let Some(m) = module
    {
        let stage_markers: &[(FileId, Expected)] = if test_stage { markers } else { &[] };
        run_tests(run, &case.path, &loaded.sources, m, stage_markers, testfails, panics);
    }
    // One name space: an entry `<path>::<name>` names a test or a host sequence.
    for h in &t.host {
        if run.tests.iter().any(|x| x.name == h.name) {
            run.problems.push(Problem::Case(format!(
                "line {}: host \"{}\": a `test` block has the same name (an entry `<path>::<name>` of \
                 tests/pending.toml names one of them)",
                h.line, h.name
            )));
        }
    }
}
