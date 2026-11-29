//! The net (a) of the order of evaluation (W8-03 C1): the Core normalized
//! and the Core lowered without the stage (`LowerOptions::skip_normalize`)
//! run the tests of a case of `mode = "test"` to the same records (each
//! test's full name, and of a failure its message, position, calls and
//! values). The interpreter runs the normalized Core, so the comparison of
//! the interpreter with C does not see an error of the normalization.

use std::collections::HashSet;
use std::path::Path;

use onsa_core::order::Stop;
use onsa_core::{Module, Rule};
use onsa_diag::SourceMap;
use onsa_driver::{InternalError, Loaded, LowerError, Origin, PackageInput, TestRun};

use crate::case::Case;
use crate::fragment::Mode;
use crate::pending::{Kind, Pending};

/// The cases of `mode = "test"` under `root/tests`, but those the pending
/// list holds whole (a known cause); `Err`: a case or a directory that
/// cannot be read.
pub fn cases(root: &Path) -> Result<Vec<Case>, String> {
    let (cases, errors) = crate::case::collect(root);
    let pending = Pending::load(root)?;
    let mut out = Vec::new();
    for c in cases {
        match &c.setup {
            Err(e) => return Err(format!("{}: {e}", c.path)),
            Ok(s) if s.test.mode == Mode::Test && pending.get(Kind::TestCase, &c.path).is_none() => out.push(c),
            Ok(_) => {}
        }
    }
    errors.first().map_or(Ok(out), |e| Err(e.clone()))
}

/// The few that a test of every run compares: the cases of the order of
/// evaluation (§3.5), by their file name, and [`SAMPLED`].
pub fn sampled(case: &Case) -> bool {
    case.name.contains("eval_order") || SAMPLED.contains(&case.name.as_str())
}

/// The other cases a test of every run compares (by name): one each of a
/// chain, `when~`, `par~` and events of a flow, and forms the normalization
/// changes (a base checked before a later index, `?`, blocks at operands, a
/// `match` that panics, `==` of units, a field of the state read before an event).
pub const SAMPLED: &[&str] = &[
    "feedback",
    "event_when_rate_values",
    "par_branch",
    "event_two_inputs_block",
    "index_base_check_order",
    "try_operator",
    "block_operand_whole_places",
    "match_panic",
    "unit_equality_evaluation",
    "event_saved_values",
];

/// What [`compare`] found of a case that differs in no record.
#[derive(Debug)]
pub enum Compared {
    /// The check reports a diagnostic: no test runs (the case runner compares its markers).
    Checked,
    /// The tests compared, of the same records; through the new
    /// normalization, its functions with a body.
    Ran(usize, Vec<Normalized>),
    /// The new normalization made a Core the verifier rejects in the
    /// normal form (V-09, V-10, V-30, V-13), or met one it cannot hold (its
    /// internal error, `onsa_core::order::INTERNAL`): the error.
    Broken(String),
}

/// A function of a Core of the new normalization (W8-03 C3): its name,
/// whether it is of the std, where the normalization stopped on it (then
/// normalized as by default), and whether the Core lowered without the
/// stage breaks the normal form in it (`normal_errors`).
#[derive(Debug, Clone)]
pub struct Normalized {
    pub name: String,
    pub std: bool,
    pub stop: Option<Stop>,
    pub raw: bool,
}

/// Compare the tests of `input` (of `path`), normalized (by the new
/// normalization when `next`, W8-03 C3) and not: [`Compared`], or `Err` how
/// they differ. Run it on the stack of a command (`onsa_diag::stack`, R-05).
pub fn compare(path: &str, input: PackageInput, next: bool) -> Result<Compared, String> {
    let mut loaded = Loaded::from_input(input).map_err(|e| format!("{path}: {e}"))?;
    let analyzed =
        onsa_driver::analyze_loaded(&mut loaded).map_err(|e| format!("{path}: {}", e.render(&loaded.sources)))?;
    if !analyzed.diagnostics.is_empty() {
        return Ok(Compared::Checked);
    }
    let run = |skip_normalize| {
        let opts =
            onsa_core::LowerOptions { skip_normalize, next_normalize: next && !skip_normalize, ..Default::default() };
        let sources = &loaded.sources;
        let (module, times) = onsa_diag::timing::record(|| onsa_driver::lower_core_with(&analyzed, &opts));
        let entered = times.phases.iter().find(|p| p.0 == onsa_diag::timing::Phase::Normalize).map_or(0, |p| p.2);
        let module = match module {
            Ok(m) => m,
            Err(LowerError::Diagnostics(d)) => return Ok(Ok((vec![onsa_diag::to_text(sources, &d)], None, None))),
            Err(LowerError::Internal(e)) if next && !skip_normalize => return broken(path, &e, sources).map(Err),
            Err(e) => return Err(format!("{path} (skip_normalize {skip_normalize}): {}", e.render(sources))),
        };
        let report = match onsa_driver::run_tests(sources, &module, &onsa_driver::TestOptions::default()) {
            Ok(TestRun::Ran(r)) => r,
            Ok(TestRun::Unsupported(d)) => return Ok(Ok((vec![onsa_diag::to_text(sources, &d)], Some(entered), None))),
            Ok(TestRun::NoMatch) => return Err(format!("{path}: no test selected without `--filter`")),
            Err(e) => return Err(format!("{path} (skip_normalize {skip_normalize}): {}", e.render(sources))),
        };
        let records = report.tests.iter().map(|t| format!("{} {:?}", t.full_name(), t.failure)).collect();
        Ok(Ok((records, Some(entered), Some(module))))
    };
    // Each run: its records, the times the stage ran and the Core whose
    // tests ran, or what the new normalization found.
    let (normal, entered, ours) = match run(false)? {
        Ok(records) => records,
        Err(found) => return Ok(found),
    };
    let (before, skipped, raw) = run(true)?.map_err(|found| format!("{path}: without the stage, {found:?}"))?;
    if entered.is_some_and(|n| n != 1) || skipped.is_some_and(|n| n != 0) {
        return Err(format!("{path}: the stage ran {entered:?} and {skipped:?} times (1 and 0 expected)"));
    }
    if normal != before {
        let differ: Vec<_> = normal.iter().zip(&before).filter(|(a, b)| a != b).collect();
        return Err(format!("{path}: {} and {} records; (normalized, before) {differ:#?}", normal.len(), before.len()));
    }
    let fns = ours.zip(raw).filter(|_| next).map_or(Vec::new(), |(ours, raw)| functions(&ours, raw));
    Ok(Compared::Ran(normal.len(), fns))
}

/// The functions with a body of `ours`, a Core of the new normalization;
/// of `raw`, lowered without the stage, those in which its table of
/// writes made the normal form is broken.
fn functions(ours: &Module, mut raw: Module) -> Vec<Normalized> {
    raw.writes = onsa_core::writes::module(&raw);
    let errors = onsa_core::verify::normal_errors(&raw);
    let broken: HashSet<_> = errors.iter().map(|b| b.error.fn_name.as_str()).collect();
    let stop = |i: usize| ours.next_stops.iter().find(|(g, _)| g.0 as usize == i).map(|s| s.1);
    let fns = ours.fns.iter().enumerate().filter(|(_, f)| f.body.is_some());
    let one = |(i, f): (usize, &onsa_core::FnDef)| Normalized {
        name: f.name.clone(),
        std: f.span.file.is_shared(),
        stop: stop(i),
        raw: broken.contains(f.name.as_str()),
    };
    fns.map(one).collect()
}

/// Of the internal error `e` of the new normalization, a Core it made
/// broken in the normal form or could not hold; `Err` any other.
fn broken(path: &str, e: &InternalError, sources: &SourceMap) -> Result<Compared, String> {
    let normal = [Rule::V09, Rule::V10, Rule::V30, Rule::V13];
    match &e.origin {
        Origin::Verify(v) if normal.contains(&v.error.rule) => Ok(Compared::Broken(format!("{:?}", v.error))),
        Origin::Lowering if e.message.contains(onsa_core::order::INTERNAL) => Ok(Compared::Broken(e.message.clone())),
        _ => Err(format!("{path} (the new normalization): {}", e.render(sources))),
    }
}
