//! The net (a) of the order of evaluation (W8-03 C1): the Core normalized
//! and the Core lowered without the stage (`LowerOptions::skip_normalize`)
//! run the tests of a case of `mode = "test"` to the same records (each
//! test's full name, and of a failure its message, position, calls and
//! values). The interpreter runs the normalized Core, so the comparison of
//! the interpreter with C does not see an error of the normalization.

use std::path::Path;

use onsa_driver::{Loaded, LowerError, PackageInput, TestRun};

use crate::case::Case;
use crate::fragment::Mode;
use crate::pending::Pending;

/// The cases of `mode = "test"` under `root/tests`, but those the pending
/// list holds whole (a known cause); `Err`: a case or a directory that
/// cannot be read.
pub fn cases(root: &Path) -> Result<Vec<Case>, String> {
    let (cases, errors) = crate::case::collect(root);
    let pending = Pending::load(root)?;
    let mut out = Vec::new();
    for c in cases.into_iter().filter_map(|c| crate::case::unlisted(&pending, c)) {
        match &c.setup {
            Err(e) => return Err(format!("{}: {e}", c.path)),
            Ok(s) if s.test.mode == Mode::Test => out.push(c),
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
/// chain, `when~`, `par` and events of a flow, and forms the normalization
/// changes (a base checked before a later index, `?`, blocks at operands, a
/// `match` that panics, `==` of units, a field of the state read before an
/// event, the overwrite of a place of two indices not shown in range).
pub const SAMPLED: &[&str] = &[
    "feedback",
    "event_when_rate_values",
    "par_values",
    "event_two_inputs_block",
    "index_base_check_order",
    "try_operator",
    "block_operand_whole_places",
    "match_panic",
    "unit_equality_evaluation",
    "event_saved_values",
    "overwrite_two_indices_run",
];

/// The end of the message of an initializer over the limit of its steps (§12.5).
const STEPS: &str = "the evaluation exceeded the step limit of 1048576";

/// The end of the record of a test that passed (its failure, `None`).
pub const PASSED: &str = " None";

/// What [`compare`] found of a case that differs in no record.
#[derive(Debug)]
pub enum Compared {
    /// The check reports a diagnostic: no test runs (the case runner compares its markers).
    Checked,
    /// The tests compared, of the same records.
    Ran(usize),
}

/// Compare the tests of `input` (of `path`), normalized and not:
/// [`Compared`], or `Err` how they differ (an internal error of either
/// lowering too). Run it on the stack of a command (`onsa_diag::stack`, R-05).
pub fn compare(path: &str, input: PackageInput) -> Result<Compared, String> {
    Ok(records(path, input)?.map_or(Compared::Checked, |r| Compared::Ran(r.len())))
}

/// [`compare`], of the records the tests of both give (the same): `None`
/// where the check reports a diagnostic; a record of a test that passed ends
/// in [`PASSED`].
pub fn records(path: &str, input: PackageInput) -> Result<Option<Vec<String>>, String> {
    let mut loaded = Loaded::from_input(input).map_err(|e| format!("{path}: {e}"))?;
    let analyzed =
        onsa_driver::analyze_loaded(&mut loaded).map_err(|e| format!("{path}: {}", e.render(&loaded.sources)))?;
    if !analyzed.diagnostics.is_empty() {
        return Ok(None);
    }
    let over = std::cell::Cell::new(false);
    let run = |skip_normalize| {
        let purpose = if skip_normalize { onsa_driver::Purpose::TestUnnormalized } else { onsa_driver::Purpose::Test };
        let sources = &loaded.sources;
        let (module, times) = onsa_diag::timing::record(|| onsa_driver::lower_evaluated(&analyzed, purpose));
        let entered = times.phases.iter().find(|p| p.0 == onsa_diag::timing::Phase::Normalize).map_or(0, |p| p.2);
        let module = match module {
            Ok(m) => m,
            Err(LowerError::Diagnostics(d)) => {
                over.set(d.iter().all(|d| d.message.ends_with(STEPS)));
                return Ok((vec![onsa_diag::to_text(sources, &d)], None));
            }
            Err(e) => return Err(format!("{path} (skip_normalize {skip_normalize}): {}", e.render(sources))),
        };
        let report = match onsa_driver::run_tests(sources, &module, &onsa_driver::TestOptions::default()) {
            Ok(TestRun::Ran(r)) => r,
            Ok(TestRun::Unsupported(d)) => return Ok((vec![onsa_diag::to_text(sources, &d)], Some(entered))),
            Ok(TestRun::EnvironmentError(_)) => unreachable!("C comparison disabled"),
            Ok(TestRun::NoMatch) => return Err(format!("{path}: no test selected without `--filter`")),
            Err(e) => return Err(format!("{path} (skip_normalize {skip_normalize}): {}", e.render(sources))),
        };
        let records = report.tests.iter().map(|t| format!("{} {:?}", t.full_name(), t.failure)).collect();
        Ok((records, Some(entered)))
    };
    let (normal, entered) = run(false)?;
    let (before, skipped) = run(true)?;
    // A program whose clock constant hits a limit is lowered once more for each
    // round of the fallback (S-1586, M11-11 U3), so the stage runs once a round.
    if entered.is_some_and(|n| n == 0) || skipped.is_some_and(|n| n != 0) {
        return Err(format!("{path}: the stage ran {entered:?} and {skipped:?} times (1 or more and 0 expected)"));
    }
    // Only the normal form passes an aggregate by its address (R-383): before
    // it each argument is copied, and the copies alone can pass the limit of
    // the steps of a constant (S-1352). No record to compare.
    if entered.is_some() && skipped.is_none() && over.get() {
        return Ok(None);
    }
    if normal != before {
        let differ: Vec<_> = normal.iter().zip(&before).filter(|(a, b)| a != b).collect();
        return Err(format!("{path}: {} and {} records; (normalized, before) {differ:#?}", normal.len(), before.len()));
    }
    Ok(Some(normal))
}

/// §12.7. Run the tests with logical locals and with the recorded aliases.
pub fn compare_homes(path: &str, input: PackageInput) -> (usize, usize) {
    let mut loaded = Loaded::from_input(input).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    if !analyzed.diagnostics.is_empty() {
        return (0, 0);
    }
    let m = match onsa_driver::lower_evaluated(&analyzed, onsa_driver::Purpose::Test) {
        Ok(m) => m,
        Err(LowerError::Diagnostics(_)) => return (0, 0),
        Err(e) => panic!("{path}: {}", e.render(&loaded.sources)),
    };
    let run = |m| {
        let tests = onsa_driver::run_tests(&loaded.sources, m, &Default::default()).unwrap();
        let TestRun::Ran(r) = tests else { panic!("{path}: {tests:?}") };
        r.tests.iter().map(|t| format!("{} {:?}", t.full_name(), t.failure)).collect::<Vec<_>>()
    };
    let plain = run(&m);
    assert_eq!(plain, run(&onsa_interp::with_homes(&m)), "{path}");
    (plain.len(), m.fns.iter().map(|f| f.homes.len()).sum())
}
