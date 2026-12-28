//! Every case of the repository: collected, run in parallel and reported.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use onsa_diag::SourceMap;

use crate::case::{self, Case};
use crate::golden::{self, Update};
use crate::pending::{self, Pending};

use super::report::{Report, reconcile};
use super::{CaseRun, HostSteps, RunOptions, internal_problem, run_case};

// ------------------------------------------------------------ everything

/// Collect every case under `root/tests`, run them (in parallel), apply the
/// pending list and check the golden files (collisions, orphans), rewriting
/// them as `UPDATE_GOLDEN` says ([`Update::from_env`]).
pub fn run_all(root: &Path) -> Report {
    // Read here and not in `run_all_with`: the tests of made-up repositories never stop at a failure.
    run_cases(root, Update::from_env(), std::env::var("ONSA_CASES_FIRST_FAILURE").ok())
}

/// Every case of `tests/heavy` (X-24), as [`run_all`] runs a case. None may be
/// pending: a slow case that fails has nothing to wait for in the list, which
/// the other runs read.
pub fn run_heavy(root: &Path) -> Report {
    let (cases, scan_errors) = case::collect_heavy(root);
    let runs = run_each(root, &cases, |_| Update::Off, HostSteps::Run);
    let mut report = reconcile(runs, &Pending::default());
    report.failures.extend(scan_errors);
    report
}

/// [`run_all`], rewriting as `update` says (the cases listed as a whole never).
pub fn run_all_with(root: &Path, update: Update) -> Report {
    run_cases(root, update, None)
}

/// [`run_all_with`], or with `first` [`until_a_failure`].
fn run_cases(root: &Path, update: Update, first: Option<String>) -> Report {
    let (cases, scan_errors) = case::collect(root);
    let (list, list_error) = match Pending::load(root) {
        Ok(l) => (l, None),
        Err(e) => (Pending::default(), Some(e)),
    };
    let listed_whole: BTreeSet<&str> =
        list.of_kind(pending::Kind::TestCase).filter(|e| !e.target.contains("::")).map(|e| e.target.as_str()).collect();
    let mut owners: BTreeMap<String, String> = BTreeMap::new();
    let mut golden_failures = Vec::new();
    for c in &cases {
        for g in golden::declared(c) {
            if let Some(other) = owners.insert(g.clone(), c.path.clone()) {
                golden_failures.push(format!("{g} is declared by both {other} and {}; rename one case", c.path));
            }
        }
    }
    let golden_of = |c: &Case| if listed_whole.contains(c.path.as_str()) { Update::Off } else { update };
    let options = |c: &Case| RunOptions { golden: golden_of(c), host_steps: HostSteps::Run };
    let runs = match first {
        Some(first) => match until_a_failure(&cases, &first, &list, |c| run_case(root, c, options(c))) {
            Ok(runs) => runs,
            Err(failed) => return reconcile(vec![*failed], &Pending::default()),
        },
        None => run_parallel(&cases, |c| run_case(root, c, options(c))),
    };
    let mut report = reconcile(runs, &list);
    if let Some(e) = list_error {
        report.failures.push(e);
    }
    report.failures.extend(golden_failures);
    report.failures.extend(scan_errors);
    let declared: BTreeSet<String> = owners.into_keys().collect();
    for o in golden::orphans(root, &declared) {
        report.failures.push(format!("{o}: no case declares this golden file; remove it or declare it"));
    }
    report.failures.extend(crate::fixes::orphans(root, &fix_sources(&cases)));
    // Nothing passes without a candidate checked (plan §8.5).
    if report.cases.iter().all(|c| c.run.fix_targets.is_empty()) {
        report.failures.push(
            "no fix candidate was checked against the contract of §18.1 (S-236, W3-17): the cases give none".into(),
        );
    }
    if report.cases.iter().all(|c| c.run.edits_compared == 0) {
        report.failures.push("the check of the minimal edit (§18.1, S-251) compared no edit".into());
    }
    if report.cases.iter().all(|c| c.run.clean_units == 0) {
        report.failures.push(
            "the contract of the fix candidates looked at no unit that held no diagnostic before its candidate (X-3)"
                .into(),
        );
    }
    if report.cases.iter().all(|c| c.run.graph_flows == 0) {
        report
            .failures
            .push("no graph of a flow was checked for a cycle of solid edges (`onsa graph`, spec/tools.md)".into());
    }
    if report.cases.iter().all(|c| c.run.graph_frames == 0) {
        report.failures.push("no frame of a graph was checked for its properties (`onsa graph`, spec/tools.md)".into());
    }
    if report.cases.iter().all(|c| c.run.fix_copies == 0 && c.run.copies_rewritten.is_empty()) {
        report.failures.push("no copy of the text after the candidates (.fixK) was compared".into());
    }
    report
}

/// Every source file of a case on disk (from the root) with the case's `fixes = N`.
fn fix_sources(cases: &[Case]) -> Vec<(std::path::PathBuf, u32)> {
    let mut out = Vec::new();
    for c in cases {
        let Ok(s) = &c.setup else { continue };
        for f in &s.input.files {
            let p = match c.kind {
                case::CaseKind::File => std::path::PathBuf::from(&c.path),
                case::CaseKind::Package => Path::new(&c.path).join(&f.path),
            };
            out.push((p, s.test.fixes.unwrap_or(0)));
        }
        // A package's `onsa.toml` has the copies of the manifest's candidates (`tests/README.md`).
        if let Some(m) = s.input.manifest.as_ref().filter(|m| m.form == onsa_driver::ManifestForm::File) {
            out.push((Path::new(&c.path).join(&m.path), s.test.fixes.unwrap_or(0)));
        }
    }
    out
}

/// Run every case (in parallel), in the order of `cases`, without applying the
/// pending list. `golden` tells whether the golden files and copies of a case
/// are rewritten; `host_steps`, whether the host sequences run.
pub fn run_each(
    root: &Path,
    cases: &[Case],
    golden: impl Fn(&Case) -> Update + Sync,
    host_steps: HostSteps,
) -> Vec<CaseRun> {
    run_parallel(cases, |c| run_case(root, c, RunOptions { golden: golden(c), host_steps }))
}

/// The runs as JSON, for the gate's count of negative examples (K-13): what
/// each case is, and every marker it compared, at which stage and target, and
/// whether a diagnostic matched it. The pending list is not applied; the gate
/// applies it (`tools/diag_codes.py`).
///
/// ```text
/// {"cases": [{"path": "tests/spec/negative/flow.onsa", "mode": "check", "ran": true,
///             "host_names": ["scale"],
///             "hosts": [{"name": "scale", "target": "host", "outcome": "passed"}],
///             "markers": [{"code": "E0815", "file": "tests/spec/negative/flow.onsa",
///                          "line": 75, "stage": "check", "target": null, "matched": true}],
///             "problems": [{"kind": "failed", "text": "..."}]}],
///  "errors": []}
/// ```
///
/// `hosts` holds the host sequences that ran or were to run (only when the
/// run makes them, [`HostSteps::Run`]): `passed`, `failed` or `not-run`; the
/// problems say why.
///
/// The kinds of a problem: `failed`, `test-failed`, `case` and `internal`
/// ([`Problem::kind`](super::Problem::kind)).
///
/// `file` is the file's name in the case's source map: its repository path
/// for a file without a manifest, its path inside the package otherwise.
pub fn runs_json(runs: &[CaseRun], errors: &[String]) -> serde_json::Value {
    let cases: Vec<serde_json::Value> = runs
        .iter()
        .map(|r| {
            let markers: Vec<serde_json::Value> = r
                .checked
                .iter()
                .map(|m| {
                    serde_json::json!({
                        "code": m.code.as_str(),
                        "file": m.file,
                        "line": m.line,
                        "stage": m.stage,
                        "target": m.target,
                        "matched": m.matched,
                    })
                })
                .collect();
            serde_json::json!({
                "path": r.path,
                "mode": r.mode,
                "ran": r.ran,
                "host_names": r.host_names,
                "hosts": r.hosts.iter().map(|h| serde_json::json!({
                    "name": h.name,
                    "target": h.target,
                    "outcome": match h.outcome {
                        crate::host::Outcome::Passed { .. } => "passed",
                        crate::host::Outcome::Failed(_) => "failed",
                        crate::host::Outcome::NotRun(_) => "not-run",
                    },
                })).collect::<Vec<_>>(),
                "markers": markers,
                "problems": r.problems.iter().map(|p| serde_json::json!({ "kind": p.kind(), "text": p.text() })).collect::<Vec<_>>(),
            })
        })
        .collect();
    serde_json::json!({ "cases": cases, "errors": errors })
}

/// `ONSA_CASES_FIRST_FAILURE` (the mutants of `tools/mutate.py`, X-37): every run, or the first with a problem of a
/// case no entry of the list is about, at which the rest is not run. The value names directories under `tests/` to run
/// first (`,` between, all of them if it names none): only the order, a run with no failure runs every case.
fn until_a_failure(
    cases: &[Case],
    first: &str,
    list: &Pending,
    f: impl Fn(&Case) -> CaseRun + Sync,
) -> Result<Vec<CaseRun>, Box<CaseRun>> {
    let dirs: Vec<String> =
        first.split(',').filter(|d| d.contains('/')).map(|d| format!("{}/", d.trim_end_matches('/'))).collect();
    let mut order: Vec<usize> = (0..cases.len()).collect();
    order.sort_by_key(|&i| !dirs.iter().any(|d| cases[i].path.starts_with(d.as_str())));
    let sorted: Vec<Case> = order.iter().map(|&i| cases[i].clone()).collect();
    let failed: Mutex<Option<Box<CaseRun>>> = Mutex::new(None);
    let runs = run_parallel(&sorted, |c| {
        if failed.lock().expect("failed").is_some() {
            return CaseRun::default();
        }
        let run = f(c);
        if !run.problems.is_empty() && !list.pending.iter().any(|e| e.target.starts_with(&c.path)) {
            failed.lock().expect("failed").get_or_insert_with(|| Box::new(run.clone()));
        }
        run
    });
    match failed.into_inner().expect("failed") {
        Some(run) => Err(run),
        None => {
            let mut runs: Vec<(usize, CaseRun)> = order.into_iter().zip(runs).collect();
            runs.sort_by_key(|r| r.0);
            Ok(runs.into_iter().map(|r| r.1).collect())
        }
    }
}

fn run_parallel(cases: &[Case], f: impl Fn(&Case) -> CaseRun + Sync) -> Vec<CaseRun> {
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<CaseRun>>> = Mutex::new(vec![None; cases.len()]);
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get()).min(cases.len().max(1));
    std::thread::scope(|s| {
        for _ in 0..workers {
            // The stack of a command (`onsa_diag::stack`), as in the CLI.
            onsa_diag::stack::spawn_scoped(s, "onsa-case", || {
                loop {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    let Some(c) = cases.get(i) else { break };
                    // A panic outside the driver's stages: an internal error (S-67).
                    let r = onsa_driver::guard(|| f(c)).unwrap_or_else(|e| CaseRun {
                        path: c.path.clone(),
                        problems: vec![internal_problem(&SourceMap::default(), &e, None)],
                        ..Default::default()
                    });
                    results.lock().expect("results")[i] = Some(r);
                }
            })
            .expect("spawn a worker");
        }
    });
    results.into_inner().expect("results").into_iter().map(|r| r.expect("every case ran")).collect()
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use super::*;
    use crate::case::CaseKind;
    use crate::run::Problem;

    fn cases(paths: &[String]) -> Vec<Case> {
        let case =
            |p: &String| Case { path: p.clone(), kind: CaseKind::File, name: "x".into(), setup: Err("-".into()) };
        paths.iter().map(case).collect()
    }

    fn paths(n: usize, dir: &str) -> Vec<String> {
        (0..n).map(|i| format!("tests/{dir}/{i}.onsa")).collect()
    }

    /// A run of `c` that fails when `failing` names it, counted in `ran`.
    fn run_of(c: &Case, failing: &str, ran: &AtomicUsize) -> CaseRun {
        ran.fetch_add(1, Ordering::SeqCst);
        let problems = if c.path == failing { vec![Problem::Failed("f".into())] } else { Vec::new() };
        CaseRun { path: c.path.clone(), problems, ..Default::default() }
    }

    #[test]
    fn with_no_failure_every_case_runs_and_the_runs_keep_the_order_of_the_cases() {
        let all = cases(&[paths(3, "a"), paths(3, "b")].concat());
        for first in ["1", "tests/b", "tests/b/,tests/a"] {
            let ran = AtomicUsize::new(0);
            let runs = until_a_failure(&all, first, &Pending::default(), |c| run_of(c, "", &ran)).expect(first);
            assert_eq!(
                runs.iter().map(|r| &r.path).collect::<Vec<_>>(),
                all.iter().map(|c| &c.path).collect::<Vec<_>>()
            );
            assert_eq!(ran.into_inner(), all.len(), "{first}");
        }
    }

    #[test]
    fn a_failure_of_a_case_the_list_holds_does_not_stop_the_run() {
        let all = cases(&paths(4, "a"));
        let entry = "[[pending]]\nkind = \"test-case\"\ntarget = \"tests/a/1.onsa\"\nreasons = [\"R-80\"]\nuntil = \"W9-01\"\nnote = \"n\"\n";
        let list = Pending::parse(entry).expect("the list");
        let ran = AtomicUsize::new(0);
        let runs = until_a_failure(&all, "1", &list, |c| run_of(c, "tests/a/1.onsa", &ran)).expect("held");
        assert_eq!(runs.iter().map(|r| r.problems.len()).collect::<Vec<_>>(), [0, 1, 0, 0]);
        assert_eq!(ran.into_inner(), all.len());
    }

    #[test]
    fn the_first_failure_stops_the_run_and_the_directories_named_run_first() {
        // The failing case is the last of the cases and the first of the order; the others wait until it has run.
        let all = cases(&[paths(400, "a"), paths(1, "b")].concat());
        let (ran, started) = (AtomicUsize::new(0), Instant::now());
        let run = |c: &Case| {
            while c.path != "tests/b/0.onsa"
                && ran.load(Ordering::SeqCst) == 0
                && started.elapsed() < Duration::from_secs(5)
            {
                std::thread::sleep(Duration::from_millis(1));
            }
            std::thread::sleep(Duration::from_millis(1));
            run_of(c, "tests/b/0.onsa", &ran)
        };
        let failed = until_a_failure(&all, "tests/b", &Pending::default(), run).expect_err("tests/b/0.onsa fails");
        assert_eq!(failed.path, "tests/b/0.onsa");
        let ran = ran.into_inner();
        assert!(ran < all.len() / 2, "{ran} of {} cases ran after the first failure", all.len());
    }
}
