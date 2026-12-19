//! The inputs of a part read at the stage of the caller's argument (W10-11 U3t/t; S-1286, §11.3): the hand-written cases of `tests/spec/flow_part/` on the evaluator that reads them so
//! (`View::reread`), and the twins of `twin_part.rs`. The interpreter has not the reading yet, so it is not run on them: the cases are in the list of things pending (what the interpreter
//! gives differently) and the twins are compared on the evaluator alone, `fa` (the part called) with `fb` (the flow whose inputs are declared at the stage of the argument, and that reads them at the
//! clock of the part's declaration).

use std::collections::BTreeSet;

use onsa_driver::PackageInput;
use onsa_tests::Mode;
use onsa_tests::case::{self, repo_root};
use onsa_tests::flow_ref::flow::PanicAt;
use onsa_tests::flow_ref::interp_host::Wrappers;
use onsa_tests::flow_ref::walk::{Event, Expect, Panic, TestRun, Verdict, run_case, run_case_in, run_case_reread};

use super::twin_part::make;
use super::twin_tests::heavy_seeds;

/// The directory of the hand-written cases of the stage of a part.
const CASES: &str = "tests/spec/flow_part/";

/// The cases of `CASES` that are tests: their paths and inputs.
fn cases() -> Vec<(String, PackageInput)> {
    let (cases, errors) = case::collect(&repo_root());
    assert!(errors.is_empty(), "{errors:?}");
    let setup = |c: &case::Case| c.setup.as_ref().unwrap_or_else(|e| panic!("{}: {e}", c.path)).clone();
    let mine = cases.iter().filter(|c| c.path.starts_with(CASES)).map(|c| (c.path.clone(), setup(c)));
    mine.filter(|(_, s)| s.test.mode == Mode::Test).map(|(p, s)| (p, s.input)).collect()
}

/// What each test of each case came to on the evaluator that reads the inputs at the stage of the argument: every one has to be evaluated, with its asserts and marks holding.
#[test]
fn the_hand_cases_of_the_stage_of_a_part_hold_on_the_evaluator_that_reads_it() {
    let (tests, bad) = onsa_diag::stack::run(|| {
        let (wrappers, mut bad, mut tests) = (Wrappers::default(), Vec::new(), 0);
        for (path, input) in cases() {
            match run_case_reread(input, &wrappers) {
                Err(e) => bad.push(format!("{path}: not read: {e}")),
                Ok(run) => {
                    tests += run.tests.len();
                    for r in run.tests {
                        match r.verdict {
                            Verdict::Ok => {}
                            v => bad.push(format!("{path}: \"{}\": {v:?}", r.name)),
                        }
                    }
                }
            }
        }
        (tests, bad)
    });
    assert!(tests > 0, "no test was run");
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// The tests of the hand cases that the evaluator without the reading fails (the interpreter fails the same ones: the list of things pending has them, until the work that makes the reading
/// removes each): `S-1286` of `W10-11`, those of a `sample / N` input with U3b, the others with U3a. The list is empty when the reading is the evaluator's own.
const CHANGED: [&str; 13] = [
    "a part given n of block panics in a call of 0 frames at n = 0, and not at n = 5; the same body with its own input of sample does not panic with 0 frames",
    "a part that is stopped is made at block: n = 0 panics in a frame that its when~ stops",
    "a constant given to an input of sample is made at init",
    "a value of init given to an input of sample is made at init: n = 1 panics there, n = 2 gives 100 x",
    "the index of a par~ given to an input of sample is made at init: a body that divides by it panics there with 0, and gives 150 x with 1 and 2",
    "the one of block is u in the first call: a = 1 panics in a call of 0 frames",
    "the one of init is u in the second call: b = 1 panics at init",
    "the middle one of block gives the one inside the stage of block: p = 1 panics in a call of 0 frames",
    "the middle one of init gives the one inside the stage of init: c = 1 panics at init",
    "an input of sample / 4 given block is the value of the call at every frame, and an input of sample / 2 and of sample too",
    "an expression of block, a value of init and a constant as the argument",
    "a part that gives the input to a part of its own passes the stage on",
    "a reset_if~ outside the part does not touch the value of block that the input is: no default is read until the next tick",
];

/// The reading is what the cases are about: without it exactly the tests of `CHANGED` fail.
#[test]
fn the_hand_cases_that_the_reading_changes_fail_on_the_evaluator_without_it() {
    let mut failed = onsa_diag::stack::run(|| {
        let wrappers = Wrappers::default();
        let mut failed = Vec::new();
        for (path, input) in cases() {
            let run = run_case(input, &wrappers).unwrap_or_else(|e| panic!("{path}: not read: {e}"));
            failed.extend(run.tests.into_iter().filter(|r| matches!(r.verdict, Verdict::Failed(_))).map(|r| r.name));
        }
        failed
    });
    let mut want: Vec<String> = CHANGED.iter().map(|s| s.to_string()).collect();
    failed.sort();
    want.sort();
    assert_eq!(failed, want);
}

/// What a test did, with the name of its flow left out: where it panicked, and each call with what it was given and gave.
fn signature(t: &TestRun) -> String {
    let calls: Vec<String> = (t.events.iter())
        .map(|e| match e {
            Event::Init { state, config, .. } => format!("init {state} {config:?}"),
            Event::Process { state, run } => {
                format!("process {state} {:?} {:?} {:?}", run.params, run.inputs, run.outs)
            }
            Event::Reset { state } => format!("reset {state}"),
            Event::Render { run, .. } => format!("render {:?} {:?}", run.params, run.outs),
        })
        .collect();
    format!("{:?} | {}", t.panic, calls.join("; "))
}

/// What the seeds of a run came to: the pairs of tests, those that panic and where, and the forms the programs hold.
#[derive(Debug, Default)]
struct Pairs {
    pairs: usize,
    differ: usize,
    panics: BTreeSet<&'static str>,
    quiet: usize,
    tags: BTreeSet<String>,
    bad: Vec<String>,
}

/// The programs of `seeds` (with `rot`, the mutant of `fb`) on the evaluator that reads the stages of the arguments: every test has to be evaluated, and the tests `a<n>` and `b<n>` give the same.
fn run_seeds(seeds: &[u64], rot: bool) -> Pairs {
    assert!(!seeds.is_empty(), "no seed was run");
    let seeds = seeds.to_vec();
    onsa_diag::stack::run(move || {
        let (wrappers, mut out) = (Wrappers::default(), Pairs::default());
        for seed in seeds {
            let (src, tags) = make(seed, rot);
            out.tags.extend(tags.iter().map(|t| t.to_string()));
            let input = PackageInput::single_file(format!("seed_{seed}.onsa"), &src);
            let run = match run_case_in(input, &wrappers, Expect::Evaluator, true) {
                Ok(run) => run,
                Err(e) => {
                    out.bad.push(format!("seed {seed} {tags:?}: not read: {e}\n{src}"));
                    continue;
                }
            };
            if let Some(t) = run.tests.iter().find(|t| t.verdict != Verdict::Ok) {
                out.bad.push(format!("seed {seed} {tags:?}: \"{}\": {:?}\n{src}", t.name, t.verdict));
                continue;
            }
            for a in run.tests.iter().filter(|t| t.name.starts_with('a')) {
                let b = run.tests.iter().find(|b| b.name[1..] == a.name[1..] && b.name.starts_with('b'));
                let Some(b) = b else { continue };
                out.pairs += 1;
                let stage = match a.panic {
                    Some(Panic::Call(PanicAt::Init)) => Some("init"),
                    Some(Panic::Call(PanicAt::Block)) => Some("block"),
                    Some(Panic::Call(PanicAt::Sample(_))) => Some("sample"),
                    _ => None,
                };
                out.quiet += usize::from(a.panic.is_none());
                if let Some(stage) = stage {
                    out.panics.insert(stage);
                    // The forms that a panic of each stage is seen in.
                    out.tags.extend(
                        ["nest", "par", "down", "m_when", "m_reset"]
                            .iter()
                            .filter(|t| tags.contains(*t))
                            .map(|t| format!("{t}&{stage}")),
                    );
                }
                if signature(a) != signature(b) {
                    out.differ += 1;
                    out.bad.push(format!(
                        "seed {seed} {tags:?}: \"{}\" differs from its twin:\n  {}\n  {}\n{src}",
                        a.name,
                        signature(a),
                        signature(b)
                    ));
                }
            }
        }
        out
    })
}

/// The seeds of the gate: chosen again when a change of the generator moves what they make and `COVER` breaks.
const GATE: [u64; 15] = [12, 17, 128, 6, 13, 4, 50, 3, 8, 10, 23, 36, 42, 61, 72];
/// The forms the seeds of the gate hold: every clock of the input and both stages of the argument (a constant, a value of `init`, one of `block`), every form of the body, both kinds of modifier, a call under `.down~(2)`, in a `par~` and
/// through a flow between, and a panic of each stage in the call that has each of them.
const COVER: &str = "c_sample c_half c_quarter c_block a_const a_init a_block s_init s_block f_plain f_prev f_delay f_loop f_tick f_cond f_poison f_match f_event \
    m_when m_reset down par nest nest&init nest&block nest&sample par&init par&block par&sample down&init down&block down&sample m_when&init m_when&block m_when&sample m_reset&block";

#[test]
fn the_twins_of_the_gate_seeds_agree_on_the_evaluator_that_reads_the_stages() {
    let p = run_seeds(&GATE, false);
    assert!(p.bad.is_empty(), "{}", p.bad.join("\n\n"));
    assert_eq!((p.pairs, p.differ), (GATE.len() * 10, 0), "{p:?}");
    assert!(
        p.quiet > 0 && p.panics == BTreeSet::from(["init", "block", "sample"]),
        "a pair that panics in each stage and one that does not: {p:?}"
    );
}

#[test]
fn the_gate_seeds_hold_every_form_of_the_table_of_what_is_covered() {
    let p = run_seeds(&GATE, false);
    let missing: Vec<_> = COVER.split_whitespace().filter(|t| !p.tags.contains(*t)).collect();
    assert!(missing.is_empty(), "the seeds of the gate do not hold {missing:?}: choose them again");
}

#[test]
fn a_mutant_of_the_twin_is_caught_in_every_seed_of_the_gate() {
    // `rot` gives `fb` an argument one more: the outputs or where they panic differ in some test of each program.
    let caught: Vec<u64> = GATE.iter().copied().filter(|s| run_seeds(&[*s], true).differ > 0).collect();
    assert_eq!(caught, GATE.to_vec());
}

#[test]
#[should_panic(expected = "no seed was run")]
fn a_run_of_no_seed_fails() {
    run_seeds(&[], false);
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_part_twins() {
    let p = run_seeds(&heavy_seeds(300), false);
    assert!(p.bad.is_empty() && p.pairs > 0, "{}", p.bad.join("\n\n"));
}
