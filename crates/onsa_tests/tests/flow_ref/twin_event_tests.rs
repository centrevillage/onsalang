//! The twins of the events of a flow (`twin_event.rs`, W7-11 U2-e2): for the programs of fixed seeds, `fa` and `fb` (a part in a named flow, a value moved into a `let`, the whole in a flow) give the same outputs on the
//! evaluator, a twin that is made different is caught by its asserts, and a `reset` gives back the first run. The interpreter is compared with the evaluator by the tests that read the lowering of the events (S-564).

use std::collections::BTreeSet;

use onsa_driver::{Analyzed, Loaded, PackageInput, Purpose, TestRun, analyze_loaded, lower_evaluated, run_tests};
use onsa_tests::flow_ref::interp_host::{InterpHost, Wrappers};
use onsa_tests::flow_ref::{flow::Instance, sema_view::View, value::Value};

use super::print::expect;
use super::twin_event::{Ran, cover, covers, make, run};
use super::twin_tests::{heavy_inputs, heavy_seeds};

/// The seeds of the gate: chosen again when a change of the generator moves what they make and `COVER` breaks.
const GATE: [u64; 53] = [
    0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 33, 37, 38, 39, 41,
    44, 46, 48, 49, 54, 57, 62, 63, 66, 72, 80, 86, 91, 94, 95, 111, 113, 147, 151, 209, 212, 224,
];

/// The seeds are run, and each program is evaluated whole: every test is evaluated, an assert held, and no program is left out.
fn check(seeds: &[u64]) -> Ran {
    assert!(!seeds.is_empty(), "no seed was run");
    let r = run(seeds.to_vec(), false, false);
    assert!(r.bad.is_empty(), "{}", r.bad.join("\n\n"));
    assert_eq!(r.programs, seeds.len(), "{r:?}");
    assert!(r.tests >= 3 * r.programs && r.asserts > 0 && r.evaluated == r.tests, "nothing was asserted: {r:?}");
    r
}

#[test]
fn the_twins_of_the_gate_seeds_agree_on_the_evaluator() {
    println!("{:?}", check(&GATE));
}

#[test]
fn the_gate_seeds_hold_every_form_every_wrap_and_the_move_into_a_let_of_each_form_that_has_one() {
    let got: BTreeSet<String> = GATE.iter().flat_map(|s| covers(*s)).collect();
    let missing: Vec<_> = cover().difference(&got).cloned().collect();
    assert!(missing.is_empty(), "the seeds of the gate do not hold {missing:?}: choose them again");
}

#[test]
fn a_twin_that_gives_one_more_is_caught_by_its_asserts_in_every_seed_of_the_gate() {
    let r = run(GATE.to_vec(), true, false);
    let missed: Vec<_> = GATE.iter().filter(|s| !r.bad.iter().any(|m| m.starts_with(&format!("seed {s}:")))).collect();
    assert!(missed.is_empty(), "the mutant is not caught in {missed:?}");
}

#[test]
fn every_program_of_the_gate_has_a_twin_that_is_written_another_way() {
    let same: Vec<_> = GATE.iter().filter(|s| make(**s, false).1.len() < 2).collect();
    assert!(same.is_empty(), "the twin of {same:?} is the program itself");
}

#[test]
fn the_twins_of_the_gate_seeds_agree_in_the_interpreter() {
    let r = run(GATE.to_vec(), false, true);
    assert!(r.bad.is_empty(), "{}", r.bad.join("\n\n"));
    assert!(r.lowered == r.programs && r.compared == r.tests && r.compared > 0, "not all were run again: {r:?}");
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_event_twins_on_the_evaluator() {
    println!("{:?}", check(&heavy_inputs(heavy_seeds(300))));
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_the_first_seeds_hold_everything_and_these_are_the_ones_to_choose_the_gate_from() {
    let (mut left, mut chosen) = (cover(), Vec::new());
    for s in 0..600u64 {
        let tags = covers(s);
        if tags.iter().any(|t| left.contains(t)) {
            chosen.push(s);
            left.retain(|t| !tags.contains(t));
        }
    }
    println!("chosen {chosen:?}");
    assert!(left.is_empty(), "the first 600 seeds do not hold {left:?}");
}

/// §11.9, §11.11. The events inside the slow part run at every position, in order (doubling the
/// previous value makes the order visible). Only the even positions pass that state to the twin.
const EDGE: &str = "
flow slow(m: F32 at event) -> F32 at sample {
  let a = prev~(^a) * 2.0 + m
  fb~(a, 2, 0, 1) + (a at sample)
}
flow edge(m: F32 at event) -> F32 at event {
  Some(slow~(m).down~(2))
}
";

fn checked(seed: u64, src: &str) -> (Loaded, Analyzed) {
    let mut loaded = Loaded::from_input(PackageInput::single_file(format!("edge_{seed}.onsa"), src)).unwrap();
    let a = analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "seed {seed}: {}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
    (loaded, a)
}

/// §11.6. One uninterrupted run on the evaluator, then split the calls in the interpreter.
/// The cut at 3 falls between events, off the slow grid. Include both zero frames and frames without events.
fn check_edge(seed: u64) {
    let (program, _) = make(seed, false);
    let mut src = program.split_once("\ntest ").unwrap().0.to_string() + EDGE;
    let (_, a) = checked(seed, &src);
    let view = View::new(&a);
    let def = view.flows().into_iter().find(|&id| view.shown_name(id) == "edge").unwrap();
    // Some generated forms call F32.from (a std function).
    let wrappers = Wrappers::default();
    let mut host = InterpHost::new(None, &wrappers);
    let mut instance =
        Instance::init(view, def, 8.0, &[], Some(&mut host)).unwrap_or_else(|stop| panic!("seed {seed}: {stop:?}"));
    let events = [(1, 1.0), (2, 2.0), (3, 3.0), (3, 4.0), (4, 5.0), (8, 6.0)];
    let given: Vec<_> = events.map(|(p, x)| (p, "m".to_string(), Value::F32(x))).into();
    let (_, out) = instance
        .process_events(&[], &[], 10, &given, Some(&mut host))
        .unwrap_or_else(|stop| panic!("seed {seed}: {stop:?}"));
    assert_eq!(out.iter().map(|e| e.0).collect::<Vec<_>>(), [0, 2, 4, 6, 8], "seed {seed}");

    src += "test \"event boundary\" {\n  var s = edge.init(8.0)\n  var y: [(U32, F32); 8] = [(0, 0.0); 8]\n";
    let mut start = 0;
    for (i, end) in [3, 3, 5, 8, 10].into_iter().enumerate() {
        let inside = |p: usize| (start..end).contains(&p);
        let inputs: Vec<_> =
            events.iter().filter(|e| inside(e.0)).map(|(p, x)| format!("edge.Event.m({}, {x:?})", p - start)).collect();
        let want: Vec<_> = out.iter().filter(|e| inside(e.0)).collect();
        src += &format!("  let e{i}: [edge.Event; {}] = [{}]\n", inputs.len(), inputs.join(", "));
        src += &format!("  assert edge.process(inout s, e{i}, {}, inout y) == {}\n", end - start, want.len());
        for (j, (p, value)) in want.into_iter().enumerate() {
            let same = expect(&format!("y[{j}].1"), value).unwrap();
            src += &format!("  assert y[{j}].0 == {} && {same}\n", p - start);
        }
        start = end;
    }
    src += "}\n";
    let (loaded, a) = checked(seed, &src);
    let module = lower_evaluated(&a, Purpose::Test).unwrap();
    let run = run_tests(&loaded.sources, &module, &Default::default()).unwrap();
    let TestRun::Ran(r) = run else { panic!("seed {seed}: {run:?}") };
    assert!(r.tests.len() == 1 && r.passed() == 1, "seed {seed}: {}", r.render_text(&loaded.sources));
}

#[test]
fn event_boundaries_match_the_evaluator() {
    onsa_diag::stack::run(|| GATE[..6].iter().copied().for_each(check_edge));
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_event_boundaries_match_the_evaluator() {
    let seeds = heavy_inputs(heavy_seeds(300));
    assert!(!seeds.is_empty());
    onsa_diag::stack::run(move || seeds.into_iter().for_each(check_edge));
}
