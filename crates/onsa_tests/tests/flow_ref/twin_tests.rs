//! Checks shared by the twin generators.

use super::shrink::{
    DIVISION, INTERNAL, LIMITS, MISSING_PANIC, OUT_OF_STAGES, UNEXPECTED_PANIC, class_of, shrink, without_a_line,
};
use super::twin::{Family, Stats, run};

/// The seeds run, and what they came to: nothing is run without a failure, and what the generator made is all evaluated,
/// printed and run again (the numbers of the evaluator and of the interpreter are the same, and are not 0).
pub fn check(seeds: Vec<u64>, family: Family) -> Stats {
    let seeds = heavy_inputs(seeds);
    assert!(!seeds.is_empty(), "no seed was run");
    let (s, bad) = run(seeds.clone(), family, false);
    assert!(bad.is_empty(), "{}", bad.join("\n\n"));
    assert_eq!(s.programs, seeds.len(), "{s:?}");
    assert!(s.tests >= s.programs && s.asserts > 0 && s.compared_asserts > 0, "nothing was asserted: {s:?}");
    assert_eq!((s.evaluated, s.compared), (s.tests, s.tests), "a test was not evaluated or not compared: {s:?}");
    s
}

#[test]
#[should_panic(expected = "no seed was run")]
fn a_run_of_no_seed_fails() {
    check(Vec::new(), ("arm_twins", super::twin_arm::make_arm));
}

/// Set only for the ignored flow_ref tests of a sweep. Split before counting
/// the programs. Tests of a mutation rate or of coverage keep the whole set.
pub fn heavy_inputs<T>(inputs: Vec<T>) -> Vec<T> {
    let Ok(shard) = std::env::var("ONSA_HEAVY_SHARD") else { return inputs };
    let (i, k) = shard.split_once('/').expect("ONSA_HEAVY_SHARD is i/k");
    let i: usize = i.parse().expect("a shard number");
    let k: usize = k.parse().expect("a shard count");
    assert!(i < k);
    inputs.into_iter().skip(i).step_by(k).collect()
}

/// The seeds of `heavy_`: `ONSA_FLOW_GEN=<lo>..<hi>` runs a range again (what a failure tells how to).
pub fn heavy_seeds(count: u64) -> Vec<u64> {
    let Ok(range) = std::env::var("ONSA_FLOW_GEN") else { return (0..count).collect() };
    let (lo, hi) = range.split_once("..").expect("ONSA_FLOW_GEN is <lo>..<hi>");
    (lo.parse().expect("a number")..hi.parse().expect("a number")).collect()
}

#[test]
fn a_shrink_keeps_the_kind_of_the_failure_and_stops_at_its_limit() {
    // A fake failure of a text: it fails in the class `bad` while it holds the line BAD, and in another class with fewer than 5 lines.
    let src: String =
        (0..30).map(|i| if i == 17 { "BAD".to_string() } else { format!("line {i}") }).collect::<Vec<_>>().join("\n");
    let fails = |s: &String| s.contains("BAD").then_some(if s.lines().count() < 5 { "other" } else { "bad" });
    let (small, tries) = shrink(src.clone(), "bad", LIMITS, |s: &String| without_a_line(s), fails);
    assert_eq!((small.lines().count(), small.contains("BAD"), tries < LIMITS.0), (5, true, true), "{small}");
    let (cut, tries) = shrink(src, "bad", (4, LIMITS.1), |s: &String| without_a_line(s), fails);
    assert_eq!((tries, cut.lines().count()), (4, 26), "four candidates were tried and taken");
}

#[test]
fn a_failure_is_of_the_kind_its_message_says_and_a_broken_core_is_not_a_division() {
    let kinds = [
        (format!("scene n1_k0_ki0_f2: {UNEXPECTED_PANIC}: no division"), UNEXPECTED_PANIC),
        (format!("scene n1_k0_ki0_f2: {MISSING_PANIC}: a division"), MISSING_PANIC),
        (format!("scene n1_k0_ki0_f2: {OUT_OF_STAGES}: at Param"), OUT_OF_STAGES),
        ("p.onsa: internal error: internal lowering error: a field".to_string(), INTERNAL),
        ("p.onsa: \"n0_init\": fa.process(..) (line 9): division by zero".to_string(), DIVISION),
        ("something else".to_string(), "other"),
    ];
    for (msg, kind) in kinds {
        assert_eq!(class_of(&msg), kind, "{msg}");
    }
}
