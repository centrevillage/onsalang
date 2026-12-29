//! The index of a `par` as a constant of each replica (M11-11 U0/e, S-1581, §11.3, §11.5) and the name that an arm binds alone as a part of the folding of what chooses (S-1568). The values and the stages are worked out by hand in the comments.
//! A part that a replica's constant condition rules out runs in no stage, so its argument is not evaluated: `100 / (m + i)` with `m = 0` is a division by zero for `i = 0` alone, which panics at `init` exactly when the part of replica 0 runs.

use onsa_diag::Span;

use super::expr::Stop;
use super::expr_tests::{def_named, with_checked};
use super::flow::{Instance, stage_at};
use super::flow_tests::with_flow;
use super::scalar::{Fault, PanicKind};
use super::sema_view::{Stage, View};
use super::value::{IntKind, Value};

fn u32v(v: u32) -> Value {
    Value::int(IntKind::U32, i128::from(v))
}

/// The flow `f` of a body `body` (with `k: Bool at param`, `m: U32 at init` and the part `add`).
fn source(body: &str) -> String {
    format!(
        "flow add(x: U32 at sample, n: U32 at init) -> U32 at sample {{ x + n }}
flow f(x: U32 at sample, k: Bool at param, m: U32 at init) -> U32 at sample {{
{body}
}}"
    )
}

/// The panic of the `init` of `f` with `m`, or none.
fn init_panic(src: String, m: u32) -> Option<PanicKind> {
    with_flow(&src, "f", move |view, def| match Instance::init(view, def, 8.0, &[("m", u32v(m))], None) {
        Ok(_) => None,
        Err(Stop { fault: Fault::Panic(k), .. }) => Some(k),
        Err(e) => panic!("init: {e:?}"),
    })
}

/// The output of the first frame of `f` with `m`, `k` and `x = 1`.
fn out(src: String, m: u32, k: bool) -> i128 {
    with_flow(&src, "f", move |view, def| {
        let mut me = Instance::init(view, def, 8.0, &[("m", u32v(m))], None).expect("init");
        let outs = me.process(&[("k", Value::Bool(k))], &[("x", &[u32v(1)])], 1, None).expect("process");
        match outs[..] {
            [Value::Int(_, n, _)] => n,
            _ => panic!("{outs:?}"),
        }
    })
}

/// The body of a `par` of two replicas, summed.
fn par(replica: &str) -> String {
    source(&format!("  let ys = par i in 0 ..< 2 {{ {replica} }}\n  ys[0] + ys[1]"))
}

#[test]
fn a_condition_of_the_index_rules_out_the_replicas_it_is_false_for() {
    // `k && i != 0`: replica 0 is ruled out whatever `k` is, replica 1 is not known and runs: its argument is made (m = 1: 100 / (1 - 1)).
    let not_first = |arg: &str| par(&format!("if k && i != 0 {{ add~(x, {arg}) }} else {{ x }}"));
    assert_eq!(init_panic(not_first("100 / (m + i)"), 0), None);
    assert_eq!(init_panic(not_first("100 / (m - i)"), 1), Some(PanicKind::DivZero));
    // The other side: `i != 1` keeps replica 0, whose argument divides by zero.
    assert_eq!(init_panic(par("if k && i != 1 { add~(x, 100 / (m + i)) } else { x }"), 0), Some(PanicKind::DivZero));
    // m = 0, x = 1: replica 1 adds 100 / 1 when `k` holds: 1 + 101, else 1 + 1.
    assert_eq!(out(not_first("100 / (m + i)"), 0, true), 102);
    assert_eq!(out(not_first("100 / (m + i)"), 0, false), 2);
}

#[test]
fn an_argument_of_the_index_alone_is_made_for_the_replicas_that_run() {
    // `100 / i` is a constant of each replica; `i != 0` rules replica 0 out, so it is not divided by zero: y = x, x + 100.
    let src = par("if i != 0 { add~(x, 100 / i) } else { x }");
    assert_eq!(init_panic(src.clone(), 0), None);
    assert_eq!(out(src, 0, false), 102);
}

#[test]
fn a_match_of_the_index_that_binds_it_is_taken_for_each_replica() {
    let by = |cond: &str| par(&format!("match i {{ b => if {cond} {{ add~(x, 100 / (m + i)) }} else {{ x }} }}"));
    // Only replica 0 runs for `b == 0` (m = 0: division by zero), only replica 1 for `b != 0` (100 / 1).
    assert_eq!(init_panic(by("b == 0"), 0), Some(PanicKind::DivZero));
    assert_eq!(init_panic(by("b != 0"), 0), None);
    assert_eq!(out(by("b == 0"), 1, false), 1 + 100 + 1);
}

#[test]
fn an_object_that_reads_the_index_is_folded_for_each_replica() {
    // `k && i != 0` is false for replica 0 and unknown for replica 1, so the one value of the first is not read by the second:
    // replica 1 runs and divides by zero (m = 1).
    let second = par("match k && i != 0 { b => if b { add~(x, 100 / (m - i)) } else { x } }");
    assert_eq!(init_panic(second, 1), Some(PanicKind::DivZero));
    // The other way round: replica 0 is unknown and replica 1 is false, so replica 1 does not divide by `1 - 1`.
    let first = par("match k && i != 1 { b => if b { add~(x, 100 / (1 - i)) } else { x } }");
    assert_eq!(init_panic(first, 0), None);
}

#[test]
fn the_name_that_an_arm_binds_alone_takes_the_folded_object() {
    // S-1568: `false && k` is false, so is `b`, and `add` runs in no stage (`m - m` is 0).
    let part = "add~(x, 100 / (m - m))";
    let bound = format!("  match false && k {{ b => if b {{ {part} }} else {{ x }} }}");
    let chained = format!("  match false && k {{ b => match b {{ c => if c {{ {part} }} else {{ x }} }} }}");
    let guarded = format!("  match false && k {{ b if m > 0 => if b {{ {part} }} else {{ x }}, _ => x }}");
    let of_let = format!("  let g = false && k\n  match g {{ b => if b {{ {part} }} else {{ x }} }}");
    let negated = format!("  match k || true {{ b => if !b {{ {part} }} else {{ x }} }}");
    for body in [bound, chained, guarded, of_let, negated] {
        assert_eq!(init_panic(source(&body), 1), None, "{body}");
    }
    // The object that does not fold leaves the name unknown: the part runs.
    let unknown = format!("  match true && k {{ b => if b {{ {part} }} else {{ x }} }}");
    assert_eq!(init_panic(source(&unknown), 1), Some(PanicKind::DivZero));
}

#[test]
fn a_name_that_takes_a_value_apart_and_a_tuple_of_a_param_stay_unknown() {
    // A binding inside a pattern is unknown (§11.5): the part runs.
    let apart = "  match (false && k, 1) { (b, _) => if b { add~(x, 100 / (m - m)) } else { x } }";
    assert_eq!(init_panic(source(apart), 1), Some(PanicKind::DivZero));
    // `(k, i)` is no leaf and no join: neither replica is ruled out, replica 0 divides by zero.
    let tuple = par("match (k, i) { (true, 1) => add~(x, 100 / (m + i)), _ => x }");
    assert_eq!(init_panic(tuple, 0), Some(PanicKind::DivZero));
    // A tuple of constants is a constant: replica 0 is ruled out.
    let constant = par("match (i, 0) { (1, _) => add~(x, 100 / (m + i)), _ => x }");
    assert_eq!(init_panic(constant, 0), None);
}

#[test]
fn a_constant_part_of_a_sample_let_is_at_init_for_the_place_of_a_panic() {
    // `stage_at`: the constant parts that the `init` plan makes are of `init`, in a part of `param` too; the part of `param` is not.
    // `dive(200)` passes the depth limit (§12.5) and panics at `init`.
    const SRC: &str = "fn dive(n: U32) -> U32 { if n == 0 { 0 } else { dive(n - 1) } }
flow f(x: U32 at sample, d: U32 at param) -> U32 at sample {
  let a = x + dive(200)
  let b = x + (d + dive(201))
  let c = par i in 0 ..< 2 { x + dive(202 + i) }
  a + b + c[0]
}";
    with_checked(SRC, false, |a| {
        let (view, def) = (View::new(a), def_named(a, "f"));
        let body = view.body(def).expect("a body");
        let file = body.ast.expr(view.flow(def).expect("a flow").body).span.file;
        let stage = |text: &str| {
            let start = SRC.find(text).expect("the text") as u32;
            stage_at(view, Span { file, start, end: start + text.len() as u32 }, &[])
        };
        assert_eq!(stage("dive(200)"), Some(Stage::Init));
        assert_eq!(stage("dive(201)"), Some(Stage::Init));
        assert_eq!(stage("dive(202 + i)"), Some(Stage::Init));
        assert_eq!(stage("d + dive(201)"), Some(Stage::Param));
        match Instance::init(view, def, 8.0, &[], None) {
            Err(Stop { fault: Fault::Panic(PanicKind::Depth), .. }) => {}
            other => panic!("init: {:?}", other.map(|_| ())),
        }
    });
}
