//! "Only the branch that is chosen moves" (M11-10, S-1546; §11.5) on the evaluator: what the cases of `tests/spec/flow_branch` do not say alone. A flow call in a branch is run where its choice is made; its arguments that the part reads at
//! `init`, `param` or an event are not under the choosing sides that are later than that (S-1555 and the note A of S-1546), the arm bindings it reads have the clock of what chooses the arm, and a choice in the first argument of a delay is made where it
//! is written. The values are worked out by hand from the spec, in the comment of each test.

use onsa_diag::unsupported::is_unsupported;

use super::expr_tests::{def_named, with_checked};
use super::flow::{Instance, Outcome, PanicAt};
use super::sema_view::View;
use super::state_tests::{f32s, same};
use super::value::{IntKind, Value};

const ACC: &str = "flow acc(x: F32 at sample) -> F32 at sample {
  let y = x + prev~(^y)
  y
}
";

/// `process` of the flow `name` of `ACC` and `src`: the outputs, or the place a panic is at. The checker says E0200 for a flow with a branch until the lowering is in.
fn go(
    src: &str,
    name: &'static str,
    params: Vec<(&'static str, Value)>,
    inputs: Vec<(&'static str, Vec<Value>)>,
) -> Result<Vec<Value>, PanicAt> {
    let src = format!("{ACC}{src}");
    with_checked(&src, false, move |a| {
        // Only the lowering is in the way.
        for d in &a.diagnostics {
            assert!(is_unsupported(d), "{}: {:?}", d.message, d.code);
        }
        let mut me = Instance::init(View::new(a), def_named(a, name), 48000.0, &[], None).expect("init");
        let frames = inputs.first().map_or(0, |(_, c)| c.len());
        let columns: Vec<(&str, &[Value])> = inputs.iter().map(|(n, c)| (*n, c.as_slice())).collect();
        match me.process_outcome(&params, &columns, frames, None).expect("process") {
            Outcome::Ok(outs) => Ok(outs),
            Outcome::Panic { at, .. } => Err(at),
        }
    })
}

fn floats(xs: &[f32]) -> Vec<Value> {
    xs.iter().map(|x| Value::F32(*x)).collect()
}

fn bools(xs: &[bool]) -> Vec<Value> {
    xs.iter().map(|x| Value::Bool(*x)).collect()
}

fn int(kind: IntKind, n: i128) -> Value {
    Value::int(kind, n)
}

fn outs(r: Result<Vec<Value>, PanicAt>) -> Vec<f32> {
    f32s(&r.expect("no panic"))
}

fn ints(r: Result<Vec<Value>, PanicAt>) -> Vec<i128> {
    r.expect("no panic")
        .iter()
        .map(|v| if let Value::Int(_, n, _) = v { *n } else { panic!("not an integer: {v:?}") })
        .collect()
}

fn i32s(xs: &[i128]) -> Vec<Value> {
    xs.iter().map(|x| int(IntKind::I32, *x)).collect()
}

/// The outputs of `f` of `ACC` and `src` given the events `(frame, input, value)` at the positions of `frames` samples, with the `param`s `params`.
fn events(
    src: &str,
    params: Vec<(&'static str, Value)>,
    frames: usize,
    given: &[(usize, &'static str, i128)],
) -> Vec<i128> {
    let src = format!("{ACC}{src}");
    let given: Vec<(usize, String, Value)> =
        given.iter().map(|(n, name, v)| (*n, name.to_string(), int(IntKind::U32, *v))).collect();
    with_checked(&src.clone(), false, move |a| {
        let bad = a.diagnostics.iter().find(|d| !is_unsupported(d));
        assert!(bad.is_none(), "{src}: {:?}", bad.map(|d| (&d.code, &d.message)));
        let mut me = Instance::init(View::new(a), def_named(a, "f"), 48000.0, &[], None).expect("init");
        let (out, _) = me.process_events(&params, &[], frames, &given, None).expect("process");
        ints(Ok(out))
    })
}

const SUMS: &str = "flow sum(e: U32 at event) -> U32 at sample {
  let n = prev~(^n) + e
  n
}
flow pass(x: U32 at sample) -> U32 at sample { x }
";

#[test]
fn sample_tick_chooses_at_the_position_of_an_event() {
    // §11.5: "指さない間は…部品へのイベントは捨てて後から届けない", "`sample_tick()` は読める"; §11.4: in an event stage it is the position of the event. The events 1 2 4 8 are at the positions 0 1 2 3: at
    // the odd ones `sum` is not chosen and the events there are lost, so it holds 1, then 1 + 4 = 5.
    let given: &[(usize, &str, i128)] = &[(0, "m", 1), (1, "m", 2), (2, "m", 4), (3, "m", 8)];
    let f = |body: &str| format!("{SUMS}flow f(m: U32 at event, k: Bool at param) -> U32 at sample {{\n{body}\n}}");
    let yes = || vec![("k", Value::Bool(true))];
    for body in [
        "if sample_tick() % 2 == 0 { sum~(m) } else { 999 }",
        "match sample_tick() % 2 {\n 0 => sum~(m),\n _ => 999,\n }",
        "if k && sample_tick() % 2 == 0 { sum~(m) } else { 999 }",
        "if sample_tick() % 2 == 0 { pass~(sum~(m)) } else { 999 }",
        "pass~(if sample_tick() % 2 == 0 { sum~(m) } else { 999 })",
    ] {
        assert_eq!(events(&f(body), yes(), 4, given), [1, 999, 5, 999], "{body}");
    }
    assert_eq!(
        events(
            &f("if k && sample_tick() % 2 == 0 { sum~(m) } else { 999 }"),
            vec![("k", Value::Bool(false))],
            4,
            given
        ),
        [999; 4]
    );
    // In the first argument of a `prev~` the choice is made where it is written: the output is the value of the branch of the position before, `0` at first.
    let delayed = f("prev~(if sample_tick() % 2 == 0 { sum~(m) } else { 999 })");
    assert_eq!(events(&delayed, yes(), 4, given), [0, 1, 999, 5]);
}

#[test]
fn an_event_value_read_in_a_branch_is_default_again_after_a_reset_of_the_part() {
    // §11.10: the fields that a tick writes and a faster stage reads, "イベントの値を含む", are `T.default()` after a `reset_if~`; §11.5: "外の部品に付けた `reset_if~` と生成する `reset` は、止まっている部品の状態も戻す". r = F F T F
    // h = T F T T, x = 5 0 0 0: the maker gives 5 at the position 0; after the reset of 2 there is no event, so the branch reads 0.
    let src = "flow pulse(x: U32 at sample) -> U32 at event { if x != 0 { Some(x) } else { None } }
flow part(h: Bool at sample, x: U32 at sample) -> U32 at sample { if h { pulse~(x) } else { 100 } }
flow bare(x: U32 at sample) -> U32 at sample { pulse~(x) }
flow f(r: Bool at sample, h: Bool at sample, x: U32 at sample) -> U32 at sample { part~(h, x).reset_if~(r) }
flow g(r: Bool at sample, x: U32 at sample) -> U32 at sample { bare~(x).reset_if~(r) }";
    let r = bools(&[false, false, true, false]);
    let h = bools(&[true, false, true, true]);
    let x = u32s(&[5, 0, 0, 0]);
    let out = go(src, "f", vec![], vec![("r", r.clone()), ("h", h), ("x", x.clone())]);
    assert_eq!(ints(out), [5, 100, 0, 0]);
    let out = go(src, "g", vec![], vec![("r", r), ("x", x)]);
    assert_eq!(ints(out), [5, 5, 0, 0]);
    // The generated `reset` too: the maker gave 5 before it, and gives none after.
    let full = format!("{ACC}{src}");
    with_checked(&full, false, |a| {
        for name in ["part", "bare"] {
            let mut me = Instance::init(View::new(a), def_named(a, name), 48000.0, &[], None).expect("init");
            let columns = |x: i128| [("h", bools(&[true])), ("x", u32s(&[x]))];
            let run = |me: &mut Instance, x: i128| {
                let cols = columns(x);
                let cols: Vec<(&str, &[Value])> =
                    cols.iter().filter(|(n, _)| name == "part" || *n == "x").map(|(n, c)| (*n, c.as_slice())).collect();
                ints(Ok(me.process(&[], &cols, 1, None).expect("process")))
            };
            assert_eq!(run(&mut me, 5), [5], "{name}");
            me.reset();
            assert_eq!(run(&mut me, 0), [0], "{name}");
        }
    });
}

/// The U32 values of `xs`.
fn u32s(xs: &[i128]) -> Vec<Value> {
    xs.iter().map(|x| int(IntKind::U32, *x)).collect()
}

/// `process` of `f` of `src` with the `param` `d` and the `sample` input `x` of `I32`.
fn run(src: &str, d: i128, xs: &[i128]) -> Result<Vec<Value>, PanicAt> {
    go(src, "f", vec![("d", int(IntKind::I32, d))], vec![("x", i32s(xs))])
}

const PARTS: &str = "flow sum(x: I32 at sample) -> I32 at sample {
  let y = x + prev~(^y)
  y
}
flow scaled(x: I32 at sample, m: I32 at sample) -> I32 at sample { x * (100 / m) }
";

#[test]
fn an_argument_that_is_read_at_sample_is_evaluated_only_where_its_branch_is_chosen() {
    // §11.5: `sum`'s input is of `sample`, so `x * (100 / d)` is under the choice. d = 0 panics at the first chosen sample (the third, x = 3) and nowhere else; with d = 1 the instance adds 200 and 300
    // (the samples 1 and 2), and the samples it is not chosen at keep `x`.
    let src = format!(
        "{PARTS}flow f(x: I32 at sample, d: I32 at param) -> I32 at sample {{
  if x > 0 {{ sum~(x * (100 / d)) }} else {{ x }}
}}"
    );
    assert_eq!(run(&src, 0, &[-1, -2, 3, -4]).unwrap_err(), PanicAt::Sample(2));
    assert_eq!(ints(run(&src, 0, &[-1, -2])), [-1, -2]);
    assert_eq!(ints(run(&src, 1, &[-1, 2, 3])), [-1, 200, 500]);
}

#[test]
fn a_binding_of_match_tilde_that_an_argument_reads_at_param_is_made_in_a_branch_of_sample() {
    // §11.5: `two`'s second input is of `param`, so its argument runs whatever `x > 0` chooses, and the binding is `d` where its arm is taken, else 0 (as of `let n = if g { k } else { 0 }`). The argument reads the binding of
    // the inner `match~`, whose object reads the binding of the outer one: d = 3 gives b = 3, c = 4, so x + 8 where x > 0; d = 0 takes the outer arm 0.
    let two = "flow two(x: I32 at sample, g: I32 at param) -> I32 at sample { x + g }\n";
    let flow = |arms: &str| {
        format!(
            "{two}flow f(x: I32 at sample, d: I32 at param) -> I32 at sample {{\n  if x > 0 {{ match~ d {{ {arms} }} }} else {{ x }}\n}}"
        )
    };
    let nested = flow("0 => x, b => match~ b + 1 { 0 => x, c => two~(x, c * 2) }");
    assert_eq!(ints(run(&nested, 3, &[1, -1, 2])), [9, -1, 10]);
    assert_eq!(ints(run(&nested, 0, &[1, -1, 2])), [1, -1, 2]);
    // The guard of an arm before runs for the binding: d = 5 divides by zero at `param`, though no sample chooses the branch. An argument that reads no binding asks no guard (§11.3: a guard is evaluated where the branch is).
    let read = flow("a if 100 / (a - 5) > 0 => x, b => two~(x, b * 2)");
    assert_eq!(run(&read, 5, &[-1, -2]).unwrap_err(), PanicAt::Param);
    let unread = flow("a if 100 / (a - 5) > 0 => x, b => two~(x, d * 2) + b");
    assert_eq!(ints(run(&unread, 5, &[-1, -2])), [-1, -2]);
}

#[test]
fn a_condition_of_a_modifier_read_at_w_is_evaluated_only_where_its_branch_is_chosen() {
    // S-1562 (a): the condition of `when~` is read at the ticks of W, so `100 / d` is under the choice. d = 0 panics at the first chosen sample only.
    let src = "flow f(x: F32 at sample, d: I32 at param) -> F32 at sample {
  if x > 0.0 { acc~(x).when~(100 / d > 0) } else { x }
}";
    let run = |d, xs: &[f32]| go(src, "f", vec![("d", int(IntKind::I32, d))], vec![("x", floats(xs))]);
    assert_eq!(run(0, &[-1.0, -2.0, 3.0]).unwrap_err(), PanicAt::Sample(2));
    same(&outs(run(0, &[-1.0, -2.0])), &[-1.0, -2.0]);
    same(&outs(run(10, &[-1.0, -2.0, 3.0])), &[-1.0, -2.0, 3.0]);
}

#[test]
fn a_binding_that_a_call_reads_has_the_clock_of_what_chooses_its_arm() {
    // §11.5: "状態を持つものが読む腕の束縛のクロックは、その束縛の腕の選ぶ側のクロックのうち最も速いもの". The guard `x > 0` chooses the arm, so `n` is of `sample` and `scaled` reads it there: d = 0 panics at
    // the chosen sample, not at `param` (where a binding of the clock of the object `d` would be read by `scaled`, S-1286).
    let src = format!(
        "{PARTS}flow f(x: I32 at sample, d: I32 at param) -> I32 at sample {{
  match d {{
    n if x > 0 => scaled~(x, n),
    _ => x,
  }}
}}"
    );
    assert_eq!(run(&src, 0, &[-1, 2]).unwrap_err(), PanicAt::Sample(1));
    assert_eq!(ints(run(&src, 0, &[-1, -2])), [-1, -2]);
    assert_eq!(ints(run(&src, 10, &[-1, 2, 3])), [-1, 20, 30]);
}

#[test]
fn a_branch_inside_the_arm_does_not_count_for_the_clock_of_its_binding() {
    // The arm is chosen by `d` (`param`) alone, so `n` is of `param` and `scaled` reads it in its `param` stage, which the inner `if` of `sample` does not stop (§11.5): d = 0 panics at `param`.
    let src = format!(
        "{PARTS}flow f(x: I32 at sample, d: I32 at param) -> I32 at sample {{
  match d {{
    n => if x > 0 {{ scaled~(x, n) }} else {{ x }},
  }}
}}"
    );
    assert_eq!(run(&src, 0, &[-1]).unwrap_err(), PanicAt::Param);
    assert_eq!(ints(run(&src, 10, &[-1, 2])), [-1, 20]);
}

#[test]
fn a_branch_in_the_argument_of_prev_is_chosen_where_it_is_written() {
    // §11.3, S-1233: y is the last value of the argument. a = T F F T F F, x = 1 10 100 1000 10000 100000. The argument: acc(1) = 1; y = 1 > 0 gives 2; y = 2 gives 2; acc adds the 1000 it is chosen
    // with: 1001; then 2 again. So y = 0 1 2 2 1001 2. The condition `^y > 0.0` of the branch in `else` has no value in the first phase (`^y` is the value at the end of the stage) and is read in the second alone.
    let src = "flow f(x: F32 at sample, a: Bool at sample) -> F32 at sample {
  let y = prev~(if a { acc~(x) } else { if ^y > 0.0 { 2.0 } else { 0.0 } })
  y
}";
    let a = [true, false, false, true, false, false];
    let xs = [1.0, 10.0, 100.0, 1000.0, 10000.0, 100000.0];
    let r = go(src, "f", vec![], vec![("x", floats(&xs)), ("a", bools(&a))]);
    same(&outs(r), &[0.0, 1.0, 2.0, 2.0, 1001.0, 2.0]);
}

#[test]
fn a_part_that_takes_an_event_made_in_its_branch_runs_where_the_branch_is_chosen() {
    // §11.5, §11.11: the event of `det` is made inside the branch, so the choice of `sample` is not read at it. gate = T F T T F T, x = 1 2 3 0 4 5 (0 makes no event): a = 1, -, 4, 4, -, 9.
    // (`tests/spec/flow_branch/events_made_inside_values.onsa` is the case of it.)
    let src = "flow det(x: U32 at sample) -> U32 at event { if x != 0 { Some(x) } else { None } }
flow sum(e: U32 at event) -> U32 at sample {
  let n = prev~(^n) + e
  n
}
flow f(gate: Bool at sample, x: U32 at sample) -> U32 at sample {
  if gate { sum~(det~(x)) } else { 0 }
}";
    let gate = [true, false, true, true, false, true];
    let x = [1, 2, 3, 0, 4, 5].map(|n| int(IntKind::U32, n));
    let r = go(src, "f", vec![], vec![("gate", bools(&gate)), ("x", x.to_vec())]).expect("no panic");
    assert_eq!(ints(Ok(r)), [1, 0, 4, 4, 0, 9]);
}

const FOLD: &str = "const NEVER: Bool = false
const ALWAYS: Bool = true
const ZERO: I32 = 0
const C: I32 = 2
flow add(x: I32 at sample, g: I32 at param) -> I32 at sample { x + g }
flow off(x: I32 at sample, n: I32 at init) -> I32 at sample { x + n }
";

/// `process` of `f(x, k, d)` with the body `body` after the flows of `FOLD`, `k` true.
fn folded(body: &str, d: i128, xs: &[i128]) -> Result<Vec<Value>, PanicAt> {
    let src =
        format!("{FOLD}flow f(x: I32 at sample, k: Bool at param, d: I32 at param) -> I32 at sample {{\n{body}\n}}");
    go(&src, "f", vec![("k", Value::Bool(true)), ("d", int(IntKind::I32, d))], vec![("x", i32s(xs))])
}

/// Every part of `body` is in a branch that its constant parts rule out: with d = 0 no stage evaluates an argument of one (`1 / ZERO` at compile time, `100 / d` at `param`), and the output is `x`.
fn runs_no_part(body: &str) {
    let xs = [-1, 2, 3];
    match folded(body, 0, &xs) {
        Ok(out) => assert_eq!(ints(Ok(out)), xs, "{body}"),
        Err(at) => panic!("a panic at {at:?}: {body}"),
    }
}

/// The constant parts do not rule the branch of `body` out: its part has its `param` stage whatever `x` chooses (§11.5), so d = 0 panics there, with no `x` above 0.
fn keeps_the_part(body: &str) {
    assert_eq!(folded(body, 0, &[-1]).unwrap_err(), PanicAt::Param, "{body}");
}

#[test]
fn a_branch_that_the_constant_parts_rule_out_runs_no_part() {
    // S-1555, the four forms of the decision: chosen by `param` and constants.
    runs_no_part("if k { if NEVER { add~(x, 1 / ZERO) } else { x } } else { x }");
    runs_no_part("if NEVER { if k { add~(x, 1 / ZERO) } else { x } } else { x }");
    runs_no_part("if k && NEVER { add~(x, 1 / ZERO) } else { x }");
    runs_no_part("match C {\n 1 if k => add~(x, 1 / ZERO),\n _ => x,\n }");
    // The same with a choosing side of `sample`, which the `param` stage of a part does not read (§11.5).
    runs_no_part("if x > 0 { if NEVER { add~(x, 100 / d) } else { x } } else { x }");
    runs_no_part("if x > 0 && NEVER { add~(x, 100 / d) } else { x }");
    runs_no_part("if NEVER || (x > 0 && !ALWAYS) { add~(x, 100 / d) } else { x }");
    runs_no_part("if x > 0 || ALWAYS { x } else { add~(x, 100 / d) }");
    runs_no_part("if x > 0 && NEVER { off~(x, 1 / ZERO) } else { x }");
}

#[test]
fn an_arm_of_a_constant_object_that_is_never_taken_runs_no_part() {
    // The object is 2: the pattern `1` does not match; an arm before `_` is taken for certain; the binding `n` of the constant object is a constant part of a condition inside.
    runs_no_part("match C {\n 1 if x > 0 => add~(x, 100 / d),\n _ => x,\n }");
    runs_no_part("match C {\n n if n == 2 => x,\n _ => if x > 0 { add~(x, 100 / d) } else { x },\n }");
    runs_no_part("match C {\n n => if x > 0 { if n == 9 { add~(x, 100 / d) } else { x } } else { x },\n }");
    keeps_the_part("match C {\n 2 if x > 0 => add~(x, 100 / d),\n _ => x,\n }");
    keeps_the_part("match C {\n n => if x > 0 { if n == 2 { add~(x, 100 / d) } else { x } } else { x },\n }");
    // The guard of the arm itself rules it out, and an arm before it that is taken for certain does (a later arm whose guard reads `x` is one a stage that reads no `x` would not choose among).
    runs_no_part("match C {\n 2 if x > 0 && NEVER => add~(x, 100 / d),\n _ => x,\n }");
    runs_no_part("match C {\n 2 if ALWAYS => x,\n _ if x > 0 => add~(x, 100 / d),\n _ => x,\n }");
    keeps_the_part("match C {\n 2 if x > 0 => x,\n _ if x > 0 => add~(x, 100 / d),\n _ => x,\n }");
}

#[test]
fn a_branch_that_the_constant_parts_do_not_rule_out_keeps_its_part() {
    keeps_the_part("if x > 0 || NEVER { add~(x, 100 / d) } else { x }");
    keeps_the_part("if x > 0 && ALWAYS { add~(x, 100 / d) } else { x }");
    keeps_the_part("if x > 0 { if !NEVER { add~(x, 100 / d) } else { x } } else { x }");
}

#[test]
fn what_chooses_is_evaluated_as_it_is_written_where_its_branch_runs_no_part() {
    // S-1555: "選ぶ式は書いたとおりに評価する". `100 / d > 0` panics at `param` with d = 0; the part after `&& NEVER` is not evaluated with d = 10 (`1 / ZERO`).
    let body = "if 100 / d > 0 && NEVER { add~(x, 1 / ZERO) } else { x }";
    assert_eq!(folded(body, 0, &[-1]).unwrap_err(), PanicAt::Param);
    assert_eq!(ints(folded(body, 10, &[-1, 2])), [-1, 2]);
}

#[test]
fn a_name_of_a_let_is_followed_into_its_value() {
    // S-1561.
    runs_no_part("let c = x > 0 && NEVER\n if c { add~(x, 100 / d) } else { x }");
    runs_no_part("let a = NEVER\n let b = !a\n let c = x > 0 && !b\n if c { add~(x, 100 / d) } else { x }");
    runs_no_part("let c = NEVER at sample\n if c { add~(x, 100 / d) } else { x }");
    keeps_the_part("let c = x > 0 && ALWAYS\n if c { add~(x, 100 / d) } else { x }");
}

#[test]
fn a_constant_part_that_panics_is_unknown_to_the_fold() {
    // S-1564: the fold gives no error of its own. `1 / ZERO > 0` is not reached as it is written with no `x` above 0.
    let body = "if x > 0 && (1 / ZERO > 0) { add~(x, 100 / d) } else { x }";
    keeps_the_part(body);
    assert_eq!(ints(folded(body, 10, &[-1, -2])), [-1, -2]);
    // `&& NEVER` rules the branch out whatever the panicking part is: no `param` stage with d = 0, and what chooses still panics where it is reached.
    let body = "if x > 0 && ((1 / ZERO > 0) && NEVER) { add~(x, 100 / d) } else { x }";
    assert_eq!(ints(folded(body, 0, &[-1, -2])), [-1, -2]);
    assert_eq!(folded(body, 0, &[-1, 2]).unwrap_err(), PanicAt::Sample(1));
}

#[test]
fn an_arm_whose_guard_folds_to_false_runs_no_part_with_the_object_unknown() {
    // S-1564: the object `x` is unknown; the guard of the arm itself rules it out (the bindings of its pattern are unknown, `NEVER` joined to them is false), an arm before it that is taken for certain does not.
    runs_no_part("match x {\n 1 if NEVER => add~(x, 100 / d),\n _ => x,\n }");
    runs_no_part(
        "match x {\n v if v == 1 && NEVER => add~(x, 100 / d),\n w if NEVER && w == 2 => add~(x, 100 / d),\n _ => x,\n }",
    );
    keeps_the_part("match x {\n 1 if ALWAYS => add~(x, 100 / d),\n _ => x,\n }");
    keeps_the_part("match x {\n _ if ALWAYS => x,\n 1 => add~(x, 100 / d),\n _ => x,\n }");
}

#[test]
fn a_binding_of_a_folded_object_takes_its_value_in_the_guard() {
    // §11.5: "対象が畳んで値が決まり、パターンとガードを上から当てて（束縛はその値を引き継ぐ）". `c` is of `param` and folds.
    runs_no_part("let c = k && NEVER\n match c {\n b if b => add~(x, 1 / ZERO),\n _ => x,\n }");
    runs_no_part("let c = k && NEVER\n match c {\n true => add~(x, 100 / d),\n _ => x,\n }");
    keeps_the_part("let c = k || ALWAYS\n match c {\n b if b && x > 0 => add~(x, 100 / d),\n _ => x,\n }");
}

#[test]
fn a_form_outside_the_list_is_unknown() {
    // S-1564: a value `if`, a comparison and a read of a tuple with a part that is not constant, and a name of a `let` that takes a value apart (S-1561).
    keeps_the_part("if x > 0 && (if k { NEVER } else { false }) { add~(x, 100 / d) } else { x }");
    keeps_the_part("if x > 0 && k != k { add~(x, 100 / d) } else { x }");
    keeps_the_part("if x > 0 && (k, NEVER).1 { add~(x, 100 / d) } else { x }");
    keeps_the_part("let (_, b) = (k, NEVER)\n if x > 0 && b { add~(x, 100 / d) } else { x }");
}

/// `n` numbers in `0 ..< below`, in no order (a fixed seed: the same at each run).
fn mixed(seed: u64, n: usize, below: u64) -> Vec<u64> {
    let mut s = seed;
    let next = move |_| {
        s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        (s >> 33) % below
    };
    (0..n).map(next).collect()
}

/// The two flows `branch` and `held` (the parts in the branches, and the same parts in `let`s before with a `when~` of the choice, §11.5) give the same values for conditions in no order.
fn same_values(branch: &'static str, held: &'static str) {
    let n = 64;
    let x = mixed(1, n, 9).into_iter().map(|v| v as f32 + 1.0).collect::<Vec<_>>();
    let c: Vec<bool> = mixed(2, n, 3).into_iter().map(|v| v != 0).collect();
    let e: Vec<bool> = mixed(3, n, 2).into_iter().map(|v| v != 0).collect();
    let m = mixed(4, n, 3).into_iter().map(i128::from).collect::<Vec<_>>();
    assert!(c.contains(&true) && c.contains(&false) && m.contains(&0) && m.contains(&1) && m.contains(&2));
    let run = |body: &str| {
        let src = format!(
            "flow f(x: F32 at sample, c: Bool at sample, e: Bool at sample, m: I32 at sample) -> F32 at sample {{\n{body}\n}}"
        );
        let inputs = vec![("x", floats(&x)), ("c", bools(&c)), ("e", bools(&e)), ("m", i32s(&m))];
        outs(go(&src, "f", vec![], inputs))
    };
    same(&run(branch), &run(held));
}

#[test]
fn a_part_in_a_branch_gives_the_values_of_a_let_with_when_before() {
    same_values("if c { acc~(x) } else { 0.0 }", "let y = acc~(x).when~(c)\n if c { y } else { 0.0 }");
    same_values(
        "if c { if e { acc~(x) } else { 1.0 } } else { acc~(x * 2.0) }",
        "let y = acc~(x).when~(c && e)\n let z = acc~(x * 2.0).when~(!c)\n if c { if e { y } else { 1.0 } } else { z }",
    );
    same_values(
        "match m {\n 0 => acc~(x),\n 1 => acc~(acc~(x)),\n _ => -1.0,\n }",
        "let a = acc~(x).when~(m == 0)\n let b = acc~(acc~(x).when~(m == 1)).when~(m == 1)\n match m {\n 0 => a,\n 1 => b,\n _ => -1.0,\n }",
    );
}

#[test]
fn the_slower_ticks_of_a_part_in_a_branch_are_counted_as_with_a_when_before() {
    // §11.5: "中の刻みの数え方と順（格子、§11.9 の集めて配る時点…）は、連鎖の一番外に `when~` を書いた形と同じである". `ticks` counts its own ticks of `sample / 4` on the
    // grid of the frames the part ran; the calls are in the `then`, in the `else` and in both.
    const SLOW: &str = "flow ticks(p: U32 at param) -> U32 at sample {
  let n = prev~(^n) + (p at (sample / 4))
  n at sample
}
";
    let n = 64;
    let x = u32s(&mixed(5, n, 9).into_iter().map(i128::from).collect::<Vec<_>>());
    let c: Vec<bool> = mixed(6, n, 3).into_iter().map(|v| v != 0).collect();
    let run = |body: &str| {
        let src = format!("{SLOW}flow f(x: U32 at sample, c: Bool at sample) -> U32 at sample {{\n{body}\n}}");
        ints(go(&src, "f", vec![], vec![("x", x.clone()), ("c", bools(&c))]))
    };
    for (branch, held) in [
        ("if c { ticks~(1) } else { x }", "let y = ticks~(1).when~(c)\n if c { y } else { x }"),
        ("if !c { x } else { ticks~(1) }", "let y = ticks~(1).when~(c)\n if !c { x } else { y }"),
        (
            "if c { ticks~(2) } else { ticks~(3) }",
            "let y = ticks~(2).when~(c)\n let z = ticks~(3).when~(!c)\n if c { y } else { z }",
        ),
        // A condition of a modifier that is a name of `sample / 4`: the part reads the last value of it at its own ticks (§11.10), where the branch is chosen by a value of `sample`.
        (
            "let t = sample_tick() at (sample / 4)\n let r = t % 3 == 0\n if c { ticks~(1).reset_if~(r) } else { x }",
            "let t = sample_tick() at (sample / 4)\n let r = t % 3 == 0\n let y = ticks~(1).reset_if~(r).when~(c)\n if c { y } else { x }",
        ),
        (
            "let t = sample_tick() at (sample / 4)\n let w = t % 8 == 0\n if c { ticks~(1).when~(w) } else { x }",
            "let t = sample_tick() at (sample / 4)\n let w = t % 8 == 0\n let y = ticks~(1).when~(w).when~(c)\n if c { y } else { x }",
        ),
    ] {
        assert_eq!(run(branch), run(held), "{branch}");
    }
}

#[test]
fn the_last_value_of_a_maker_that_stops_with_its_branch_is_read_where_it_gives_no_event() {
    // S-1557 (`tests/spec/flow_branch/events_last_value.onsa` is the case of it). gate = f t t f f t t f t, x = 9 0 5 7 8 0 4 3 0: the maker moves where the gate holds, so
    // there is no event before the frame 2, and the last ones are 5 and 4.
    let src = "flow pulse(x: U32 at sample) -> U32 at event { if x != 0 { Some(x) } else { None } }
flow f(gate: Bool at sample, x: U32 at sample) -> U32 at sample {
  if gate { pulse~(x) } else { 100 }
}";
    let gate = [false, true, true, false, false, true, true, false, true];
    let x = u32s(&[9, 0, 5, 7, 8, 0, 4, 3, 0]);
    let r = go(src, "f", vec![], vec![("gate", bools(&gate)), ("x", x)]);
    assert_eq!(ints(r), [100, 0, 5, 100, 100, 5, 4, 100, 4]);
    // Each maker has its own, in the branches of one `if` and in the replicas of a `par`.
    let src = "flow pulse(x: U32 at sample) -> U32 at event { if x != 0 { Some(x) } else { None } }
flow two(gate: Bool at sample, x: U32 at sample, y: U32 at sample) -> U32 at sample {
  if gate { pulse~(x) } else { pulse~(y) }
}
flow reps(gate: Bool at sample, x: U32 at sample) -> U32 at sample {
  let v = par i in 0 ..< 2 { if gate { pulse~(x * (i + 1)) } else { 100 } }
  v[0] * 1000 + v[1]
}";
    let gate = bools(&[true, false, true, false, true, false, true, false]);
    let (x, y) = (u32s(&[1, 7, 0, 8, 0, 9, 5, 1]), u32s(&[6, 2, 5, 0, 3, 0, 1, 4]));
    let r = go(src, "two", vec![], vec![("gate", gate), ("x", x), ("y", y)]);
    assert_eq!(ints(r), [1, 2, 1, 2, 1, 2, 5, 4]);
    let gate = bools(&[true, false, true, true]);
    let r = go(src, "reps", vec![], vec![("gate", gate), ("x", u32s(&[3, 4, 0, 5]))]);
    assert_eq!(ints(r), [3006, 100100, 3006, 5010]);
}

#[test]
fn a_later_condition_of_an_if_tilde_chain_is_not_evaluated_where_an_earlier_one_holds() {
    // §11.5: the conditions of an `if~` chain are read from the top up to the first true one, "後ろの条件とガードは評価しない"; §11.3: a `param` part under `k == 0` is evaluated only where that condition is
    // false. So k = 0 never divides. All the branches run at every frame: the inner `acc~(x)` holds the running sum of x.
    // x = 1 -1 2 with k = 0: the chain gives x, and the outer `acc~` gives 1 0 2. With k = 5 (10 / 5 = 2 < 3) and x = 1 2 -1, the second condition holds where x > 0: the inner sum is 1 3 2, the chain gives 1 3 -1, the outer sum 1 4 3.
    let chain = "if~ k == 0 { x } else if 10 / k < 3 && x > 0.0 { acc~(x) } else { x }";
    let run = |body: &str, k: i128, xs: &[f32]| {
        let src = format!("flow f(x: F32 at sample, k: I32 at param) -> F32 at sample {{\n{body}\n}}");
        outs(go(&src, "f", vec![("k", int(IntKind::I32, k))], vec![("x", floats(xs))]))
    };
    for (body, at_0, at_5) in [
        (chain.to_string(), [1.0, -1.0, 2.0], [1.0, 3.0, -1.0]),
        (format!("acc~({chain})"), [1.0, 0.0, 2.0], [1.0, 4.0, 3.0]),
        (format!("acc~(if~ x > 100.0 {{ x }} else {{ {chain} }})"), [1.0, 0.0, 2.0], [1.0, 4.0, 3.0]),
        (format!("acc~(match~ k > 100 {{ true => acc~(x), false => {chain} }})"), [1.0, 0.0, 2.0], [1.0, 4.0, 3.0]),
    ] {
        same(&run(&body, 0, &[1.0, -1.0, 2.0]), &at_0);
        same(&run(&body, 5, &[1.0, 2.0, -1.0]), &at_5);
    }
}

#[test]
fn the_parts_of_every_branch_of_if_tilde_and_match_tilde_run_at_every_frame() {
    // §11.5: "全ての枝の状態を持つものが進み". x = 1 0 -1 0.3. `nest` is a part with an `if~` in it: it gives the count of its frames where x > 0.25, else x. In the first body, frame 0 chooses 0, the frames 1 and 3 `nest~` (0, then its
    // count 4), the frame 2 the count 3 of the last branch. In the second the frame 0 is the count 1 of the first arm, the others `nest~`: 0, -1 and its count 4. In the third, `nest~` is in a branch of a plain `if` and runs at the
    // chosen frames alone (x > -0.5: 0, 1, 3), so its count at the frame 3 is 3.
    let nest = "flow nest(x: F32 at sample) -> F32 at sample { if~ x > 0.25 { acc~(1.0) } else { x } }";
    for (body, want) in [
        ("if~ x > 0.5 { 0.0 } else if x > -0.5 { nest~(x) } else { acc~(1.0) }", [0.0, 0.0, 3.0, 4.0]),
        ("match~ x > 0.5 { true => acc~(1.0), false => nest~(x) }", [1.0, 0.0, -1.0, 4.0]),
        ("if x > -0.5 { nest~(x) } else { -1.0 }", [1.0, 0.0, -1.0, 3.0]),
    ] {
        let src = format!("{nest}\nflow f(x: F32 at sample) -> F32 at sample {{\n{body}\n}}");
        same(&outs(go(&src, "f", vec![], vec![("x", floats(&[1.0, 0.0, -1.0, 0.3]))])), &want);
    }
}
