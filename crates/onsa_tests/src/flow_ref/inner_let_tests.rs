//! The lets of nested blocks on the evaluator (M11-06 A, S-1513): a let that is one local binding where its block is evaluated. The values and the panic places are the ones the cases of `tests/spec/flow/flow_inner_let_*.onsa`
//! derive by hand from §11.2, §11.3 and §3.5; the checker still stops those flows at the E0200 of the feature, so the evaluator is run on them here. What the evaluator does not have yet is `Unavailable`, never a value.

use onsa_diag::Span;

use super::expr_tests::{def_named, with_checked};
use super::flow::{Inst, Instance, Outcome, PanicAt, Plans};
use super::interp_host::Wrappers;
use super::reread::Stages;
use super::scalar::Fault;
use super::sema_view::View;
use super::state_tests::{f32s, same};
use super::value::{IntKind, Value};
use super::walk::{Skip, Verdict, run_case};
use crate::case;

fn text(name: &str) -> String {
    let path = case::repo_root().join("tests/spec/flow").join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn u32s(v: &[u32]) -> Vec<Value> {
    v.iter().map(|x| Value::int(IntKind::U32, i128::from(*x))).collect()
}

fn i32s(v: &[i32]) -> Vec<Value> {
    v.iter().map(|x| Value::int(IntKind::I32, i128::from(*x))).collect()
}

fn ints(v: &[Value]) -> Vec<i128> {
    v.iter()
        .map(|x| match x {
            Value::Int(_, n, _) => *n,
            other => panic!("not an integer: {other:?}"),
        })
        .collect()
}

fn line(src: &str, at: Span) -> usize {
    1 + src[..at.start as usize].matches('\n').count()
}

#[test]
fn the_tests_of_the_cases_hold_on_the_evaluator() {
    onsa_diag::stack::run(|| {
        let (cases, errors) = case::all();
        assert!(errors.is_empty(), "{errors:?}");
        let wrappers = Wrappers::default();
        // The tests that are not run: the one of the events a flow gives (a `Span`, W10-07: `the_events_of_blocks_with_lets`), and, while the checker stops the package, the one with a generic function, which the evaluator hands to the host, which has no
        // Core of it then.
        for (name, tests) in [
            ("values", 12),
            ("forms", 13),
            ("eval", 14),
            ("condition_at", 4),
            ("part_arms", 14),
            ("part_replicas", 12),
            ("part_inputs", 10),
            ("part_run", 7),
        ] {
            let path = format!("tests/spec/flow/flow_inner_let_{name}.onsa");
            let case = cases.iter().find(|c| c.path == path).unwrap_or_else(|| panic!("{path}: no such case"));
            let setup = case.setup.as_ref().unwrap_or_else(|e| panic!("{path}: {e}"));
            let run = run_case(setup.input.clone(), &wrappers).unwrap_or_else(|e| panic!("{path}: {e}"));
            assert_eq!(run.tests.len(), tests, "{path}");
            for t in run.tests {
                let generic = name == "part_arms" && t.name == "a let of a generic function read by a part";
                if generic && t.verdict == Verdict::Unavailable("a case with no Core") {
                    continue;
                }
                let skipped = name == "forms" && t.name == "a let in the expression of an output of events";
                let want = if skipped { Verdict::Skipped(Skip::Layout) } else { Verdict::Ok };
                assert_eq!(t.verdict, want, "{path}: {}", t.name);
            }
        }
    });
}

/// Frames of a `U32` flow of one input `x`: its outputs, or the line of the panic and its frame.
fn frames(src: &str, name: &'static str, xs: &[u32]) -> Result<Vec<i128>, (usize, usize)> {
    let (text, xs) = (src.to_string(), u32s(xs));
    with_checked(src, false, move |a| {
        let mut me = Instance::init(View::new(a), def_named(a, name), 8.0, &[], None).expect(name);
        match me.process_outcome(&[], &[("x", &xs)], xs.len(), None).expect(name) {
            Outcome::Ok(out) => Ok(ints(&out)),
            Outcome::Panic { at: PanicAt::Sample(frame), stop } => Err((line(&text, stop.at), frame)),
            Outcome::Panic { at, stop } => panic!("{name}: a panic of {at:?}: {:?}", stop.fault),
        }
    })
}

// The `[[test.host]]` steps of the case, which the runner of the cases gives to C: the lines are the `panic_line` of the header, and frame 0 (x = 1) never panics.
#[test]
fn the_order_of_the_lets_is_seen_in_the_first_panic() {
    let src = text("flow_inner_let_order_c.onsa");
    for (flow, bad, at) in [
        ("index_first", 14, 194),
        ("index_first", 0, 195),
        ("division_first", 14, 206),
        ("division_first", 4, 207),
        ("underscore_first", 14, 218),
        ("underscore_first", 4, 219),
        ("operand_before", 14, 227),
        ("operand_before", 0, 228),
        ("operand_after", 14, 238),
        ("operand_after", 4, 240),
        ("arguments", 14, 248),
        ("arguments", 0, 250),
        ("and_sides", 14, 259),
        ("and_sides", 0, 260),
        ("nested", 14, 271),
        ("nested", 4, 274),
        ("before_a_later_let", 14, 284),
        ("guards", 14, 295),
        ("guards", 0, 297),
        ("replicas", 14, 308),
        ("replicas", 0, 309),
    ] {
        assert_eq!(frames(&src, flow, &[1, bad]), Err((at, 1)), "{flow} with x = {bad}");
    }
    for (flow, out) in [
        ("index_first", 120),
        ("underscore_first", 20),
        ("operand_before", 120),
        ("arguments", 120),
        ("and_sides", 1),
        ("nested", 120),
        ("guards", 1),
        ("replicas", 241),
    ] {
        assert_eq!(frames(&src, flow, &[1, 1]), Ok(vec![out, out]), "{flow}");
    }
    assert_eq!(frames(&src, "values", &[0, 1, 2, 3, 4]), Ok(vec![4, 11, 4, 102, 9]));
}

#[test]
fn the_events_of_blocks_with_lets() {
    // flow_inner_let_forms.onsa: x = [-2, 0, 1, 5] gives (0, 200), (2, 3), (3, 11) and, of the block as a `let` of the body, (3, 15). flow_inner_let_order_c.onsa `emits`: x = [1, 2, 5, 0] gives (0, 4), (2, 16).
    let (forms, order) = ("flow_inner_let_forms.onsa", "flow_inner_let_order_c.onsa");
    let given = [
        (forms, "split_events", i32s(&[-2, 0, 1, 5]), vec![(0, 200), (2, 3), (3, 11)]),
        (forms, "split_events_of_a_block", i32s(&[-2, 0, 1, 5]), vec![(3, 15)]),
        (order, "emits", u32s(&[1, 2, 5, 0]), vec![(0, 4), (2, 16)]),
    ];
    for (file, name, xs, want) in given {
        let got = with_checked(&text(file), false, move |a| {
            let mut me = Instance::init(View::new(a), def_named(a, name), 8.0, &[], None).expect(name);
            let (_, events) = me.process_events(&[], &[("x", &xs)], xs.len(), &[], None).expect(name);
            events
                .iter()
                .map(|(frame, v)| match v {
                    Value::Int(_, n, _) => (*frame, *n),
                    other => panic!("{name}: {other:?}"),
                })
                .collect::<Vec<_>>()
        });
        assert_eq!(got, want, "{name}");
    }
}

/// `init`, a `process` of no frame and one of `xs` with the `param` `d`: the panic of a call as `(stage, line)`.
fn called(body: &str, d: i32, xs: &[i32]) -> Result<Vec<i128>, (PanicAt, usize)> {
    let src = format!("flow f(x: I32 at sample, d: I32 at param) -> I32 at sample {{\n{body}\n}}\n");
    let (text, xs) = (src.clone(), i32s(xs));
    with_checked(&src, false, move |a| {
        let mut me = Instance::init(View::new(a), def_named(a, "f"), 8.0, &[], None).expect("init");
        let params = [("d", Value::int(IntKind::I32, i128::from(d)))];
        let empty: &[Value] = &[];
        match me.process_outcome(&params, &[("x", empty)], 0, None).expect("a call of no frame") {
            Outcome::Ok(_) => {}
            Outcome::Panic { at, stop } => return Err((at, line(&text, stop.at))),
        }
        match me.process_outcome(&params, &[("x", &xs)], xs.len(), None).expect("process") {
            Outcome::Ok(out) => Ok(ints(&out)),
            Outcome::Panic { at, stop } => Err((at, line(&text, stop.at))),
        }
    })
}

#[test]
fn a_condition_that_is_a_let_of_a_block_chooses_where_it_is_read() {
    // §11.3: a part under a condition of `sample` is evaluated where the branch is reached, and "`let` の名前を条件にしても同じである": no panic in the call of no frame nor in the frame with x <= 0.
    let body = "  let y = {\n    let s = x > 0\n    if s { 100 / d } else { 7 }\n  }\n  y";
    assert_eq!(called(body, 0, &[0, -1]), Ok(vec![7, 7]));
    assert_eq!(called(body, 0, &[0, 1]), Err((PanicAt::Sample(1), 4)));
    assert_eq!(called(body, 5, &[0, 1]), Ok(vec![7, 20]));
    let right = "  let y = {\n    let s = x > 0\n    s && 100 / d > 1\n  }\n  if y { 1 } else { 0 }";
    assert_eq!(called(right, 0, &[0, -1]), Ok(vec![0, 0]));
    // The object and the guard of a `match` that are lets of a block.
    let object =
        "  let y = {\n    let s = x\n    match s {\n      v if v > 0 => 100 / d,\n      _ => 7,\n    }\n  }\n  y";
    assert_eq!(called(object, 0, &[0, -1]), Ok(vec![7, 7]));
    // A condition of `param` that is a let of the block, with nothing for `param` to make under it.
    let param = "  let y = {\n    let k = d > 0\n    if k { x } else { -x }\n  }\n  y";
    assert_eq!(called(param, 1, &[2, 3]), Ok(vec![2, 3]));
    assert_eq!(called(param, 0, &[2, 3]), Ok(vec![-2, -3]));
    // Lets in the object of a `match` and in its arm, which reads the binding.
    let both =
        "  match ({\n    let m = x + 2\n    m\n  }) {\n    k => {\n      let w = k * 10\n      w + d\n    },\n  }";
    assert_eq!(called(both, 1, &[0, 1]), Ok(vec![21, 31]));
    // Constants of a block: the same value, whichever stage reads them.
    let constants = "  let y = {\n    let a = 2\n    let b = a * 3\n    b + x\n  }\n  y";
    assert_eq!(called(constants, 1, &[0, 1]), Ok(vec![6, 7]));
}

const LATER: Fault = Fault::Unavailable("a let of a block of a later unit");

#[test]
fn the_lets_of_later_units_are_unavailable() {
    let flow = |body: &str| {
        format!("flow f(x: F32 at sample, p: F32 at param, e: F32 at event) -> F32 at sample {{\n{body}\n}}\n")
    };
    // A delay that saves a let, a `^name`, `default`, a let of a faster stage than its block, a loop.
    for body in [
        "  let y = {\n    let a = x\n    prev~(a)\n  }\n  y",
        "  let y: F32 = x + prev~({\n    let a = 0.5 * ^y\n    a\n  })\n  y",
        "  let y: F32 = prev~(^y) + ({\n    let a = x\n    a\n  })\n  y",
        "  let y = {\n    let a default 0.5 = e\n    a + x\n  }\n  y",
        "  let y = {\n    let _ = x\n    p\n  }\n  y",
    ] {
        with_checked(&flow(body), false, move |a| {
            let plans = Plans::default();
            let got = Inst::planned(View::new(a), def_named(a, "f"), &Stages::default(), &plans).map(drop);
            assert_eq!(got.map_err(|stop| stop.fault), Err(LATER), "{body}");
        });
    }
}

#[test]
fn a_part_of_a_stage_before_that_reads_a_let_of_its_block_is_unavailable() {
    // §11.3 makes these at `param`, where the evaluator has no value of `a`: a later unit (the value would be the same, the stage of a panic a guess). A computed part, and the parts under a condition that is a let of the block.
    for body in [
        "  let y = {\n    let a = p + 1.0\n    a * 2.0 + x\n  }\n  y",
        "  let y = {\n    let k = p > 0.0\n    if k { p * 2.0 + x } else { x }\n  }\n  y",
    ] {
        let src = format!("flow f(x: F32 at sample, p: F32 at param) -> F32 at sample {{\n{body}\n}}\n");
        with_checked(&src, false, move |a| {
            let got = Instance::init(View::new(a), def_named(a, "f"), 8.0, &[], None).and_then(|mut me| {
                let p = [("p", Value::F32(1.0))];
                me.process(&p, &[("x", &[Value::F32(0.0)])], 1, None)
            });
            assert_eq!(got.map(drop).map_err(|stop| stop.fault), Err(LATER), "{body}");
        });
    }
}

/// The outputs of `top` on the column `x` with the `param` `p`.
fn outputs(src: &str, p: f32, xs: &[f32]) -> Vec<f32> {
    let xs: Vec<Value> = xs.iter().map(|x| Value::F32(*x)).collect();
    with_checked(src, false, move |a| {
        let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).expect("init");
        let params = [("p", Value::F32(p))];
        f32s(&me.process(&params, &[("x", &xs)], xs.len(), None).expect("process"))
    })
}

#[test]
fn a_block_with_lets_as_the_value_a_delay_saves_and_the_argument_of_a_call() {
    let head = "flow g(x: F32 at sample, k: F32 at param) -> F32 at sample { x * k }\n";
    let flow =
        |body: &str| format!("{head}flow top(x: F32 at sample, p: F32 at param) -> F32 at sample {{\n{body}\n}}\n");
    // §11.3: the block in the first argument of a delay is evaluated at the end of the stage, its lets from the top (2x + 1 of the frame before; `prev~` starts at 0).
    let saved = flow("  prev~({\n    let a = x * 2.0\n    a + 1.0\n  })");
    same(&outputs(&saved, 0.0, &[1.0, 2.0, 3.0]), &[0.0, 3.0, 5.0]);
    // A delay in each replica of a `par`, each with the lets of its index: x + 10 (100 x) of the frame before.
    let replicas = flow(
        "  let ys = par i in 0 ..< 2 {\n    prev~({\n      let a = if i == 0 { x } else { x * 100.0 }\n      a\n    })\n  }\n  ys[0] + ys[1] * 10.0",
    );
    same(&outputs(&replicas, 0.0, &[1.0, 2.0, 3.0]), &[0.0, 1001.0, 2002.0]);
    // The argument of an input of `sample` and of one of `param`: 2x * 3p.
    let argument = flow("  g~({\n    let a = x * 2.0\n    a\n  }, {\n    let b = p * 3.0\n    b\n  })");
    same(&outputs(&argument, 2.0, &[1.0, 2.0]), &[12.0, 24.0]);
    // The lets of a block read a `let` of the body below a `^name`: the clocks of `t` come before those of `r` (r = 2x + 1, q = r of the frame before).
    let order = flow(
        "  let q: F32 = prev~(^r)\n  let t = x * 2.0\n  let r = {\n    let s = t\n    s + 1.0\n  }\n  let _ = r\n  q",
    );
    same(&outputs(&order, 0.0, &[1.0, 2.0, 3.0]), &[0.0, 3.0, 5.0]);
}

#[test]
fn an_event_read_through_a_let_and_under_a_condition_that_is_a_let() {
    // §11.11: an event value is read at `sample` as the last one, `T.default()` before the first; a let that only takes its name reads it where it is read (§11.3). Events of 2 at the frame 1 and 5 at the frame 3; x > 0 but at 2.
    let src = "flow top(x: F32 at sample, e: F32 at event) -> F32 at sample {\n  let y = {\n    let v = e\n    v + x\n  }\n  let z = {\n    let a = x > 0.0\n    if a { e } else { 100.0 }\n  }\n  y * 1000.0 + z\n}\n";
    let got = with_checked(src, false, |a| {
        let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).expect("init");
        let xs: Vec<Value> = [1.0, 1.0, -1.0, 1.0].iter().map(|x| Value::F32(*x)).collect();
        let given = [(1, "e".to_string(), Value::F32(2.0)), (3, "e".to_string(), Value::F32(5.0))];
        f32s(&me.process_events(&[], &[("x", &xs)], 4, &given, None).expect("process").0)
    });
    same(&got, &[1000.0, 3002.0, 1100.0, 6005.0]);
}
