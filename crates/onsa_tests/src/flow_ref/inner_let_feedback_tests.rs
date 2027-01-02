//! The feedback and the saves through the lets of nested blocks on the evaluator (M11-06 Bb1, S-1513): a `^name` of a `let` of the same or an enclosing block, loops through parts, and delays that store a let of a block around
//! them, in each replica of a `par`. The values and the panic places are derived by hand from §3.5, §11.2, §11.3, §11.9 and §11.10; statements in the first argument of a delay are in `inner_let_stage_tests`.

use onsa_diag::Span;

use super::expr_tests::{def_named, with_checked};
use super::flow::{Instance, Outcome, PanicAt};
use super::interp_host::Wrappers;
use super::scalar::Fault;
use super::sema_view::View;
use super::value::{IntKind, Value};
use super::walk::{Verdict, run_case};
use crate::case;

const CASE: &str = "tests/spec/flow/flow_inner_let_feedback.onsa";
const LATER: Fault = Fault::Unavailable("a let of a block of a later unit");
const FLOWS: &str = "flow ticks() -> U32 at sample {\n  let n: U32 = prev~(^n) + 1\n  n\n}\n";

fn line(src: &str, at: Span) -> usize {
    1 + src[..at.start as usize].matches('\n').count()
}

fn u32s(v: &[u32]) -> Vec<Value> {
    v.iter().map(|x| Value::int(IntKind::U32, i128::from(*x))).collect()
}

fn ints(v: &[Value]) -> Vec<i128> {
    v.iter()
        .map(|x| match x {
            Value::Int(_, n, _) => *n,
            other => panic!("not an integer: {other:?}"),
        })
        .collect()
}

/// The frames of `top` after `init`, in one `process` with the columns of `x` (`U32`) and `g`, `h` (`Bool`).
fn run(body: &str, xs: &[u32], flags: &[(&'static str, &[bool])]) -> Result<Vec<i128>, Fault> {
    let inputs: String = flags.iter().map(|(n, _)| format!(", {n}: Bool at sample")).collect();
    let src = format!("{FLOWS}flow top(x: U32 at sample{inputs}) -> U32 at sample {{\n{body}\n}}\n");
    let (xs, flags) =
        (u32s(xs), flags.iter().map(|(n, c)| (*n, c.iter().map(|b| Value::Bool(*b)).collect())).collect::<Vec<_>>());
    with_checked(&src, false, move |a| {
        let mut columns: Vec<(&str, &[Value])> = vec![("x", &xs)];
        columns.extend(flags.iter().map(|(n, c): &(&str, Vec<Value>)| (*n, c.as_slice())));
        let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).map_err(|stop| stop.fault)?;
        me.process(&[], &columns, xs.len(), None).map(|out| ints(&out)).map_err(|stop| stop.fault)
    })
}

#[test]
fn the_tests_of_the_feedback_case_hold_on_the_evaluator() {
    onsa_diag::stack::run(|| {
        let (cases, errors) = case::all();
        assert!(errors.is_empty(), "{errors:?}");
        let case = cases.iter().find(|c| c.path == CASE).unwrap_or_else(|| panic!("{CASE}: no such case"));
        let setup = case.setup.as_ref().unwrap_or_else(|e| panic!("{CASE}: {e}"));
        let run = run_case(setup.input.clone(), &Wrappers::default()).unwrap_or_else(|e| panic!("{CASE}: {e}"));
        assert_eq!(run.tests.len(), 16, "{CASE}");
        for t in run.tests {
            assert_eq!(t.verdict, Verdict::Ok, "{CASE}: {}", t.name);
        }
    });
}

/// A step of a `[[test.host]]` sequence: the inputs of a `process` and what it gives, or `None` for `reset`.
type Step = Option<(&'static [u32], Result<&'static [i128], usize>)>;

// The steps of the header of the case: the lines are its `panic_line`.
#[test]
fn the_host_sequences_of_the_feedback_case_give_the_values_and_the_first_panic() {
    let src = std::fs::read_to_string(case::repo_root().join(CASE)).expect(CASE);
    let sequences: [(&str, &[Step]); 4] = [
        (
            "stored_at_the_end",
            &[
                Some((&[1, 2], Ok(&[100, 150]))),
                Some((&[35], Err(553))),
                None,
                Some((&[7], Err(551))),
                None,
                Some((&[5], Err(553))),
            ],
        ),
        (
            "loop_in_place",
            &[
                Some((&[1, 2], Ok(&[200, 100]))),
                Some((&[35], Err(561))),
                None,
                Some((&[5], Err(565))),
                None,
                Some((&[7], Err(561))),
            ],
        ),
        ("loop_panics_later", &[Some((&[5, 5, 5], Ok(&[2, 3, 5]))), Some((&[5], Err(573)))]),
        (
            "replicas_store_last",
            &[
                Some((&[1, 2], Ok(&[150, 233]))),
                Some((&[15], Err(583))),
                None,
                Some((&[5], Err(584))),
                None,
                Some((&[3], Err(583))),
            ],
        ),
    ];
    for (flow, steps) in sequences {
        let text = src.clone();
        with_checked(&src, false, move |a| {
            let mut me = Instance::init(View::new(a), def_named(a, flow), 8.0, &[], None).expect(flow);
            for (k, step) in steps.iter().enumerate() {
                let Some((xs, want)) = step else {
                    me.reset();
                    continue;
                };
                let got = match me.process_outcome(&[], &[("x", &u32s(xs))], xs.len(), None).expect(flow) {
                    Outcome::Ok(out) => Ok(ints(&out)),
                    Outcome::Panic { at: PanicAt::Sample(_), stop } => Err(line(&text, stop.at)),
                    Outcome::Panic { at, stop } => panic!("{flow}: a panic of {at:?}: {:?}", stop.fault),
                };
                assert_eq!(got, want.map(<[i128]>::to_vec), "{flow}: step {k}");
            }
        });
    }
}

#[test]
fn a_loop_through_the_lets_of_blocks_ticks_with_what_enters_it() {
    // §11.3: the loop has the clock that enters it from outside, `sample / 2` of the part here (1, 2, 3, … of its ticks): y is 1, 3, 6, 10 at them and is held between them. At `sample` it would be 1, 2, 4, 6, ….
    let want = Ok(vec![1, 1, 3, 3, 6, 6, 10, 10]);
    let x = [0; 8];
    for body in [
        // The loop is inside the block; then it goes out of the block to the `let` that holds it.
        "  let y = {\n    let a: U32 = prev~(^b)\n    let b: U32 = a + ticks~().down~(2)\n    b\n  }\n  y at sample",
        "  let y: U32 = {\n    let a: U32 = prev~(^y)\n    a + ticks~().down~(2)\n  }\n  y at sample",
    ] {
        assert_eq!(run(body, &x, &[]), want, "{body}");
    }
    // Each replica has its loop: i = 0 as above, i = 1 twice that.
    let replicas = "  let ys = par i in 0 ..< 2 {\n    let y: U32 = prev~(^y) + ticks~().down~(2) * (i + 1)\n    y\n  }\n  (ys[0] * 100 + ys[1]) at sample";
    assert_eq!(run(replicas, &x, &[]), Ok(vec![102, 102, 306, 306, 612, 612, 1020, 1020]));
    // The loop goes through the block of a `par` to a later `let` outside it: t = 2 * (t before) + 1 + tick.
    let out = "  let ys = par i in 0 ..< 2 {\n    let a: U32 = prev~(^t) + i\n    a\n  }\n  let t: U32 = ys[0] + ys[1] + ticks~().down~(2)\n  t at sample";
    assert_eq!(run(out, &x, &[]), Ok(vec![2, 2, 7, 7, 18, 18, 41, 41]));
}

#[test]
fn a_loop_of_events_through_a_let_of_a_block() {
    // §11.11: b is the sum of the events so far (5, then 12 and 14 at the frame 2), read at `sample` as the last one.
    let src = "flow top(x: U32 at sample, m: U32 at event) -> U32 at sample {\n  let b: U32 default 0 = {\n    let a: U32 = prev~(^b)\n    a + m\n  }\n  (b at sample) +% x\n}\n";
    let got = with_checked(src, false, |a| {
        let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).expect("init");
        let xs = u32s(&[0, 0, 0, 0]);
        let m = |f, v| (f, "m".to_string(), Value::int(IntKind::U32, v));
        ints(&me.process_events(&[], &[("x", &xs)], 4, &[m(1, 5), m(2, 7), m(2, 2)], None).expect("process").0)
    });
    assert_eq!(got, [0, 5, 14, 14]);
}

#[test]
fn a_caret_of_a_later_let_reads_the_value_of_the_end_of_the_stage() {
    // Two `^name`s of later lets of one replica: prev of q + r = (x + i) * 11.
    let replica = "  let ys = par i in 0 ..< 2 {\n    let a: U32 = prev~(^q + ^r)\n    let q: U32 = x + i\n    let r: U32 = q * 10\n    a\n  }\n  ys[0] * 1000 + ys[1]";
    assert_eq!(run(replica, &[1, 2, 3], &[]), Ok(vec![0, 11_022, 22_033]));
    // Lets that only take a name of `param`, `init` or `sample` (§11.3), in the body and in a block: the value of the frame before, of the call before after a change of `p`.
    for body in [
        "  let a: U32 = prev~(^s) * 1000 + prev~(^k) * 10 + prev~(^n)\n  let s = p\n  let k = x\n  let n = c\n  a",
        "  {\n    let a: U32 = prev~(^s) * 1000 + prev~(^k) * 10 + prev~(^n)\n    let s = p\n    let k = x\n    let n = c\n    a\n  }",
    ] {
        let src =
            format!("flow top(x: U32 at sample, p: U32 at param, c: U32 at init) -> U32 at sample {{\n{body}\n}}\n");
        with_checked(&src, false, move |a| {
            let config = [("c", Value::int(IntKind::U32, 7))];
            let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &config, None).expect("init");
            let mut call = |p: i128, x: &[u32]| {
                let p = [("p", Value::int(IntKind::U32, p))];
                ints(&me.process(&p, &[("x", &u32s(x))], x.len(), None).expect("process"))
            };
            assert_eq!(call(3, &[1, 2]), [0, 3017], "{body}");
            assert_eq!(call(5, &[3, 4]), [3027, 5037], "{body}");
        });
    }
}

#[test]
fn each_replica_stores_the_lets_of_its_own_blocks() {
    // The delay of the inner `par` stores `t` of its replica and `a` of the replica around it: 11 a + j, with a = x + 3 i, of the frame before.
    let body = "  let r = par i in 0 ..< 2 {\n    let a = x + i * 3\n    let s = par j in 0 ..< 2 {\n      let t = a * 10 + j\n      prev~(t + a)\n    }\n    s[0] * 100 + s[1]\n  }\n  r[0] * 10000 + r[1]";
    assert_eq!(run(body, &[1, 2, 3], &[]), Ok(vec![0, 1112_4445, 2223_5556]));
}

#[test]
fn the_delays_with_modifiers_store_the_lets_of_their_replica() {
    // §11.10: `reset_if~` puts the delay back before it is read in the frame 2; `when~` stops the other at the frames 1 and 2 and holds its output.
    let body = "  let r = par i in 0 ..< 2 {\n    let t = x * (i + 1)\n    prev~(t).reset_if~(g) * 100 + prev~(t + 1).when~(h)\n  }\n  r[0] * 10000 + r[1]";
    let g: &[bool] = &[false, false, true, false, false];
    let h: &[bool] = &[true, false, false, true, true];
    assert_eq!(run(body, &[1, 2, 3, 4, 5], &[("g", g), ("h", h)]), Ok(vec![0, 100_0200, 0, 302_0603, 405_0809]));
}

#[test]
fn the_saves_that_read_lets_of_a_block_panic_in_the_order_of_the_delays() {
    // §11.3: the lets and the output first, then what is saved in the order of the delays in the source, the outer one first. x = 105: the `let` d after the block; 15: both stored values; 3: the inner one; 5: the outer.
    let src = "flow top(x: U32 at sample) -> U32 at sample {\n  let y = {\n    let t = x % 3\n    let s = x % 5\n    prev~(100 / s +\n      prev~(100 / t))\n  }\n  let d = 100 / (x % 7)\n  y + d\n}\n";
    for (bad, want) in [(105, 8), (15, 5), (3, 6), (5, 5)] {
        let got = with_checked(src, false, move |a| {
            let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).expect("init");
            match me.process_outcome(&[], &[("x", &u32s(&[1, bad]))], 2, None).expect("process") {
                Outcome::Panic { at: PanicAt::Sample(frame), stop } => Some((line(src, stop.at), frame)),
                _ => None,
            }
        });
        assert_eq!(got, Some((want, 1)), "x = {bad}");
    }
}

#[test]
fn the_delays_of_slow_ticks_and_events_store_the_lets_of_their_replica() {
    // A let of `sample / 2` (the part: 1, 2, 3, … of its ticks) and one of an event, each stored by the delay of its replica, i = 1 and 2.
    let slow = "  let ys = par i in 1 ..< 3 {\n    let t = ticks~().down~(2) * i\n    prev~(t) * 100 + t\n  }\n  (ys[0] * 100000 + ys[1]) at sample";
    assert_eq!(run(slow, &[0; 6], &[]), Ok(vec![100_002, 100_002, 10_200_204, 10_200_204, 20_300_406, 20_300_406]));
    let src = "flow top(x: U32 at sample, m: U32 at event) -> U32 at sample {\n  let ys = par i in 1 ..< 3 {\n    let t = m *% i\n    prev~(t) *% 100 +% t\n  }\n  ((ys[0] *% 100000 +% ys[1]) at sample) +% x\n}\n";
    let got = with_checked(src, false, |a| {
        let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).expect("init");
        let xs = u32s(&[1, 2, 7, 4, 11, 3, 9, 5]);
        let m = |f, v| (f, "m".to_string(), Value::int(IntKind::U32, v));
        let given = [m(0, 5), m(2, 7), m(2, 2), m(7, 100)];
        ints(&me.process_events(&[], &[("x", &xs)], 8, &given, None).expect("process").0)
    });
    assert_eq!(got, [500_011, 500_012, 70_201_411, 70_201_408, 70_201_415, 70_201_407, 70_201_413, 30_000_605]);
}

#[test]
fn a_caret_of_a_later_alias_of_a_slow_tick_or_an_event_is_of_a_later_unit() {
    for body in [
        "  let t = ticks~().down~(2)\n  let y = {\n    let a: U32 = prev~(^s)\n    let s = t\n    a\n  }\n  y at sample",
        "  let y = {\n    let a: U32 = prev~(^k)\n    let k = 5 at (sample / 4)\n    a\n  }\n  y at sample",
    ] {
        assert_eq!(run(body, &[0], &[]), Err(LATER), "{body}");
    }
}
