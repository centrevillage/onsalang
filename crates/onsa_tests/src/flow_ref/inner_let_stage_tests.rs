//! The statements of the stage of a delay inside its first argument on the evaluator (M11-06 Bb2, S-1513): they are made at the end of the stage with what the delay saves, from the top, but for the lets that a part or a choice there
//! reads (they only take a value, or are constants). Values, states and panics are derived by hand from §3.5, §9.2, §11.2, §11.3, §11.4, §11.9, §11.10 and §11.11.

use onsa_diag::Span;

use super::expr_tests::{def_named, with_checked};
use super::flow::{Instance, Outcome, PanicAt};
use super::interp_host::Wrappers;
use super::scalar::Fault;
use super::sema_view::View;
use super::value::{IntKind, Value};
use super::walk::{Verdict, run_case};
use crate::case;

const CASE: &str = "tests/spec/flow/flow_inner_let_delay_arg.onsa";
const LATER: Fault = Fault::Unavailable("a let of a block of a later unit");
const ACCU: &str = "flow accu(a: U32 at sample) -> U32 at sample {\n  let n: U32 = a + prev~(^n)\n  n\n}\n";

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

type Ran = Result<Vec<i128>, (PanicAt, usize)>;

/// One `process` of `top` of `src` after `init`, with the columns `x` (`U32`) and `g` (`Bool`, when `top` has it) and the events `(frame, value)` of `m`.
fn run(src: &str, xs: &[u32], g: &[u8], events: &[(usize, u32)]) -> Result<Ran, Fault> {
    let (text, xs, g) = (src.to_string(), u32s(xs), g.iter().map(|b| Value::Bool(*b != 0)).collect::<Vec<_>>());
    let events: Vec<_> =
        events.iter().map(|(f, v)| (*f, "m".to_string(), Value::int(IntKind::U32, i128::from(*v)))).collect();
    with_checked(src, true, move |a| {
        let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).map_err(|stop| stop.fault)?;
        let mut columns: Vec<(&str, &[Value])> = vec![("x", &xs)];
        if !g.is_empty() {
            columns.push(("g", &g));
        }
        Ok(match me.process_given(&[], &columns, xs.len(), &events, None).map_err(|stop| stop.fault)? {
            Outcome::Ok(out) => Ok(ints(&out)),
            Outcome::Panic { at, stop } => Err((at, line(&text, stop.at))),
        })
    })
}

#[test]
fn the_tests_of_the_cases_of_the_delay_argument_hold_on_the_evaluator() {
    onsa_diag::stack::run(|| {
        let (cases, errors) = case::all();
        assert!(errors.is_empty(), "{errors:?}");
        for (path, tests) in [(CASE, 9), ("tests/spec/flow/flow_inner_let_later_bb.onsa", 5)] {
            let case = cases.iter().find(|c| c.path == path).unwrap_or_else(|| panic!("{path}: no such case"));
            let setup = case.setup.as_ref().unwrap_or_else(|e| panic!("{path}: {e}"));
            let run = run_case(setup.input.clone(), &Wrappers::default()).unwrap_or_else(|e| panic!("{path}: {e}"));
            assert_eq!(run.tests.len(), tests, "{path}");
            for t in run.tests {
                assert_eq!(t.verdict, Verdict::Ok, "{path}: {}", t.name);
            }
        }
    });
}

/// A step of a `[[test.host]]` sequence: the inputs of a `process` and what it gives, or `None` for `reset`.
type Step = Option<(&'static [u32], Result<&'static [i128], usize>)>;

// The steps of the header of the case: the lines are its `panic_line`.
#[test]
fn the_host_sequences_of_the_delay_argument_case_give_the_values_and_the_first_panic() {
    let src = std::fs::read_to_string(case::repo_root().join(CASE)).expect(CASE);
    let sequences: [(&str, &[Step]); 6] = [
        (
            "argument_at_the_end",
            &[
                Some((&[1, 2], Ok(&[100, 150]))),
                Some((&[35], Err(381))),
                None,
                Some((&[7], Err(378))),
                None,
                Some((&[5], Err(381))),
            ],
        ),
        (
            "argument_from_the_top",
            &[
                Some((&[1, 2], Ok(&[0, 100]))),
                Some((&[35], Err(388))),
                None,
                Some((&[5], Err(389))),
                None,
                Some((&[7], Err(388))),
            ],
        ),
        ("two_delays", &[Some((&[35], Err(396))), None, Some((&[7], Err(397)))]),
        (
            "nested_delays",
            &[
                Some((&[1, 2], Ok(&[0, 100]))),
                Some((&[35], Err(405))),
                None,
                Some((&[7], Err(406))),
                None,
                Some((&[5], Err(405))),
            ],
        ),
        (
            "part_and_lets",
            &[
                Some((&[1, 2], Ok(&[100, 250]))),
                Some((&[35], Err(414))),
                None,
                Some((&[21], Err(414))),
                None,
                Some((&[15], Err(416))),
                None,
                Some((&[5], Err(413))),
            ],
        ),
        ("caret_at_the_end", &[Some((&[1, 1], Ok(&[1, 3]))), Some((&[0], Err(423)))]),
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
fn a_let_of_a_slow_tick_is_made_at_the_end_of_the_tick() {
    // s = 0, 4, 8, 12 at the ticks of `sample / 4`; what the tick stores is s * 10 + the s of the tick before + 1: 1, 41, 85, and `prev~` gives it at the next tick.
    let src = "flow top(x: U32 at sample) -> U32 at sample {\n  let s = sample_tick() at (sample / 4)\n  let y = prev~({\n    let t = s * 10\n    t + prev~(s) + 1\n  })\n  y at sample\n}\n";
    assert_eq!(run(src, &[0; 13], &[], &[]), Ok(Ok(vec![0, 0, 0, 0, 1, 1, 1, 1, 41, 41, 41, 41, 85])));
    // §11.3: `z` panics before `t` at the tick s = 8, as the argument of the delay is evaluated at the end of the tick.
    let src = "flow top(x: U32 at sample) -> U32 at sample {\n  let s = sample_tick() at (sample / 4)\n  let y = prev~({\n    let t = 100 / (8 - s)\n    t + 1\n  })\n  let z = 100 / (8 - s)\n  (y +% z) at sample\n}\n";
    assert_eq!(run(src, &[0; 10], &[], &[]), Ok(Err((PanicAt::Sample(8), 7))));
    // Without the `let` after it the let of the argument panics, at the end of the same tick.
    let src = "flow top(x: U32 at sample) -> U32 at sample {\n  let s = sample_tick() at (sample / 4)\n  let y = prev~({\n    let t = 100 / (8 - s)\n    t + 1\n  })\n  y at sample\n}\n";
    assert_eq!(run(src, &[0; 10], &[], &[]), Ok(Err((PanicAt::Sample(8), 4))));
    // `^y` in a let of the argument is the value of the end of the tick: y = s + 2 * the y before.
    let src = "flow top(x: U32 at sample) -> U32 at sample {\n  let s = sample_tick() at (sample / 4)\n  let y: U32 = s +% prev~({\n    let a = 2 * ^y\n    a\n  })\n  y at sample\n}\n";
    assert_eq!(run(src, &[0; 13], &[], &[]), Ok(Ok(vec![0, 0, 0, 0, 4, 4, 4, 4, 16, 16, 16, 16, 44])));
}

#[test]
fn a_let_of_an_event_is_made_at_the_end_of_the_stage_of_the_event() {
    // The events m = 1, 2, 3 at the frames 0, 2, 3: `prev~` gives 0, then what the event before stored (11, 22). The initial value of the argument is 0 (m is `T.default()`).
    let src = "flow top(x: U32 at sample, m: U32 at event) -> U32 at sample {\n  let y = prev~({\n    let t = m * 10\n    t + m\n  })\n  (y at sample) +% x\n}\n";
    assert_eq!(run(src, &[0; 5], &[], &[(0, 1), (2, 2), (3, 3)]), Ok(Ok(vec![0, 0, 11, 22, 22])));
    // §11.3: at the event m = 5 the `let` z panics before the let of the argument.
    let src = "flow top(x: U32 at sample, m: U32 at event) -> U32 at sample {\n  let y = prev~({\n    let t = 100 / (5 - m)\n    m * 10 + t\n  })\n  let z = 100 / (5 - m)\n  ((y +% z) at sample) +% x\n}\n";
    assert_eq!(run(src, &[0; 6], &[], &[(0, 1), (2, 2), (4, 5)]), Ok(Err((PanicAt::Sample(4), 6))));
}

#[test]
fn the_lets_that_only_take_a_value_are_read_where_a_part_or_a_choice_reads_them() {
    // §11.3, §11.5: the choice of the part is decided where the delay is written, by the name `h` of `g`; `accu` runs only where it holds (1, -, 4, 8).
    let src = format!(
        "{ACCU}flow top(x: U32 at sample, g: Bool at sample) -> U32 at sample {{\n  prev~({{\n    let h = g\n    if h {{\n      accu~(x)\n    }} else {{\n      0\n    }}\n  }})\n}}\n"
    );
    assert_eq!(run(&src, &[1, 2, 3, 4], &[1, 0, 1, 1], &[]), Ok(Ok(vec![0, 1, 0, 4])));
    // A part reads a name taken apart of a `let` around the delay and a constant (the sum of x, times 3).
    let src = format!(
        "{ACCU}flow top(x: U32 at sample) -> U32 at sample {{\n  let pair = (x, x *% 0)\n  prev~({{\n    let (a, b) = pair\n    let c = 3\n    let d = a\n    accu~(d) * c + b\n  }})\n}}\n"
    );
    assert_eq!(run(&src, &[1, 2, 3, 4], &[], &[]), Ok(Ok(vec![0, 3, 9, 18])));
    // A delay with lets that is the argument of a part: its lets are made when it saves (the output panics first, at x = 4).
    let src = "flow inc(a: U32 at sample) -> U32 at sample {\n  a + 1\n}\nflow top(x: U32 at sample) -> U32 at sample {\n  inc~(prev~({\n    let a = x * 10\n    a + 100 / (x % 4)\n  }))\n}\n";
    assert_eq!(run(src, &[1, 2, 3], &[], &[]), Ok(Ok(vec![1, 111, 71])));
    assert_eq!(run(src, &[1, 2, 3, 4], &[], &[]), Ok(Err((PanicAt::Sample(3), 7))));
}

#[test]
fn the_modifiers_stop_and_reset_the_delays_that_store_lets() {
    // §11.10: `when~` stops the delay and holds its output; `reset_if~` puts it back to its `init` before it is read.
    let stopped = "flow top(x: U32 at sample, g: Bool at sample) -> U32 at sample {\n  prev~({\n    let t = x * 10\n    t + 1\n  }).when~(g)\n}\n";
    assert_eq!(run(stopped, &[1, 2, 3, 4, 5], &[1, 0, 0, 1, 1], &[]), Ok(Ok(vec![0, 0, 0, 11, 41])));
    let reset = "flow top(x: U32 at sample, g: Bool at sample) -> U32 at sample {\n  prev~({\n    let t = x * 10\n    t + 1\n  }, 7).reset_if~(g)\n}\n";
    assert_eq!(run(reset, &[1, 2, 3, 4, 5], &[0, 0, 1, 0, 0], &[]), Ok(Ok(vec![7, 11, 7, 31, 41])));
    // An instance stopped: its let of `^n` is not made at those frames (n = x + 2 n of the frame that ran before).
    let part = "flow sum(x: U32 at sample) -> U32 at sample {\n  let n: U32 = x + prev~({\n    let a = ^n\n    a * 2\n  })\n  n\n}\nflow top(x: U32 at sample, g: Bool at sample) -> U32 at sample {\n  sum~(x).when~(g)\n}\n";
    assert_eq!(run(part, &[1; 5], &[1, 1, 0, 1, 1], &[]), Ok(Ok(vec![1, 3, 3, 7, 15])));
}

#[test]
fn a_vdelay_in_the_argument_of_a_delay_reads_its_distance_of_a_computed_let_at_the_end() {
    // §11.3: the `d` of a `vdelay~` in the argument of another delay is read at the end of the stage. d = x - 1 (at least 1) of x = 1, 2, … reads x = 1 from the second frame on; `prev~` gives it a frame later.
    let src = "flow top(x: F32 at sample, g: Bool at sample) -> F32 at sample {\n  prev~({\n    let k = x - 1.0\n    vdelay~(x, k, 4).when~(g)\n  })\n}\n";
    let got = with_checked(src, true, |a| {
        let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).expect("init");
        let xs: Vec<Value> = [1.0, 2.0, 3.0, 4.0, 5.0].map(Value::F32).to_vec();
        let g = vec![Value::Bool(true); 5];
        me.process(&[], &[("x", &xs), ("g", &g)], 5, None).expect("process")
    });
    let got: Vec<f32> = got.iter().map(|v| if let Value::F32(x) = v { *x } else { f32::NAN }).collect();
    assert_eq!(got, [0.0, 0.0, 1.0, 1.0, 1.0]);
}

#[test]
fn the_init_argument_and_the_params_of_the_argument_are_of_their_stages() {
    // §11.4, §11.3: a block with lets as the `init` of a delay is made at `init`; its panic is `init`'s.
    let init = "flow top(x: U32 at sample, k: U32 at init) -> U32 at sample {\n  prev~(x, {\n    let c = 100 / k\n    c * 2\n  })\n}\n";
    // A part of `param` in the argument is made at `param` (p = 3 panics there), the lets that take `p` with it.
    let param = "flow top(x: U32 at sample, p: U32 at param) -> U32 at sample {\n  prev~({\n    let s = p\n    x * s + 100 / (p -% 3)\n  })\n}\n";
    for (src, name, arg, want) in [
        (init, "k", 20, Ok(vec![10, 1, 2])),
        (init, "k", 0, Err((PanicAt::Init, 3))),
        (param, "p", 5, Ok(vec![0, 55, 60])),
        (param, "p", 3, Err((PanicAt::Param, 4))),
    ] {
        let got = with_checked(src, true, move |a| {
            let given = [(name, Value::int(IntKind::U32, arg))];
            let (config, params): (&[_], &[_]) = if name == "k" { (&given, &[]) } else { (&[], &given) };
            let mut me = match Instance::init(View::new(a), def_named(a, "top"), 8.0, config, None) {
                Ok(me) => me,
                Err(stop) => return Err((PanicAt::Init, line(src, stop.at))),
            };
            let xs = u32s(&[1, 2, 3]);
            match me.process_outcome(params, &[("x", &xs)], 3, None).expect("process") {
                Outcome::Ok(out) => Ok(ints(&out)),
                Outcome::Panic { at, stop } => Err((at, line(src, stop.at))),
            }
        });
        assert_eq!(got, want, "{name} = {arg}");
    }
}

#[test]
fn each_replica_binds_the_lets_of_the_argument_for_itself() {
    // a = x (i + 1), b = a of the frame before (a delay in the argument reading a let of it): each replica stores b * 100 + a, `prev~` gives it a frame later.
    let src = "flow top(x: U32 at sample) -> U32 at sample {\n  let ys = par i in 0 ..< 2 {\n    prev~({\n      let a = x * (i + 1)\n      let b = prev~(a)\n      b * 100 + a\n    })\n  }\n  ys[0] * 10000 + ys[1]\n}\n";
    assert_eq!(run(src, &[1, 2, 3], &[], &[]), Ok(Ok(vec![0, 1_0002, 102_0204])));
}

#[test]
fn a_computed_let_that_a_part_reads_and_a_statement_of_another_stage_stay_unavailable() {
    // S-1513 K2 and K3 (E0200 in the compiler): not made by the evaluator, not guessed.
    for body in [
        "  prev~({\n    let t = x * x\n    accu~(t)\n  })",
        "  let y: U32 = x + prev~({\n    let t = prev~(^y)\n    accu~(t)\n  })\n  y",
        "  let y: U32 = x + prev~({\n    let u = ^k * 2\n    x * u\n  })\n  let k = p\n  y",
    ] {
        let src = format!("{ACCU}flow top(x: U32 at sample, p: U32 at param) -> U32 at sample {{\n{body}\n}}\n");
        let got = with_checked(&src, false, |a| {
            Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).map(drop).map_err(|stop| stop.fault)
        });
        assert_eq!(got, Err(LATER), "{body}");
    }
}
