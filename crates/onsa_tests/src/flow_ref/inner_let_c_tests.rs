//! The lets of nested blocks that cross stages on the evaluator (M11-06 C, S-1513): held from `init` and `param`, made at the events and at slower ticks, and the work a stage has in a block whose value is of another stage. By hand from the
//! approved text: §11.3 ("値は `let` に分けても分けなくても同じである"; "中のブロックの `let` の値は、その `let` を書いた位置の式として、読まれるか、どこで読まれるかによらず評価する"; the position of a condition and the stage it is decided at;
//! a computed part of a tick is kept; a let that only takes a name and its fields apart is read where its name is), §11.5 (the calls in branches), §11.9, §11.11, §9.2, §3.5. The checker still stops these flows at the E0200 of the feature.

use onsa_diag::Span;

use super::expr_tests::{def_named, with_checked};
use super::flow::{Instance, Outcome, PanicAt, stage_at};
use super::scalar::Fault;
use super::sema_view::{Stage, View};
use super::value::{IntKind, Value};

const HEAD: &str = "fn slow(n: I32) -> I32 {\n  100 / n\n}\nflow ticks() -> I32 at sample {\n  let n: I32 = prev~(^n) + 1\n  n\n}\nflow accu(x: I32 at sample) -> I32 at sample {\n  let n: I32 = prev~(^n) + x\n  n\n}\nflow trip(x: I32 at sample) -> I32 at sample {\n  let n: I32 = prev~(^n) + x\n  if n >= 3 { 100 / (n - n) } else { n }\n}\nflow div(x: I32 at sample, c: I32 at param) -> I32 at sample {\n  let q = 100 / c\n  x + q\n}\nflow scaled(x: I32 at sample, c: I32 at param) -> I32 at sample {\n  let y: I32 = x * c + prev~(^y)\n  y\n}\nflow mk(x: I32 at sample) -> I32 at event {\n  let n: I32 = prev~(^n) + 1\n  if x > 0 { Some(n * 10) } else { None }\n}\nflow hist(v: I32 at event) -> I32 at sample {\n  let a = prev~(v)\n  let b = prev~(a)\n  (a at sample) * 1000 + (b at sample)\n}\n";

/// `top(x, p, k, m)` with the body `body`; the lines of a panic are counted in `body` (the first is 1; a line of [`HEAD`] is 0 or less).
fn top(event: &str, body: &str) -> (String, i64) {
    let head = format!(
        "{HEAD}flow top(x: I32 at sample, p: I32 at param, k: I32 at init, m: {event} at event) -> I32 at sample {{\n"
    );
    let first = head.matches('\n').count() as i64;
    (format!("{head}{body}\n}}\n"), first)
}

fn int(v: i32) -> Value {
    Value::int(IntKind::I32, i128::from(v))
}

fn line(src: &str, first: i64, at: Span) -> i64 {
    1 + src[..at.start as usize].matches('\n').count() as i64 - first
}

/// One `process`: the `param`, the column of `x` (no frame too) and the events `(frame, value)`.
type Call<'a> = (i32, &'a [i32], &'a [(usize, i32)]);
type Ran = Result<Vec<i128>, (PanicAt, i64)>;

/// A [`Call`] with its own columns.
type Owned = (i32, Vec<i32>, Vec<(usize, i32)>);

/// `init` with `k`, then the calls in one instance; it stops at the first panic.
fn run_with(event: &str, body: &str, k: i32, calls: &[Call], given: fn(i32) -> Value) -> Vec<Ran> {
    let (src, first) = top(event, body);
    let text = src.clone();
    let calls: Vec<Owned> = calls.iter().map(|(p, x, e)| (*p, x.to_vec(), e.to_vec())).collect();
    with_checked(&src, false, move |a| {
        let mut me = match Instance::init(View::new(a), def_named(a, "top"), 8.0, &[("k", int(k))], None) {
            Ok(me) => me,
            Err(stop) => {
                assert!(matches!(stop.fault, Fault::Panic(_)), "{:?}", stop.fault);
                return vec![Err((PanicAt::Init, line(&text, first, stop.at)))];
            }
        };
        let mut ran = Vec::new();
        for (p, xs, events) in calls {
            let column: Vec<Value> = xs.iter().map(|v| int(*v)).collect();
            let events: Vec<_> = events.iter().map(|(n, v)| (*n, "m".to_string(), given(*v))).collect();
            let out = me.process_given(&[("p", int(p))], &[("x", &column)], column.len(), &events, None);
            match out.expect("process") {
                Outcome::Ok(out) => ran.push(Ok(out
                    .iter()
                    .map(|v| match v {
                        Value::Int(_, n, _) => *n,
                        other => panic!("not an integer: {other:?}"),
                    })
                    .collect())),
                Outcome::Panic { at, stop } => {
                    assert!(matches!(stop.fault, Fault::Panic(_)), "{:?}", stop.fault);
                    ran.push(Err((at, line(&text, first, stop.at))));
                    break;
                }
            }
        }
        ran
    })
}

fn run(body: &str, k: i32, calls: &[Call]) -> Vec<Ran> {
    run_with("I32", body, k, calls, int)
}

fn ok(v: &[i128]) -> Ran {
    Ok(v.to_vec())
}

/// The panic of the first call that stops, whatever the line (a panic in a flow of the head).
fn stage_of_panic(ran: Vec<Ran>) -> PanicAt {
    match ran.last() {
        Some(Err((at, _))) => *at,
        other => panic!("no panic: {other:?}"),
    }
}

#[test]
fn lets_of_init_and_param_are_held_for_the_stages_after() {
    // §11.3: k = 2 gives b = 6, a = 7 at `init`; c = a * p and the value c + a at `param`, new at each call.
    let chain = "  x + ({\n    let a = {\n      let b = k * 3\n      b + 1\n    }\n    let c = a * p\n    c + a\n  })";
    assert_eq!(run(chain, 2, &[(3, &[1, 2], &[]), (5, &[3, 4], &[])]), [ok(&[29, 30]), ok(&[45, 46])]);
    // §11.3: a value of `param` that reads the index or a let of the body of a `par` has one for each replica (S-1582).
    let replicas = "  let ys = par i in 0 ..< 2 {\n    let a = p * (if i == 0 { 1 } else { 2 })\n    let b = p + 1\n    let c = a + b\n    x * c\n  }\n  ys[0] + ys[1] * 1000";
    assert_eq!(run(replicas, 0, &[(2, &[1, 2], &[]), (4, &[1], &[])]), [ok(&[7005, 14010]), ok(&[13009])]);
}

#[test]
fn each_let_of_a_block_panics_in_its_own_stage_from_the_top() {
    // The value of the block is of `param`; `b` is of `init`.
    let body = "  x + ({\n    let a = 100 / (p - 1)\n    let b = 100 / k\n    let c = 100 / p\n    a + b + c\n  })";
    assert_eq!(run(body, 0, &[]), [Err((PanicAt::Init, 3))]);
    assert_eq!(run(body, 1, &[(1, &[], &[])]), [Err((PanicAt::Param, 2))]);
    assert_eq!(run(body, 1, &[(0, &[], &[])]), [Err((PanicAt::Param, 4))]);
    assert_eq!(run(body, 1, &[(2, &[1, 2], &[])]), [ok(&[251, 252])]);
    // §3.5: the stages of a frame are in the order of the clocks, so a let of `param` written below one of `sample` panics first.
    let below = "  {\n    let s = 100 / x\n    let q = 100 / p\n    s + q\n  }";
    assert_eq!(run(below, 0, &[(0, &[0], &[])]), [Err((PanicAt::Param, 3))]);
    assert_eq!(run(below, 0, &[(1, &[0], &[])]), [Err((PanicAt::Sample(0), 2))]);
    assert_eq!(run(below, 0, &[(1, &[4], &[])]), [ok(&[125])]);
}

#[test]
fn the_lets_of_a_side_of_init_or_param_are_made_only_when_it_is_taken() {
    let init = "  if k > 0 {\n    let g = slow(k)\n    x + g\n  } else {\n    let h = slow(k + 1)\n    x - h\n  }";
    assert_eq!(run(init, 4, &[(0, &[1], &[])]), [ok(&[26])]);
    assert_eq!(run(init, -3, &[(0, &[1], &[])]), [ok(&[51])]);
    assert_eq!(run(init, 0, &[(0, &[1], &[])]), [ok(&[-99])]);
    assert_eq!(stage_of_panic(run(init, -1, &[])), PanicAt::Init);
    // A side of `param` that a let of the block makes, and a let of the arm that a slow input of a part reads.
    let param = "  {\n    let s = p != 1\n    match s {\n      true => {\n        let c = 100 / p\n        scaled~(x, c) + c\n      },\n      _ => x,\n    }\n  }";
    assert_eq!(run(param, 0, &[(1, &[3], &[]), (50, &[1, 1], &[])]), [ok(&[3]), ok(&[4, 6])]);
    assert_eq!(run(param, 0, &[(0, &[], &[])]), [Err((PanicAt::Param, 5))]);
    // §11.3: "`let` の名前を条件にしても同じである".
    let side = "  {\n    let s = p > 0\n    if s {\n      let t = 100 / (p - 1)\n      t + x\n    } else {\n      x\n    }\n  }";
    assert_eq!(run(side, 0, &[(1, &[], &[])]), [Err((PanicAt::Param, 4))]);
    assert_eq!(run(side, 0, &[(-1, &[7], &[]), (3, &[7], &[])]), [ok(&[7]), ok(&[57])]);
}

#[test]
fn a_right_side_or_a_branch_makes_its_lets_only_when_it_is_taken() {
    // §11.3, §11.5: p = -1 takes the left side, so `100 / (p * p - 1)` of the right one is not made; the value of the `let` is held for the frames.
    let or = "  let z = p < 0 || ({\n    let q = 100 / (p * p - 1)\n    q > 3\n  })\n  if z { x } else { -x }";
    assert_eq!(run(or, 0, &[(-1, &[1, 2], &[]), (0, &[3], &[])]), [ok(&[1, 2]), ok(&[-3])]);
    assert_eq!(run(or, 0, &[(1, &[], &[])]), [Err((PanicAt::Param, 2))]);
    // A let of `sample` in a side of `param` whose value is a constant.
    let and = "  if p > 0 && ({\n    let _ = 100 / x\n    true\n  }) { x } else { -x }";
    assert_eq!(run(and, 0, &[(0, &[1, 0], &[])]), [ok(&[-1, 0])]);
    assert_eq!(run(and, 0, &[(1, &[1, 0], &[])]), [Err((PanicAt::Sample(1), 2))]);
    let branch = "  (if p > 0 {\n    ({\n      let _ = 100 / x\n      1\n    })\n  } else { 2 }) + 10";
    assert_eq!(run(branch, 0, &[(0, &[0], &[])]), [ok(&[12])]);
    assert_eq!(run(branch, 0, &[(1, &[2, 0], &[])]), [Err((PanicAt::Sample(1), 3))]);
    // A computation of an event in a right side that `init` decides, in a form that is of the event.
    let events: &[(usize, i32)] = &[(0, 5), (2, 46)];
    let of_event = "  x + ({\n    let z = k > 0 || ({\n      let v = m * -1\n      v > 0\n    })\n    if z { m } else { -m }\n  })";
    assert_eq!(run(of_event, 0, &[(0, &[1, 2, 3], events)]), [ok(&[-4, -3, -43])]);
    assert_eq!(run(of_event, 1, &[(0, &[1, 2, 3], events)]), [ok(&[6, 7, 49])]);
}

#[test]
fn a_faster_let_of_a_block_of_a_slower_value_is_made_where_it_is_written() {
    // The block is a constant in an expression of `param`: its let of `sample` is made in each frame, not by the call of no frame.
    let inside = "  (p + ({\n    let _ = 100 / x\n    2\n  })) * p";
    assert_eq!(
        run(inside, 0, &[(3, &[], &[]), (3, &[1, 2], &[]), (3, &[1, 0], &[])]),
        [ok(&[]), ok(&[15, 15]), Err((PanicAt::Sample(1), 2))]
    );
    // Two blocks in the order of the evaluation.
    let two = "  ({\n    let _ = 100 / x\n    2\n  }) * ({\n    let _ = 100 / (x - 1)\n    p\n  })";
    assert_eq!(run(two, 0, &[(3, &[1], &[])]), [Err((PanicAt::Sample(0), 5))]);
    assert_eq!(run(two, 0, &[(3, &[0], &[])]), [Err((PanicAt::Sample(0), 2))]);
    // A part in a block of a constant value under a side of `sample`: it steps with the side (`trip` panics when its sum is 3) and keeps its state.
    let sided = "  if x > 0 {\n    let _ = trip~(x)\n    7\n  } else {\n    x\n  }";
    let ran = run(sided, 0, &[(0, &[1, 0, 1], &[]), (0, &[-5], &[]), (0, &[1], &[])]);
    assert_eq!(ran[..2], [ok(&[7, 0, 7]), ok(&[-5])]);
    assert_eq!(stage_of_panic(ran), PanicAt::Sample(0));
}

#[test]
fn the_calls_in_the_lets_of_a_block_of_a_slower_value_run_every_stage_of_theirs() {
    // The `param` stage of `div` runs at a call of no frame (`100 / c`), whatever the block's value is of.
    for (body, value) in [
        ("  {\n    let _ = div~(x, p)\n    p\n  }", 5),
        ("  ({\n    let _ = div~(x, p)\n    1\n  }) + 0", 1),
        ("  ({\n    let _ = div~(x, p)\n    k\n  })", 9),
        ("  let y = ({\n    let _ = div~(x, p)\n    k\n  })\n  y", 9),
    ] {
        assert_eq!(run(body, 9, &[(5, &[1, 2], &[])]), [ok(&[value, value])], "{body}");
        assert_eq!(stage_of_panic(run(body, 9, &[(0, &[], &[])])), PanicAt::Param, "{body}");
    }
    // Once in each frame.
    for body in ["  ({\n    let _ = trip~(x)\n    1\n  }) + 1", "  ({\n    let _ = trip~(x)\n    p\n  }) * 2"] {
        let ran = run(body, 0, &[(1, &[1, 1], &[]), (1, &[1], &[])]);
        assert_eq!(ran[0], ok(&[2, 2]), "{body}");
        assert_eq!(stage_of_panic(ran), PanicAt::Sample(0), "{body}");
    }
}

#[test]
fn lets_computed_at_the_events_are_held_for_the_samples() {
    let events: &[(usize, i32)] = &[(0, 5), (2, 7)];
    let chosen = "  if k > 0 {\n    let v = m * 2\n    let w = v + 1\n    x + w\n  } else {\n    x\n  }";
    assert_eq!(run(chosen, 1, &[(0, &[1, 2, 3, 4], events)]), [ok(&[12, 13, 18, 19])]);
    assert_eq!(run(chosen, 0, &[(0, &[1, 2, 3, 4], events)]), [ok(&[1, 2, 3, 4])]);
    // For each replica, and the value of the block of an operand.
    let replicas = "  ({\n    let ys = par i in 0 ..< 2 {\n      let v = m * (if i == 0 { 1 } else { 2 })\n      x + v\n    }\n    ys[0] * 1000 + ys[1]\n  })";
    assert_eq!(run(replicas, 0, &[(0, &[1, 2, 3, 4], events)]), [ok(&[6011, 7012, 10017, 11018])]);
    // The panic of a computation at an event is in the frame of the event.
    let divides = "  {\n    let v = 100 / (m - 7)\n    v + x\n  }";
    assert_eq!(run(divides, 0, &[(0, &[1, 2, 3], events)]), [Err((PanicAt::Sample(2), 2))]);
}

#[test]
fn a_let_of_a_part_that_gives_events_reads_its_last_one() {
    // `mk` gives 10 times the number of its steps where x > 0; two reads are one instance.
    let twice = "  {\n    let e = mk~(x)\n    let a = e + 0\n    a * 100 + (e at sample)\n  }";
    assert_eq!(run(twice, 0, &[(0, &[1, 0, 2], &[])]), [ok(&[1010, 1010, 3030])]);
    // §11.5: the maker of an arm steps with the arm and its value is kept.
    let arm = "  if x > 0 {\n    let e = mk~(x)\n    (e at sample) + x\n  } else {\n    x\n  }";
    assert_eq!(run(arm, 0, &[(0, &[1, 1, 0, 2], &[])]), [ok(&[11, 21, 0, 32])]);
    // The stage of an event of a maker in a replica goes through the lets of the replicas: the one being evaluated keeps its own.
    let replicas = "  let ys = par i in 0 ..< 2 {\n    let a = p * (if i == 0 { 1 } else { 2 })\n    let e = mk~(x)\n    (e at sample) + a\n  }\n  ys[0] + ys[1] * 1000";
    assert_eq!(run(replicas, 0, &[(100, &[1, 0, 2], &[])]), [ok(&[210110, 210110, 230130])]);
}

#[test]
fn a_receiver_in_a_nested_block_gets_each_event_once() {
    // `hist` reads the values of the events before: 0 after the first event (5) and 5000 after the second (46), so a delivery twice shows at the first.
    let events: &[(usize, i32)] = &[(0, 5), (2, 46)];
    let value = "  x + ({\n    let a = ({\n      let c = hist~(m)\n      c\n    })\n    a\n  })";
    assert_eq!(run(value, 0, &[(0, &[1, 0, 2, 3], events)]), [ok(&[1, 0, 5002, 5003])]);
    // In a block whose value is of `param`, and in one whose value is of the event.
    let param = "  let y = ({\n    let a = ({\n      let _ = 100 / (hist~(m) - 5000)\n      let c = hist~(m)\n      c\n    })\n    p\n  })\n  y + x";
    assert_eq!(run(param, 0, &[(1, &[1, 0, 2, 3], events)]), [Err((PanicAt::Sample(2), 3))]);
    let event = "  let z = ({\n    let _ = 100 / (hist~(m) - 5000)\n    m\n  })\n  x + z";
    assert_eq!(run(event, 0, &[(0, &[1, 0, 2, 3], events)]), [Err((PanicAt::Sample(2), 2))]);
}

#[test]
fn a_let_that_takes_a_name_apart_sees_the_events_while_its_side_is_not_taken() {
    fn tuple(v: i32) -> Value {
        Value::tuple(vec![int(0), Value::tuple(vec![int(v / 10), int(v % 10)])])
    }
    // The event at the frame 1 arrives while the side of `sample` is not taken.
    let chain = "  if x > 0 {\n    let a = m.1\n    let b = a\n    let c = b.0\n    let (_, d) = b\n    x * c + d\n  } else {\n    x\n  }";
    let given: &[(usize, i32)] = &[(0, 31), (1, 52), (3, 73)];
    assert_eq!(run_with("(I32, (I32, I32))", chain, 0, &[(0, &[1, -1, 3, 4], given)], tuple), [ok(&[4, -1, 17, 31])]);
    // The events of a call whose `param` does not take the arm are read by the next.
    let held = "  match p {\n    0 => {\n      let v = m.1.0\n      x * v\n    },\n    _ => x,\n  }";
    let calls: [Call; 2] = [(1, &[1, 2], &[(0, 50)]), (0, &[3, 4], &[])];
    assert_eq!(run_with("(I32, (I32, I32))", held, 0, &calls, tuple), [ok(&[1, 2]), ok(&[15, 20])]);
}

#[test]
fn lets_at_slower_ticks_are_made_there_and_held() {
    // A part at `sample / 2` reads the let of another: t = 1, 2, 3, 4 at the frames 0, 2, 4, 6, their sums 1, 3, 6, 10.
    let parts = "  x + ({\n    let t = ticks~().down~(2)\n    accu~(t).down~(2) at sample\n  })";
    assert_eq!(run(parts, 0, &[(0, &[0; 8], &[])]), [ok(&[1, 1, 3, 3, 6, 6, 10, 10])]);
    // A computed let at `sample / 4` under a side of `init`.
    let computed =
        "  let t = ticks~().down~(4)\n  if k > 0 {\n    let q = t * 2\n    (q at sample) + x\n  } else {\n    x\n  }";
    let xs = [10, 20, 30, 40, 50, 60];
    assert_eq!(run(computed, 1, &[(0, &xs, &[])]), [ok(&[12, 22, 32, 42, 54, 64])]);
    assert_eq!(run(computed, 0, &[(0, &xs, &[])]), [ok(&[10, 20, 30, 40, 50, 60])]);
    // §11.3: "その刻みの時間を保つ": the time of the tick of `sample / 4`, not of the frame that reads it.
    let time = "  {\n    let s = sample_tick() at (sample / 4)\n    let q = s * 3\n    if (q at sample) == 0 { x } else if (q at sample) == 12 { x + 12 } else { -x }\n  }";
    assert_eq!(run(time, 0, &[(0, &[1, 2, 3, 4, 5, 6], &[])]), [ok(&[1, 2, 3, 4, 17, 18])]);
}

#[test]
fn a_condition_of_a_modifier_that_is_a_let_is_read_at_its_tick() {
    // §11.10: a `reset_if~` of an event condition puts the part back at that event; the let `r` of `param` chooses too.
    let reset =
        "  {\n    let r = p > 0\n    let s = r && m > 0\n    accu~(x).reset_if~(s) + (if r { 100 } else { 0 })\n  }";
    let calls: [Call; 2] = [(3, &[1, 1, 1, 1], &[(2, 5)]), (0, &[1, 1], &[])];
    assert_eq!(run(reset, 0, &calls), [ok(&[101, 102, 101, 102]), ok(&[3, 4])]);
    let when = "  {\n    let r = p > 0\n    accu~(x).when~(r)\n  }";
    let calls: [Call; 3] = [(3, &[1, 2], &[]), (0, &[5], &[]), (1, &[1], &[])];
    assert_eq!(run(when, 0, &calls), [ok(&[1, 3]), ok(&[3]), ok(&[4])]);
}

#[test]
fn mem_on_a_let_of_a_block_moves_no_value() {
    let body = "  @mem(bulk) let z = {\n    @mem(bulk) let t = [p, p * 2]\n    t[0] + t[1]\n  }\n  x + z";
    assert_eq!(run(body, 0, &[(3, &[1, 2], &[]), (4, &[1], &[])]), [ok(&[10, 11]), ok(&[13])]);
}

#[test]
fn the_stage_of_a_panic_in_a_let_is_the_stage_of_the_let() {
    let body = "  (p + ({\n    let _ = 100 / x\n    2\n  })) * (100 / p)";
    let (src, _) = top("I32", body);
    with_checked(&src, false, |a| {
        let view = View::new(a);
        for (p, x, want) in [(1, 0, Stage::Sample), (0, 1, Stage::Param)] {
            let mut me = Instance::init(view, def_named(a, "top"), 8.0, &[("k", int(0))], None).expect("init");
            match me.process_outcome(&[("p", int(p))], &[("x", &[int(x)])], 1, None).expect("process") {
                Outcome::Panic { stop, .. } => assert_eq!(stage_at(view, stop.at, &[]), Some(want), "p = {p}"),
                other => panic!("p = {p}: {other:?}"),
            }
        }
    });
}
