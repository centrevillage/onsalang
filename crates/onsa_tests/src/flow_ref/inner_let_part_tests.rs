//! The parts and delays in the lets of nested blocks on the evaluator (M11-06 Ba, S-1513), by hand from §11.2, §11.3, §11.5, §9.2 and §3.5 of the approved text; the checker still stops such a flow at the E0200 of the feature. The values
//! and states of the cases `flow_inner_let_part_*.onsa` are asserted by `inner_let_tests`; here the panics of their host steps, the sides of a choice that a let makes, and the forms of later units (K2, D), which are `Unavailable`.

use onsa_diag::Span;

use super::expr_tests::{def_named, with_checked};
use super::flow::{Instance, Outcome, PanicAt};
use super::scalar::Fault;
use super::sema_view::View;
use super::value::{IntKind, Value};

pub(super) const LATER: Fault = Fault::Unavailable("a let of a block of a later unit");

pub(super) fn line(src: &str, at: Span) -> usize {
    1 + src[..at.start as usize].matches('\n').count()
}

pub(super) fn ints(v: &[Value]) -> Vec<i128> {
    v.iter()
        .map(|x| match x {
            Value::Int(_, n, _) => *n,
            other => panic!("not an integer: {other:?}"),
        })
        .collect()
}

pub(super) fn i32s(v: &[i32]) -> Vec<Value> {
    v.iter().map(|x| Value::int(IntKind::I32, i128::from(*x))).collect()
}

fn bools(v: &[u8]) -> Vec<Value> {
    v.iter().map(|x| Value::Bool(*x != 0)).collect()
}

pub(super) type Ran = Result<Vec<i128>, (PanicAt, usize)>;

/// `top`, one `process` of all the frames after `init`, with the columns `cols` and the `param`s `params`.
pub(super) fn run(src: &str, params: &[(&'static str, i32)], cols: Vec<(&'static str, Vec<Value>)>) -> Ran {
    let (text, params) = (src.to_string(), params.to_vec());
    with_checked(src, false, move |a| {
        let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).expect("init");
        let params: Vec<(&str, Value)> =
            params.iter().map(|(n, v)| (*n, Value::int(IntKind::I32, i128::from(*v)))).collect();
        let columns: Vec<(&str, &[Value])> = cols.iter().map(|(n, c)| (*n, c.as_slice())).collect();
        let frames = cols[0].1.len();
        match me.process_outcome(&params, &columns, frames, None).expect("process") {
            Outcome::Ok(out) => Ok(ints(&out)),
            Outcome::Panic { at, stop } => Err((at, line(&text, stop.at))),
        }
    })
}

const ACCU: &str = "flow ticks() -> I32 at sample {\n  let n: I32 = prev~(^n) + 1\n  n\n}\nflow accu(x: I32 at sample) -> I32 at sample {\n  let y: I32 = x + prev~(^y)\n  y\n}\nflow scaled(x: I32 at sample, c: I32 at param) -> I32 at sample {\n  let y: I32 = x * c + prev~(^y)\n  y\n}\n";

fn top(inputs: &str, body: &str) -> String {
    format!("{ACCU}flow top({inputs}) -> I32 at sample {{\n{body}\n}}\n")
}

// The `[[test.host]]` steps of `flow_inner_let_part_run.onsa`, which the runner of the cases gives to C: the calls go on in one instance with `reset` after a panic.
#[test]
fn the_order_of_the_parts_and_lets_of_a_block_is_seen_in_the_first_panic() {
    let path = crate::case::repo_root().join("tests/spec/flow/flow_inner_let_part_run.onsa");
    let src = std::fs::read_to_string(&path).expect("the case");
    let u32s = |v: &[u32]| v.iter().map(|x| Value::int(IntKind::U32, i128::from(*x))).collect::<Vec<_>>();
    // The flow, the outputs of the frames [1, 1] after `init`, and the panics of [1, x] (frame 1) with `panic_line` of the header.
    for (name, first, panics) in [
        ("part_above", [200, 300], &[(35, 73), (5, 74), (7, 73)][..]),
        ("argument_then_condition", [100, 200], &[(35, 84), (5, 87)]),
        ("replicas_in_order", [300, 450], &[(15, 96), (3, 95)]),
    ] {
        let text = src.clone();
        let ok = u32s(&[1, 1]);
        let bad: Vec<(Vec<Value>, usize)> = panics.iter().map(|(x, at)| (u32s(&[1, *x]), *at)).collect();
        with_checked(&src, false, move |a| {
            let mut me = Instance::init(View::new(a), def_named(a, name), 8.0, &[], None).expect(name);
            let out = me.process(&[], &[("x", &ok)], 2, None).expect(name);
            assert_eq!(ints(&out), first, "{name}");
            for (column, at) in bad {
                match me.process_outcome(&[], &[("x", &column)], 2, None).expect(name) {
                    Outcome::Panic { at: PanicAt::Sample(1), stop } => assert_eq!(line(&text, stop.at), at, "{name}"),
                    other => panic!("{name}: {other:?}"),
                }
                me.reset();
            }
        });
    }
}

#[test]
fn a_let_of_the_block_chooses_the_branch_of_a_part_and_its_state_goes_on() {
    let xs = [1, -2, 3, -4, 5];
    // §11.5: the part runs while the side points at the branch, and keeps its state. s = x > 0: the sums of 1, 3, 5.
    let bare = top("x: I32 at sample", "  let s = x > 0\n  if s { accu~(x) } else { 0 }");
    let body = "  {\n    let s = x > 0\n    if s {\n      let t = accu~(x)\n      t\n    } else {\n      0\n    }\n  }";
    for src in [bare, top("x: I32 at sample", body)] {
        assert_eq!(run(&src, &[], vec![("x", i32s(&xs))]), Ok(vec![1, 0, 4, 0, 9]), "{src}");
    }
    // A guard that reads a let of the block, and a condition that is `&&` of lets of the block.
    let guard = top(
        "x: I32 at sample",
        "  {\n    let lim = x - 1\n    match x {\n      v if v > lim && v > 0 => {\n        let t = accu~(v)\n        t\n      },\n      _ => 0,\n    }\n  }",
    );
    assert_eq!(run(&guard, &[], vec![("x", i32s(&xs))]), Ok(vec![1, 0, 4, 0, 9]));
    let right = top(
        "x: I32 at sample",
        "  {\n    let s = x > 0\n    let b = s && ({\n      let lim = 2\n      x > lim\n    })\n    if b {\n      let t = accu~(x)\n      t\n    } else {\n      0\n    }\n  }",
    );
    assert_eq!(run(&right, &[], vec![("x", i32s(&xs))]), Ok(vec![0, 0, 3, 0, 8]));
}

#[test]
fn the_param_stage_of_a_part_under_a_let_of_the_block_runs_whatever_it_chooses() {
    // §11.5: "部品の `init`・`param` の段と、その段で読む引数は、…選びによらず動く": a side of `sample` does not guard the `100 / d` of `param`, a side of `param` does.
    let sample = top(
        "x: I32 at sample, d: I32 at param",
        "  {\n    let s = x > 0\n    if s {\n      let t = scaled~(x, 100 / d)\n      t\n    } else {\n      x\n    }\n  }",
    );
    assert_eq!(run(&sample, &[("d", 0)], vec![("x", i32s(&[-1]))]), Err((PanicAt::Param, 17)));
    assert_eq!(run(&sample, &[("d", 50)], vec![("x", i32s(&[1, -1, 2]))]), Ok(vec![2, -1, 6]));
    // A constant let of a block folds the side: the argument of a part that no run takes is not evaluated (§11.5, "`let` の名前は値の式を…引き継ぐ").
    let never = top(
        "x: I32 at sample, d: I32 at param",
        "  {\n    let off = x > 0 && false\n    let c = off\n    if c {\n      let t = scaled~(x, 100 / d)\n      t\n    } else {\n      x\n    }\n  }",
    );
    assert_eq!(run(&never, &[("d", 0)], vec![("x", i32s(&[3, -1]))]), Ok(vec![3, -1]));
}

#[test]
fn a_part_of_a_discarded_let_runs_where_its_block_is_evaluated() {
    // §11.3: "中のブロックの `let` の値は、その `let` を書いた位置の式として、読まれるか、どこで読まれるかによらず評価する": the block of a constant value under a side of `sample` is evaluated at `sample`.
    let src = top(
        "x: I32 at sample, g: Bool at sample",
        "  if g {\n    let _ = accu~(100 / x)\n    7\n  } else {\n    0\n  }",
    );
    let cols = |x: &[i32], g: &[u8]| vec![("x", i32s(x)), ("g", bools(g))];
    assert_eq!(run(&src, &[], cols(&[0, 1], &[0, 1])), Ok(vec![0, 7]));
    assert_eq!(run(&src, &[], cols(&[1, 0], &[1, 1])), Err((PanicAt::Sample(1), 15)));
}

#[test]
fn a_binding_that_a_part_reads_through_a_let_has_the_clock_of_what_chooses_it() {
    // §11.5: "腕の中の、状態を持つものが読む（中の `let` を通して読むものを含む）腕の束縛のクロックは、その束縛の腕の選ぶ側のクロックのうち最も速いもの": `100 / v` is made at `sample`, where the arm under `g` is taken, and not at `param`.
    let direct = top(
        "x: I32 at sample, g: Bool at sample, p: I32 at param",
        "  if g {\n    match p { v => accu~(100 / v) + x }\n  } else {\n    x\n  }",
    );
    let split = top(
        "x: I32 at sample, g: Bool at sample, p: I32 at param",
        "  if g {\n    match p {\n      v => {\n        let w = 100 / v\n        accu~(w) + x\n      },\n    }\n  } else {\n    x\n  }",
    );
    for src in [direct, split] {
        let cols = |g: &[u8]| vec![("x", i32s(&[1, 2, 3])), ("g", bools(g))];
        assert_eq!(run(&src, &[("p", 0)], cols(&[0, 0, 0])), Ok(vec![1, 2, 3]), "{src}");
        assert_eq!(run(&src, &[("p", 10)], cols(&[1, 0, 1])), Ok(vec![11, 2, 23]), "{src}");
        match run(&src, &[("p", 0)], cols(&[0, 1, 1])) {
            Err((PanicAt::Sample(1), _)) => {}
            other => panic!("{src}: {other:?}"),
        }
    }
}

#[test]
fn a_let_of_param_in_a_block_with_a_part_is_made_where_its_position_is_decided() {
    // §11.3: a let of a nested block is an expression of its position: outside a condition `100 / d` of `param` is made at `param`, under a side of `sample` where the side is taken.
    let open =
        top("x: I32 at sample, d: I32 at param", "  {\n    let q = 100 / d\n    let t = accu~(x)\n    t + q\n  }");
    assert_eq!(run(&open, &[("d", 0)], vec![("x", i32s(&[1]))]), Err((PanicAt::Param, 15)));
    assert_eq!(run(&open, &[("d", 50)], vec![("x", i32s(&[1, 2]))]), Ok(vec![3, 5]));
    let sided = top(
        "x: I32 at sample, d: I32 at param",
        "  if x > 0 {\n    let q = 100 / d\n    let t = accu~(x)\n    t + q\n  } else {\n    0\n  }",
    );
    assert_eq!(run(&sided, &[("d", 0)], vec![("x", i32s(&[-1, -2]))]), Ok(vec![0, 0]));
    assert_eq!(run(&sided, &[("d", 0)], vec![("x", i32s(&[-1, 2]))]), Err((PanicAt::Sample(1), 15)));
}

#[test]
fn reset_and_the_next_call_start_the_parts_of_the_lets_of_a_side_of_param() {
    // The part of an arm of `param` keeps its state while another arm is chosen at a call (§11.5), the delay of a let of a replica too; `reset` puts both back (§11.6).
    let src = top(
        "x: I32 at sample, p: I32 at param",
        "  let y = match p {\n    0 => {\n      let t = accu~(x)\n      t\n    },\n    _ => x,\n  }\n  let ds = par i in 0 ..< 2 {\n    let d = prev~(if i == 0 { x } else { x * 2 })\n    d\n  }\n  y * 100 + ds[1]",
    );
    with_checked(&src, false, |a| {
        let mut me = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).expect("init");
        let mut call = |p: i32, x: &[i32], reset: bool| {
            if reset {
                me.reset();
            }
            let (x, p) = (i32s(x), [("p", Value::int(IntKind::I32, i128::from(p)))]);
            ints(&me.process(&p, &[("x", &x)], x.len(), None).expect("process"))
        };
        assert_eq!(call(0, &[1, 2], false), [100, 302]);
        assert_eq!(call(1, &[3], false), [304]);
        assert_eq!(call(0, &[4], false), [706]);
        assert_eq!(call(0, &[5, 6], true), [500, 1110]);
    });
}

#[test]
fn a_part_with_a_slow_tick_in_a_let_of_a_block_gives_its_output_to_the_block() {
    // §11.9: the part runs at `sample / 2`, its output is held between its ticks; the let only names it.
    let src = top("x: I32 at sample", "  {\n    let t = ticks~().down~(2)\n    (t at sample) * 10 + x\n  }");
    assert_eq!(run(&src, &[], vec![("x", i32s(&[1, 2, 3, 4]))]), Ok(vec![11, 12, 23, 24]));
}

/// `init` and a `process` of one frame of `top` with an event at it: its fault, if it stops.
fn ran(body: &str) -> Result<(), Fault> {
    let src = format!(
        "{ACCU}flow pairs(x: I32 at (sample * 2)) -> I32 at sample {{\n  x[0] + x[1]\n}}\nflow mk(x: I32 at sample) -> I32 at event {{\n  Some(x)\n}}\nflow ev(x: I32 at sample, v: I32 at event) -> I32 at sample {{\n  let y: I32 = x + prev~(^y)\n  y + (v at sample)\n}}\nflow top(x: I32 at sample, p: I32 at param, m: I32 at event, g: Bool at sample) -> I32 at sample {{\n{body}\n}}\n"
    );
    with_checked(&src, false, move |a| {
        let made = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).and_then(|mut me| {
            let (x, g) = (i32s(&[1]), bools(&[1]));
            let given = [(0, "m".to_string(), Value::int(IntKind::I32, 2))];
            me.process_events(&[("p", Value::int(IntKind::I32, 1))], &[("x", &x), ("g", &g)], 1, &given, None)
        });
        made.map(drop).map_err(|stop| stop.fault)
    })
}

#[test]
fn a_part_that_reads_a_computed_let_of_the_first_argument_of_a_delay_is_of_a_later_unit() {
    let body = "  prev~({\n    let t = x * x\n    accu~(t)\n  })";
    assert_eq!(ran(body), Err(LATER), "{body}");
    // A delay that saves a let of a block around it or the input, a `^name` of a later let, or a block of the first argument itself that no part reads, is made.
    for body in [
        "  prev~({\n    let t = prev~(x)\n    t\n  })",
        "  {\n    let t = x * x\n    prev~(t)\n  }",
        "  {\n    let t = x * x\n    delay~(t + 1, 2)\n  }",
        "  {\n    let t = x\n    let ys = par i in 0 ..< 2 { prev~(t) }\n    ys[0]\n  }",
        "  let ys = par i in 0 ..< 2 {\n    let t = x + x\n    prev~(t)\n  }\n  ys[0]",
        "  let r = {\n    let a = x\n    prev~(^y) + a\n  }\n  let y = x\n  r + y",
        "  {\n    let t = x * x\n    t + prev~(x)\n  }",
        "  prev~({\n    let t = x * x\n    t\n  })",
        "  prev~(accu~(x) + ({\n    let t = x * x\n    t\n  }))",
    ] {
        assert_eq!(ran(body), Ok(()), "{body}");
    }
}

#[test]
fn a_part_that_reads_a_let_of_a_side_chosen_after_its_argument_is_of_a_later_unit() {
    // §11.5: the arguments of a part that its `init`, `param` or event stage reads, and a let of a side of the block that those stages have not decided (C1, and the lets that the arguments alone read).
    for body in [
        "  if g {\n    let c = p * 2\n    scaled~(x, c)\n  } else {\n    x\n  }",
        "  if g {\n    let c = p * 2\n    let d = c + 1\n    scaled~(x, d)\n  } else {\n    x\n  }",
        "  if g {\n    let c = 3\n    scaled~(x, {\n      c\n    })\n  } else {\n    x\n  }",
        // A computation of an event under a side of `param`, which only the argument may make.
        "  if p > 0 {\n    let n = m + 1\n    ev~(x, n)\n  } else {\n    x\n  }",
        // What a boundary gathers is stored at the end of the stage.
        "  {\n    let a = x * 2\n    pairs~(a).down~(2) at sample\n  }",
    ] {
        assert_eq!(ran(body), Err(LATER), "{body}");
    }
    // The same parts where what they read is decided by their stage.
    for body in [
        "  {\n    let c = p * 2\n    scaled~(x, c)\n  }",
        "  match p {\n    0 => {\n      let c = p * 2\n      scaled~(x, c)\n    },\n    _ => x,\n  }",
        "  if p > 0 {\n    let v = m\n    ev~(x, v)\n  } else {\n    x\n  }",
        "  scaled~(x, {\n    let c = p * 2\n    c\n  })",
        "  {\n    let v = m + 1\n    ev~(x, v)\n  }",
        "  {\n    let k = 3\n    prev~(x, k)\n  }",
        "  {\n    let t = x * x\n    accu~(t)\n  }",
    ] {
        assert_eq!(ran(body), Ok(()), "{body}");
    }
}

#[test]
fn a_let_of_an_argument_that_its_value_does_not_read_is_made_only_where_it_is_written() {
    // §11.5: "引数と条件の値が読まない `let` は、引数の一部に数えない": `100 / p` of such a let is made under `x > 0` at `sample` (§11.3), not in the `param` stage of the part with the rest of the argument.
    let dv = |inputs: &str, body: &str| format!("fn dv(n: I32) -> I32 {{ 100 / n }}\n{}", top(inputs, body));
    let sided = |arg: &str| {
        dv(
            "x: I32 at sample, p: I32 at param",
            &format!("  if x > 0 {{\n    scaled~(x, {arg})\n  }} else {{\n    x\n  }}"),
        )
    };
    let go = |src: &str, p: i32, x: &[i32]| run(src, &[("p", p)], vec![("x", i32s(x))]);
    let stops = Err((PanicAt::Sample(0), 1));
    // A constant value, a value of `param`, and one let that the value reads beside one that it does not.
    for (arg, p, out) in [
        ("{\n      let _ = dv(p)\n      3\n    }", 5, [3, 9]),
        ("{\n      let _ = dv(p)\n      p\n    }", 5, [5, 15]),
        ("{\n      let a = dv(p + 1)\n      let _ = dv(p)\n      a\n    }", 4, [20, 60]),
    ] {
        let src = sided(arg);
        assert_eq!(go(&src, 0, &[]), Ok(vec![]), "{arg}");
        assert_eq!(go(&src, 0, &[-1]), Ok(vec![-1]), "{arg}");
        assert_eq!(go(&src, 0, &[1]), stops, "{arg}");
        assert_eq!(go(&src, p, &[1, 2]), Ok(out.to_vec()), "{arg}");
    }
    // The let that the value reads is a part of the argument too: made in the `param` stage whatever is chosen.
    let mix = sided("{\n      let a = dv(p + 1)\n      let _ = dv(p)\n      a\n    }");
    assert_eq!(go(&mix, -1, &[-1]), Err((PanicAt::Param, 1)));
    // The argument of a part inside such a let reads the let above it, which is then a part of that argument.
    let inner = sided("{\n      let c = p + 1\n      let _ = accu~(c)\n      3\n    }");
    assert_eq!(go(&inner, 0, &[-1]), Ok(vec![-1]));
    assert_eq!(go(&inner, 0, &[1, 1]), Ok(vec![3, 6]));
    // The same for an argument read at `init` or at an event, and for the condition of a modifier read at an event.
    let head = "flow held(x: I32 at sample, c: I32 at init) -> I32 at sample { x + c }\nflow ev(x: I32 at sample, v: I32 at event) -> I32 at sample { x + (v at sample) }\n";
    for call in [
        "held~(x, {\n      let _ = dv(k)\n      k\n    })",
        "ev~(x, {\n      let _ = dv(k)\n      m\n    })",
        "scaled~(x, 3).reset_if~({\n      let _ = dv(k)\n      m > 5\n    })",
    ] {
        let body = format!("  if x > 0 {{\n    {call}\n  }} else {{\n    x\n  }}");
        let src = format!("{head}{}", dv("x: I32 at sample, k: I32 at init, m: I32 at event", &body));
        with_checked(&src, false, move |a| {
            let mut me =
                Instance::init(View::new(a), def_named(a, "top"), 8.0, &[("k", Value::int(IntKind::I32, 0))], None)
                    .expect("init");
            let x = i32s(&[-1]);
            let out = me.process(&[], &[("x", &x)], 1, None).expect("x <= 0");
            assert_eq!(ints(&out), [-1], "{call}");
            let x = i32s(&[1]);
            match me.process_outcome(&[], &[("x", &x)], 1, None).expect("x > 0") {
                Outcome::Panic { at: PanicAt::Sample(0), .. } => {}
                other => panic!("{call}: {other:?}"),
            }
        });
    }
}
