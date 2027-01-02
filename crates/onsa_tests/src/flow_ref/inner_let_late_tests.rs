//! The lets of nested blocks that the late arguments of parts read, on the evaluator (M11-06 D, S-1513 the line L, S-1641, S-1644), by hand from §11.2, §11.3, §11.5 and §9.2. The values of the cases
//! `flow_inner_let_part_late.onsa` and `flow_inner_let_param_alias.onsa` are asserted by the runner of the cases; here the takings they do not have, the panics, the forms that stay `Unavailable`, and the host steps.

use super::expr_tests::{def_named, with_checked};
use super::flow::{Instance, PanicAt};
use super::inner_let_part_tests::{LATER, i32s, ints, line, run};
use super::scalar::Fault;
use super::sema_view::View;
use super::value::{IntKind, Value};

const FLOWS: &str = "const N: I32 = 3\nflow scaled(x: I32 at sample, c: I32 at param) -> I32 at sample {\n  let y: I32 = x * c + prev~(^y)\n  y\n}\nflow scaledu(x: U32 at sample, c: U32 at param) -> U32 at sample {\n  let y: U32 = x * c + prev~(^y)\n  y\n}\nflow ev(x: I32 at sample, v: I32 at event) -> I32 at sample {\n  x + (v at sample)\n}\n";

fn top(inputs: &str, body: &str) -> String {
    format!("{FLOWS}flow top({inputs}) -> I32 at sample {{\n{body}\n}}\n")
}

/// `before`, then a side of `sample` that has `lets` and gives `arg` to the `param` input of a part.
fn sided(before: &str, lets: &str, arg: &str) -> String {
    let body = format!("{before}  if x > 0 {{\n{lets}\n    scaled~(x, {arg})\n  }} else {{\n    x\n  }}");
    top("x: I32 at sample, p: I32 at param", &body)
}

fn u32s(v: &[u32]) -> Vec<Value> {
    v.iter().map(|x| Value::int(IntKind::U32, i128::from(*x))).collect()
}

#[test]
fn a_take_of_an_index_or_of_what_is_made_before_is_read_by_a_late_argument() {
    // §11.3: the reads of a name that a let only takes are the taking written there. The replica `i` of a `par` adds `x * i` on the samples its side takes: 0; 1, 3, 6; 2, 6, 12.
    for (above, lets) in [("", "      let v = i"), ("    let a = i\n", "      let v = a")] {
        let src = format!(
            "{FLOWS}flow top(x: U32 at sample) -> U32 at sample {{\n  let ys = par i in 0 ..< 3 {{\n{above}    if x > 0 {{\n{lets}\n      scaledu~(x, v)\n    }} else {{\n      x\n    }}\n  }}\n  ys[0] + ys[1] * 100 + ys[2] * 10000\n}}\n"
        );
        assert_eq!(run(&src, &[], vec![("x", u32s(&[1, 0, 2, 3]))]), Ok(vec![20100, 0, 60300, 120600]), "{src}");
    }
    // A computation of `param` above the side, and the binding of an arm chosen at `param` around it: c = 2 on the samples 0, 2, 3.
    let above = sided("  let q = (p + 1, p)\n", "    let v = q.0", "v");
    let arm = top(
        "x: I32 at sample, p: I32 at param",
        "  match p {\n    n => if x > 0 {\n      let v = n\n      scaled~(x, v)\n    } else {\n      x\n    },\n  }",
    );
    for (src, p) in [(above, 1), (arm, 2)] {
        assert_eq!(run(&src, &[("p", p)], vec![("x", i32s(&[1, -2, 3, 4]))]), Ok(vec![2, -2, 8, 16]), "{src}");
    }
}

#[test]
fn a_take_read_by_a_late_argument_panics_where_the_taking_written_there_does() {
    // §11.5: the `param` stage of a part and the argument it reads run whatever `x > 0` chooses, so `100 / v` panics at `param` as `100 / p` does.
    for src in [sided("", "    let v = p", "100 / v"), sided("", "", "100 / p")] {
        let at = 1 + src[..src.find("100 /").expect("the division")].matches('\n').count();
        let go = |p: i32, x: &[i32]| run(&src, &[("p", p)], vec![("x", i32s(x))]);
        assert_eq!(go(0, &[-1]), Err((PanicAt::Param, at)), "{src}");
        assert_eq!(go(0, &[]), Err((PanicAt::Param, at)), "{src}");
        assert_eq!(go(50, &[1, -1, 2]), Ok(vec![2, -1, 6]), "{src}");
    }
}

/// The fault of `init` and a `process` of one frame of `src`, with an event where `top` has an input of events.
fn fault_of(src: &str) -> Result<(), Fault> {
    let (text, events) = (src.to_string(), src.contains("m: I32 at event"));
    with_checked(src, false, move |a| {
        let made = Instance::init(View::new(a), def_named(a, "top"), 8.0, &[], None).and_then(|mut me| {
            let given = [(0, "m".to_string(), Value::int(IntKind::I32, 2))];
            let given = if events { &given[..] } else { &[] };
            let (x, p) = (i32s(&[1]), [("p", Value::int(IntKind::I32, 1))]);
            me.process_events(&p, &[("x", &x)], 1, given, None)
        });
        made.map(drop).map_err(|stop| {
            assert!(!matches!(stop.fault, Fault::Internal(_)), "{text}: {stop:?}");
            stop.fault
        })
    })
}

#[test]
fn a_take_of_a_computation_or_of_a_constant_of_the_side_is_of_a_later_unit() {
    // S-1513, the line L: a computation of the side and what takes from it; S-1644: a constant and what takes from it. `p at param` is no taking.
    for (before, lets) in [
        ("", "    let a = (p + 1, p)\n    let v = a.0"),
        ("", "    let a = (p + 1, p)\n    let (v, _) = a"),
        ("", "    let c = 3\n    let v = c"),
        ("", "    let v = N"),
        ("  let c = 3\n", "    let v = c"),
        ("", "    let v = p at param"),
    ] {
        let src = sided(before, lets, "v");
        assert_eq!(fault_of(&src), Err(LATER), "{src}");
    }
    // §11.5: a computation of an event under a side of `param`, which only the argument may make, is the same through a name that takes it.
    for lets in ["    let b = m + 1", "    let a = m + 1\n    let b = a"] {
        let body = format!("  if p > 0 {{\n{lets}\n    ev~(x, b)\n  }} else {{\n    x\n  }}");
        let src = top("x: I32 at sample, p: I32 at param, m: I32 at event", &body);
        assert_eq!(fault_of(&src), Err(LATER), "{src}");
    }
}

type Call<'a> = (&'a [(&'a str, Value)], &'a [Value], &'a [(usize, u32)]);

/// A `process` of the instance with the column `x` and the events of `m`: its outputs, or the line of its panic.
fn call(me: &mut Instance, src: &str, (params, x, events): Call) -> Result<Vec<i128>, usize> {
    let given: Vec<_> =
        events.iter().map(|(at, v)| (*at, "m".to_string(), Value::int(IntKind::U32, i128::from(*v)))).collect();
    match me.process_events(params, &[("x", x)], x.len(), &given, None) {
        Ok((out, _)) => Ok(ints(&out)),
        Err(stop) => {
            assert!(matches!(stop.fault, Fault::Panic(_)), "{stop:?}");
            Err(line(src, stop.at))
        }
    }
}

// The `[[test.host]]` steps of `flow_inner_let_part_late.onsa`, which the runner of the cases gives to C; the lines are its `panic_line`.
#[test]
fn the_host_steps_of_the_late_arguments_give_their_values_and_panics() {
    let path = crate::case::repo_root().join("tests/spec/flow/flow_inner_let_part_late.onsa");
    let src = std::fs::read_to_string(&path).expect("the case");
    let text = src.clone();
    with_checked(&src, false, move |a| {
        let init = |name: &str, k: Option<u32>| {
            let config: Vec<_> = k.map(|k| ("k", Value::int(IntKind::U32, i128::from(k)))).into_iter().collect();
            Instance::init(View::new(a), def_named(a, name), 8.0, &config, None)
        };
        let u = |n: &'static str, v: u32| (n, Value::int(IntKind::U32, i128::from(v)));
        let i = |n: &'static str, v: i32| (n, Value::int(IntKind::I32, i128::from(v)));
        let ones = u32s(&[1, 1]);

        let mut me = init("held_events", None).expect("init");
        let mut go = |x: &[u32], events: &[(usize, u32)]| call(&mut me, &text, (&[], &u32s(x), events));
        assert_eq!(go(&[1, 2, 3, 4], &[(1, 5), (3, 0)]), Ok(vec![1, 206, 506, 4]));
        assert_eq!(go(&[1, 1], &[]), Ok(vec![1, 1]));
        assert_eq!(go(&[1, 1], &[(1, 2)]), Ok(vec![1, 603]));
        me.reset();
        assert_eq!(call(&mut me, &text, (&[], &u32s(&[7, 8]), &[])), Ok(vec![7, 8]));
        assert_eq!(call(&mut me, &text, (&[], &ones, &[(0, 1)])), Ok(vec![102, 202]));

        let mut me = init("held_param", None).expect("init");
        for (reset, p, mode, x, out) in [
            (false, 2, 0, [1, 2], [3, 9]),
            (false, 2, 1, [100, 100], [100, 100]),
            (false, 0, 0, [3, 4], [9, 9]),
            (false, 1, 0, [5, 6], [19, 31]),
            (true, 2, 0, [1, 1], [3, 6]),
        ] {
            if reset {
                me.reset();
            }
            assert_eq!(call(&mut me, &text, (&[i("p", p), i("mode", mode)], &i32s(&x), &[])), Ok(out.to_vec()));
        }

        let mut me = init("panic_order", None).expect("init");
        assert_eq!(call(&mut me, &text, (&[], &ones, &[(0, 2)])), Ok(vec![100, 200]));
        for (m, at, at_event) in [(35, 649, 1), (5, 649, 0), (7, 650, 0)] {
            assert_eq!(call(&mut me, &text, (&[], &ones, &[(at_event, m)])), Err(at), "m = {m}");
            me.reset();
        }

        let mut me = init("panic_stages", None).expect("init");
        for (p, at) in [(1, 666), (0, 660)] {
            assert_eq!(call(&mut me, &text, (&[u("p", p)], &ones, &[(0, 5)])), Err(at), "p = {p}");
            me.reset();
        }
        assert!(call(&mut me, &text, (&[u("p", 1)], &[], &[])).is_err());

        let mut me = init("panic_arm", None).expect("init");
        let mut go =
            |p: u32, mode: u32, x: &[u32]| call(&mut me, &text, (&[u("p", p), u("mode", mode)], &u32s(x), &[]));
        assert_eq!(go(1, 1, &[3, 4]), Ok(vec![3, 4]));
        assert_eq!(go(2, 0, &[1, 1]), Ok(vec![100, 200]));
        assert!(go(1, 0, &[]).is_err());
        me.reset();
        assert_eq!(call(&mut me, &text, (&[u("p", 1), u("mode", 0)], &ones, &[])), Err(685));

        let mut me = init("panic_under_init", Some(0)).expect("init");
        assert_eq!(call(&mut me, &text, (&[], &u32s(&[3, 4]), &[(0, 4)])), Ok(vec![3, 4]));
        let mut me = init("panic_under_init", Some(1)).expect("init");
        assert_eq!(call(&mut me, &text, (&[], &u32s(&[3, 4]), &[(1, 4)])), Err(699));

        assert!(matches!(init("panic_at_init", Some(1)), Err(stop) if matches!(stop.fault, Fault::Panic(_))));
        for (k, out) in [(2, [100, 200]), (0, [0, 0])] {
            let mut me = init("panic_at_init", Some(k)).expect("init");
            assert_eq!(call(&mut me, &text, (&[], &ones, &[])), Ok(out.to_vec()), "k = {k}");
        }
    });
}
