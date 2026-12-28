//! The tests of replicas and choices (§11.5). Each replica of a `par` has its own state.

use super::expr::Stop;
use super::expr_tests::{i32v, with_checked};
use super::flow::{Instance, Outcome};
use super::flow_tests::with_flow;
use super::scalar::Fault;
use super::state_tests::run_with;
use super::value::{IntKind, Value};

fn doubles(xs: &[f64]) -> Vec<Value> {
    xs.iter().map(|x| Value::F64(*x)).collect()
}

fn f64s(vs: &[Value]) -> Vec<f64> {
    vs.iter().map(|v| if let Value::F64(x) = v { *x } else { panic!("not an F64: {v:?}") }).collect()
}

fn same64(got: &[f64], want: &[f64]) {
    assert!(
        got.len() == want.len() && got.iter().zip(want).all(|(a, b)| a.to_bits() == b.to_bits()),
        "got {got:?}, want {want:?}"
    );
}

/// The `F64`s of an array value.
fn row(v: &Value) -> Vec<f64> {
    let Value::Array(vs) = v else { panic!("not an array: {v:?}") };
    f64s(vs)
}

/// The arrays a flow gives for the column `x` (`F64`) of `n` frames, in one call.
fn rows(clean: bool, src: &str, name: &'static str, x: &[f64]) -> Vec<Vec<f64>> {
    let outs = run_with(clean, src, name, vec![], vec![], vec![("x", doubles(x))], vec![x.len()]);
    outs.iter().map(row).collect()
}

/// `acc~(x)` is the sum of the inputs so far (§11.4: `prev~` is the value of the last tick).
const ACC: &str = "flow acc(x: F64 at sample) -> F64 at sample {
  let s = x + prev~(^s)
  s
}
";

#[test]
fn a_par_makes_an_array_of_the_values_of_its_body_for_each_index() {
    // §11.5: `par i in a ..< b { e }` is `e` for i = a, a + 1, .., b - 1, as an array of `b - a`. `i` is a `U32`.
    // `x * ((i) as F64)` for x = 2.0 and 0.5 over i = 0 ..< 4 is [0, 2, 4, 6] and [0, 0.5, 1, 1.5]; the range
    // 3 ..< 6 is [3, 4, 5] (the index starts at `a`), and a range of one is an array of one.
    let src = "flow ramp(x: F64 at sample) -> [F64; 4] at sample { par i in 0 ..< 4 { x * ((i) as F64) } }
flow from3(x: F64 at sample) -> [F64; 3] at sample { par i in 3 ..< 6 { ((i) as F64) + x } }
flow one(x: F64 at sample) -> [F64; 1] at sample { par i in 7 ..< 8 { ((i) as F64) * x } }";
    assert_eq!(rows(true, src, "ramp", &[2.0, 0.5]), [vec![0.0, 2.0, 4.0, 6.0], vec![0.0, 0.5, 1.0, 1.5]]);
    assert_eq!(rows(true, src, "from3", &[0.0, 10.0]), [vec![3.0, 4.0, 5.0], vec![13.0, 14.0, 15.0]]);
    assert_eq!(rows(true, src, "one", &[1.0]), [vec![7.0]]);
}

#[test]
fn each_replica_of_a_par_has_a_state_of_its_own() {
    // §11.5: "a call in `e` is an instance for each replica". The replica k of `acc~(x * (k + 1))` is the running sum of
    // (k + 1) * x: x = 1, 1, 1 give [1, 2, 3], [2, 4, 6], [3, 6, 9]; one state for the three would give other sums.
    // The delays are the same: `prev~(x + i)` for x = 1, 10 is [0, 0, 0] (the default) and then [1, 2, 3] (the x + i of the
    // tick before: 1 + 0, 1 + 1, 1 + 2), and `delay~(x + i, 2)` for x = 1, 2, 3 is [0, 0, 0], [0, 0, 0], [1, 2, 3].
    let src = format!(
        "{ACC}flow sums(x: F64 at sample) -> [F64; 3] at sample {{ par i in 0 ..< 3 {{ acc~(x * ((i + 1) as F64)) }} }}
flow lag(x: F64 at sample) -> [F64; 3] at sample {{ par i in 0 ..< 3 {{ prev~(x + ((i) as F64)) }} }}
flow two(x: F64 at sample) -> [F64; 3] at sample {{ par i in 0 ..< 3 {{ delay~(x + ((i) as F64), 2) }} }}"
    );
    let ones = [1.0; 3];
    assert_eq!(rows(true, &src, "sums", &ones), [vec![1.0, 2.0, 3.0], vec![2.0, 4.0, 6.0], vec![3.0, 6.0, 9.0]]);
    assert_eq!(rows(true, &src, "lag", &[1.0, 10.0]), [vec![0.0; 3], vec![1.0, 2.0, 3.0]]);
    assert_eq!(rows(true, &src, "two", &ones), [vec![0.0; 3], vec![0.0; 3], vec![1.0, 2.0, 3.0]]);
}

#[test]
fn what_a_delay_saves_in_a_replica_is_read_under_the_index_of_that_replica() {
    // §11.4, §11.5: a delay stores what its argument is for the tick, in the second phase; in a `par` that is the value
    // under the index of its own replica (here `i + 1`, which is 1, 2, 3), not the last replica's. `prev~(x * (i + 1))` for
    // x = 1, 10 is [0, 0, 0] then [1, 2, 3]; with an instance in the argument, `prev~(acc~(x * (i + 1)))` for x = 1, 1, 1 is
    // [0, 0, 0], [1, 2, 3], [2, 4, 6]: the replica of the instance in the second phase is the replica of the delay.
    let src = format!(
        "{ACC}flow d(x: F64 at sample) -> [F64; 3] at sample {{ par i in 0 ..< 3 {{ prev~(x * ((i + 1) as F64)) }} }}
flow e(x: F64 at sample) -> [F64; 3] at sample {{ par i in 0 ..< 3 {{ prev~(acc~(x * ((i + 1) as F64))) }} }}"
    );
    assert_eq!(rows(true, &src, "d", &[1.0, 10.0]), [vec![0.0; 3], vec![1.0, 2.0, 3.0]]);
    assert_eq!(rows(true, &src, "e", &[1.0; 3]), [vec![0.0; 3], vec![1.0, 2.0, 3.0], vec![2.0, 4.0, 6.0]]);
}

#[test]
fn the_index_of_a_par_is_read_by_the_init_of_a_delay_and_by_the_inputs_of_an_instance_of_each_clock() {
    // §11.5: `i` is a value of the clock `init`: the `init` of a delay, an input of an instance at `init` and one at `param`
    // read it. `prev~(x, ((i) as F64))` for x = 5, 6 is [0, 1, 2] (the `init` of each replica) then [5, 5, 5]. `st`
    // has p[0] = start (`init`) and p[n + 1] = x[n]: `st~(((i) as F64), x)` gives the same. `gain~(x, ((i) as F64))`
    // is x * g with g = i at `param` (read by the `param` stage of each instance, with the index of its replica): x = 2.0
    // and 3.0 over three replicas is [0, 2, 4], [0, 3, 6].
    let src = "flow init_of(x: F64 at sample) -> [F64; 3] at sample { par i in 0 ..< 3 { prev~(x, ((i) as F64)) } }
flow st(start: F64 at init, x: F64 at sample) -> F64 at sample { prev~(x, start) }
flow starts(x: F64 at sample) -> [F64; 3] at sample { par i in 0 ..< 3 { st~(((i) as F64), x) } }
flow gain(x: F64 at sample, g: F64 at param) -> F64 at sample { x * g }
flow gains(x: F64 at sample) -> [F64; 3] at sample { par i in 0 ..< 3 { gain~(x, ((i) as F64)) } }";
    assert_eq!(rows(true, src, "init_of", &[5.0, 6.0]), [vec![0.0, 1.0, 2.0], vec![5.0; 3]]);
    assert_eq!(rows(true, src, "starts", &[5.0, 6.0]), [vec![0.0, 1.0, 2.0], vec![5.0; 3]]);
    assert_eq!(rows(true, src, "gains", &[2.0, 3.0]), [vec![0.0, 2.0, 4.0], vec![0.0, 3.0, 6.0]]);
}

#[test]
fn a_par_inside_a_par_has_the_state_of_each_pair_of_indexes() {
    // §11.5: replicas inside replicas: the replica (i, j) of `acc~(x * (3 i + j + 1))` is the running sum of that weight: the
    // weights are [[1, 2, 3], [4, 5, 6]]. For x = 1, 1: after one frame the sums are the weights, after two they are twice.
    // The output reads three of them, `g[0][1] + 10 g[1][0] + 100 g[1][2]` = 2 + 40 + 600 = 642, then 1284 (a swap of the
    // indexes, or a state shared by the replicas of an index, would read other numbers).
    let src = format!(
        "{ACC}flow nest(x: F64 at sample) -> F64 at sample {{
  let g = par i in 0 ..< 2 {{ par j in 0 ..< 3 {{ acc~(x * ((i * 3 + j + 1) as F64)) }} }}
  g[0][1] + 10.0 * g[1][0] + 100.0 * g[1][2]
}}"
    );
    same64(
        &f64s(&run_with(true, &src, "nest", vec![], vec![], vec![("x", doubles(&[1.0, 1.0]))], vec![2])),
        &[642.0, 1284.0],
    );
}

#[test]
fn reset_puts_the_state_of_every_replica_back_and_the_calls_in_a_call_of_each_replica_run_again() {
    // §11.6: `reset` sets every delay of every replica to its `init`. Over x = 1, 1 the replicas of `acc~` are [1, 2, 3] and
    // [2, 4, 6] as above; after `reset` the same two frames give them again, and a call split in two (1 frame and 1) does too.
    let src = format!(
        "{ACC}flow sums(x: F64 at sample) -> [F64; 3] at sample {{ par i in 0 ..< 3 {{ acc~(x * ((i + 1) as F64)) }} }}"
    );
    let got = with_flow(&src, "sums", |view, def| {
        let mut me = Instance::init(view, def, 48000.0, &[], None).expect("init");
        let one = doubles(&[1.0]);
        let mut all = Vec::new();
        for step in 0..5 {
            if step == 2 {
                me.reset();
            }
            all.extend(me.process(&[], &[("x", &one[..])], 1, None).expect("process").iter().map(row));
        }
        all
    });
    // Frames 0, 1 (the sums), `reset`, frames 2, 3 (the sums again) and 4 (the second frame of the second run).
    let (a, b) = (vec![1.0, 2.0, 3.0], vec![2.0, 4.0, 6.0]);
    assert_eq!(got, [a.clone(), b.clone(), a, b.clone(), vec![3.0, 6.0, 9.0]]);
}

#[test]
fn a_par_of_a_constant_clock_is_made_at_init_and_one_of_more_replicas_than_the_evaluator_holds_stops() {
    // §11.5, §11.3: `w` has no input in it, so it is made once (a value of `init`): [0, 0.25, 0.5, 0.75], and `w[2] * x` is
    // x / 2. A `par` of 2 000 000 replicas is more than the evaluator holds (`Limits::most`, 2^20): `Unavailable`, whatever
    // the body, before it makes one.
    let src = "flow table(x: F64 at sample) -> F64 at sample {
  let w = par i in 0 ..< 4 { ((i) as F64) * 0.25 }
  w[2] * x
}
flow wide(x: F64 at sample) -> F64 at sample {
  let w = par i in 0 ..< 2000000 { x }
  w[0]
}";
    same64(
        &f64s(&run_with(true, src, "table", vec![], vec![], vec![("x", doubles(&[2.0, 4.0]))], vec![2])),
        &[1.0, 2.0],
    );
    // `wide` has no state in its `par` (it makes no node at `init`) and reads `x`, so it stops in the first frame.
    let r = with_flow(src, "wide", |view, def| {
        let mut me = Instance::init(view, def, 48000.0, &[], None).expect("init");
        me.process(&[], &[("x", &doubles(&[1.0])[..])], 1, None)
    });
    assert!(matches!(r, Err(Stop { fault: Fault::Unavailable(_), .. })), "{r:?}");
}

#[test]
fn a_closed_range_has_one_replica_more_and_ends_at_b() {
    // §11.5: `par i in a ..= b { e }` is `b - a + 1` replicas, the last with i = b: `0 ..= 2` is [0, 1, 2] and `5 ..= 5` one.
    let src = "flow closed(x: F64 at sample) -> [F64; 3] at sample { par i in 0 ..= 2 { ((i) as F64) + x } }
flow single(x: F64 at sample) -> [F64; 1] at sample { par i in 5 ..= 5 { ((i) as F64) + x } }";
    assert_eq!(rows(false, src, "closed", &[0.0]), [vec![0.0, 1.0, 2.0]]);
    assert_eq!(rows(false, src, "single", &[0.5]), [vec![5.5]]);
}

#[test]
fn what_a_delay_saves_in_an_arm_of_a_par_is_read_under_the_binding_of_the_arm_and_the_index() {
    // §11.4, §11.5: `prev~(match k + i { n => n })` in a `par`: the n of the arm is the k + i of the replica, and a delay
    // reads its argument in the second phase, under the n and the i of the replica it is in. For k = 3, 5 the first frame is
    // the `init` ([0, 0]) and the second the first frame's n: [3, 4] (the n of the last replica would give [4, 4]). With the i
    // in the stored value as well (`n + i`: [3, 5]) the index is read under its replica too.
    let src = "flow f(k: U32 at sample) -> [F64; 2] at sample {
  par i in 0 ..< 2 { prev~(match k + i { n => (n as F64) }) }
}
flow g(k: U32 at sample) -> [F64; 2] at sample {
  par i in 0 ..< 2 { prev~(match k + i { n => (n as F64) + (i as F64) }) }
}";
    let ks = || vec![("k", [3, 5].map(|k| Value::int(IntKind::U32, k)).to_vec())];
    let rows = |name: &'static str| {
        run_with(true, src, name, vec![], vec![], ks(), vec![2]).iter().map(row).collect::<Vec<_>>()
    };
    assert_eq!(rows("f"), [vec![0.0, 0.0], vec![3.0, 4.0]]);
    assert_eq!(rows("g"), [vec![0.0, 0.0], vec![3.0, 5.0]]);
}

/// `init` of the flow `name` with `config`, then one `process` of the frames `xs` (unclean: the sources have an arm that binds `n` and
/// reads `k`, E0309, §5.1).
fn open_run(
    src: &str,
    name: &'static str,
    config: Vec<(&'static str, Value)>,
    params: Vec<(&'static str, Value)>,
    xs: &[f64],
) -> Result<Vec<f64>, Stop> {
    let xs = doubles(xs);
    with_checked(src, false, move |a| {
        let (view, def) = (super::sema_view::View::new(a), super::expr_tests::def_named(a, name));
        let mut me = Instance::init(view, def, 48000.0, &config, None)?;
        me.process(&params, &[("x", &xs[..])], xs.len(), None).map(|outs| f64s(&outs))
    })
}

#[test]
fn the_results_of_nested_pars_are_held_to_the_limit_before_they_are_all_made() {
    // §11.5: the evaluator holds `Limits::most` (2^20 = 1 048 576) places in a value (the spec has no limit, so a value over
    // it is `Unavailable` and not a wrong value), as `[e; N]` does for `N` times the places of `e`; a `par` of n replicas that
    // have p places each is n p. `cube` is 128 * 128 * 128 = 2 097 152 values: over, and `Unavailable` once the first of its 128
    // rows (16 384 values) shows it (a count of one `par` at a time sees 128, 128 and 128 and builds 2 million values).
    // `wide` is 2000 rows of `[x; 1000]`, 2 000 000: over too. `small` is 32 * 32 * 32 = 32 768, under: its last value
    // is x + 31 = 36 for x = 5.
    let src = "flow cube(x: I64 at sample) -> I64 at sample {
  (par i in 0 ..< 128 { par j in 0 ..< 128 { par k in 0 ..< 128 { x + ((k) as I64) } } })[0][0][0]
}
flow wide(x: I64 at sample) -> I64 at sample { (par i in 0 ..< 2000 { [x; 1000] })[0][0] }
flow small(x: I64 at sample) -> I64 at sample {
  (par i in 0 ..< 32 { par j in 0 ..< 32 { par k in 0 ..< 32 { x + ((k) as I64) } } })[31][31][31]
}";
    let run = |name: &'static str| {
        with_flow(src, name, |view, def| {
            let mut me = Instance::init(view, def, 48000.0, &[], None).expect("init");
            let x = [Value::int(IntKind::I64, 5)];
            me.process(&[], &[("x", &x[..])], 1, None)
        })
    };
    for name in ["cube", "wide"] {
        let r = run(name);
        assert!(matches!(r, Err(Stop { fault: Fault::Unavailable(_), .. })), "{name}: {r:?}");
    }
    assert!(matches!(&run("small"), Ok(o) if o[0].same(&Value::int(IntKind::I64, 36))), "{:?}", run("small"));
}

#[test]
fn a_match_arm_binding_read_by_a_param_or_init_argument_has_its_value_at_that_stage() {
    // The binding of the arm has the clock of its object, so the `param` argument `(n as F64)` of
    // `lp~` (k = 3, x = 2.0: 2.0 * 3.0 = 6.0) and the `init` arguments of `st~` and of `prev~` (k = 3: x + 3.0 = 5.0, and the delay starts from 3.0) read the part of
    // the object that the arm takes (here the whole of it), made at that stage and not in the arm. What the arm does not read is as before: `k` itself, a
    // `match` inside the argument that binds its own `m`, the binding read in a `sample` input (`mul~` multiplies x = 2.0 by n = 3.0: 6.0).
    let src = "flow lp(x: F64 at sample, g: F64 at param) -> F64 at sample { x * g }
flow mul(x: F64 at sample, y: F64 at sample) -> F64 at sample { x * y }
flow st(a: F64 at init, x: F64 at sample) -> F64 at sample { x + a }
flow blk(x: F64 at sample, k: U32 at param) -> F64 at sample { match k { n => lp~(x, (n as F64)), } }
flow blk_k(x: F64 at sample, k: U32 at param) -> F64 at sample { match k { n => lp~(x, (k as F64)), } }
flow blk_own(x: F64 at sample, k: U32 at param) -> F64 at sample { lp~(x, match k { m => (m as F64), }) }
flow blk_sample(x: F64 at sample, k: U32 at param) -> F64 at sample { match k { n => mul~(x, (n as F64)), } }
flow ini_delay(k: U32 at init, x: F64 at sample) -> F64 at sample { prev~(x, match k { n => (n as F64) }) }
flow ini_inst(k: U32 at init, x: F64 at sample) -> F64 at sample { match k { n => st~((n as F64), x), } }
flow ini_k(k: U32 at init, x: F64 at sample) -> F64 at sample { prev~(x, match k { _ => (k as F64) }) }";
    let k = |name| (name, Value::int(IntKind::U32, 3));
    let by_param = |name: &'static str| open_run(src, name, vec![], vec![k("k")], &[2.0]);
    let by_init = |name: &'static str| open_run(src, name, vec![k("k")], vec![], &[2.0]);
    same64(&by_param("blk").expect("a param argument that reads the binding"), &[6.0]);
    same64(&by_init("ini_delay").expect("the init of a delay that reads the binding"), &[3.0]);
    same64(&by_init("ini_inst").expect("an init argument of an instance that reads the binding"), &[5.0]);
    same64(&by_param("blk_k").expect("a param argument that reads k"), &[6.0]);
    same64(&by_param("blk_own").expect("a match of the argument that binds its own"), &[6.0]);
    same64(&by_param("blk_sample").expect("a sample argument that reads the arm binding"), &[6.0]);
    same64(&by_init("ini_k").expect("an init argument that reads k"), &[3.0]);
}

/// The text of the expression that panicked in one frame of the flow `name` of `src` (`cols` the inputs of the frame), or "" for none.
fn panic_text(src: &'static str, name: &'static str, cols: Vec<(&'static str, Value)>) -> String {
    with_checked(src, true, move |a| {
        let (view, def) = (super::sema_view::View::new(a), super::expr_tests::def_named(a, name));
        let mut me = Instance::init(view, def, 48000.0, &[], None).expect("init");
        let ins: Vec<(&str, Vec<Value>)> = cols.into_iter().map(|(n, v)| (n, vec![v])).collect();
        let ins: Vec<(&str, &[Value])> = ins.iter().map(|(n, v)| (*n, &v[..])).collect();
        match me.process_outcome(&[], &ins, 1, None).expect("an outcome") {
            Outcome::Ok(_) => String::new(),
            Outcome::Panic { stop, .. } => src[stop.at.start as usize..stop.at.end as usize].to_string(),
        }
    })
}

#[test]
fn the_conditions_of_an_if_chain_stop_at_the_first_true_one() {
    // §11.5: "条件、対象、パターンとガードは上から評価し、取る枝が決まった所で止める". `if c { 1 } else if 100 / d > 5 { 2 } else { 3 }` with d = 0: the second condition
    // divides by zero, and it is evaluated only when `c` is false. The branches are plain here: the panic is the one of the condition.
    let src = "flow chain(c: Bool at sample, d: I32 at sample) -> I32 at sample { if c { 1 } else if 100 / d > 5 { 2 } else { 3 } }";
    assert_eq!(panic_text(src, "chain", vec![("c", Value::Bool(true)), ("d", i32v(0))]), "");
    assert_eq!(panic_text(src, "chain", vec![("c", Value::Bool(false)), ("d", i32v(0))]), "100 / d");
    // The third condition is not evaluated when the second is true.
    let src = "flow chain3(c: Bool at sample, e: Bool at sample, d: I32 at sample) -> I32 at sample {
  if c { 1 } else if e { 2 } else if 100 / d > 5 { 3 } else { 4 }
}";
    let at = |c, e| panic_text(src, "chain3", vec![("c", Value::Bool(c)), ("e", Value::Bool(e)), ("d", i32v(0))]);
    assert_eq!(
        (at(true, false), at(false, true), at(false, false)),
        (String::new(), String::new(), "100 / d".to_string())
    );
}
