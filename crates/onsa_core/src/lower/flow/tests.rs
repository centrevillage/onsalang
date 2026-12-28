//! The order of the stores of `tick` (§11.4, W7-07) and the time of the
//! lowering of a flow, which grows with its state linearly (R-498).

use std::time::{Duration, Instant};

/// §12.4: only the buffer of the annotated delay, even on a slower tick.
#[test]
fn bulk_marks_only_the_delay_buffer() {
    for (input, value, out, path) in [
        ("sample", "(delay~(delay~(x, 2), 4))", "line", "line"),
        ("param", "vdelay~(x at (sample / 4), 2.0, 4)", "line at sample", "line.vdelay_0"),
    ] {
        let m = crate::tests::core(&format!(
            "pub flow f(x: F32 at {input}) -> F32 at sample {{\n  @mem(bulk) let line = {value}\n  {out}\n}}"
        ));
        let (ty, facts) = &m.flows[0].states[0];
        let crate::TypeDefKind::Struct { fields } = &m.ty(*ty).kind else { panic!("expected a state") };
        let marked = |suffix| {
            let name = format!("{path}.{suffix}");
            let i = fields.iter().position(|(n, _)| *n == name).expect("delay field");
            facts[i].bulk
        };
        assert!(marked("buf"));
        assert!(!marked("w"));
        assert_eq!(facts.iter().filter(|f| f.bulk).count(), 1);
    }
}

/// The `tick` of the flow `name` of `src`, as in the dump of the Core.
fn tick(src: &str, name: &str) -> String {
    crate::dump::dump_item(&crate::tests::core(src), &format!("t.{name}.__tick"))
}

/// The place of `what` in `text`, which holds it once.
fn at(text: &str, what: &str) -> usize {
    assert_eq!(text.matches(what).count(), 1, "`{what}` once in:\n{text}");
    text.find(what).unwrap_or_default()
}

/// §11.4: the inner delay of `prev~(prev~(x))` is read for the store of the
/// outer one, before its own store, so the outer one keeps the inner one's
/// output of this tick (x[n-2]), not what the inner one stores now. (The
/// normal form puts the read out of the store, to the statement before.)
#[test]
fn a_delay_inside_a_delay_is_read_in_the_outer_store_before_its_own_store() {
    let t = tick("pub flow f(x: F32 at sample) -> F32 at sample { prev~(prev~(x)) }", "f");
    let (out, inner_read, outer, inner) =
        (at(&t, "let __out"), at(&t, "_out.prev_1: F32 = s.1\n"), at(&t, "s.0 = _out.prev_1\n"), at(&t, "s.1 = x"));
    assert!(out < inner_read && inner_read < outer && outer < inner, "{t}");
}

/// R-03: a replica of a `par` stores in a loop of its own after the output,
/// so the `^y` its stored value reads is the `y` of this tick; the `Build`
/// that computes the replicas stores nothing.
#[test]
fn the_replicas_of_a_par_store_in_a_loop_after_the_output() {
    let src = "pub flow f(x: F32 at sample) -> F32 at sample {
  let a = par i in 0 ..< 2 { prev~(x * F32.from(i) + ^y) }
  let y = a[0] + x
  y
}";
    let t = tick(src, "f");
    let (out, store) = (at(&t, "let __out"), at(&t, "s.0[known i].0 = "));
    assert!(out < store && t[out..store].contains("for i in"), "{t}");
    assert_eq!((t.matches("for i in").count(), t.matches("build __i < 2").count()), (1, 1), "{t}");
}

/// §11.5, §12.7 (W8-07): the value of a `par` is a `Build` of an element
/// of each replica, its variable read in it as a local `__i` of its own
/// (`Replicas::build`): of a first of 0, the variable of the `Build`; else
/// that `+% from`, the index of the replica that less the first. A `let`
/// of it is the place it is made in, not a copy of a temporary (R-565).
#[test]
fn the_value_of_a_par_is_built_in_its_place() {
    let src = "flow ramp(step: F32 at param) -> F32 at sample {
  let p = prev~(^p) + step
  p
}
pub flow f(x: F32 at sample) -> [F32; 4] at sample { par i in 0 ..< 4 { x * F32.from(i) } }
pub flow g(x: F32 at sample) -> [F32; 4] at sample { par i in 2 ..< 6 { x + F32.from(i) } }
pub flow h() -> [F32; 2] at sample {
  let vs = par i in 0 ..< 3 { ramp~(F32.from(i + 1)) }
  [vs[0] + vs[2], vs[1]]
}";
    let first = "  let _out.par_0 at __out: [F32; 4] = build __i < 4 {\n    (x * s.0[known __i].0)\n  }\n";
    assert!(tick(src, "f").contains(first), "{}", tick(src, "f"));
    let from = "build __k < 4 {\n    let __i: U32 = (__k +% 2:U32)\n    (x + s.0[known (__i -% 2:U32)].0)\n  }\n";
    assert!(tick(src, "g").contains(from), "{}", tick(src, "g"));
    let t = tick(src, "h");
    let made = "  let vs@0: [F32; 3] = build __i < 3 {\n    let vs.ramp_0: F32 = t.ramp.__at_i.__tick(inout s.0[known __i].0)\n";
    assert!(t.contains(made) && t.matches(": [F32; 3] = ").count() == 1, "{t}");
}

/// A `par` whose replicas are instances alone stores nothing in `tick` (an
/// instance stores in its own), so no loop is made for it: its value is a `Build`.
#[test]
fn a_par_of_instances_alone_has_no_loop_of_stores() {
    let src = "pub flow lp(x: F32 at sample) -> F32 at sample { x + prev~(x) }
pub flow f(x: F32 at sample) -> F32 at sample {
  let a = par i in 0 ..< 2 { lp~(x) }
  a[0] + a[1]
}";
    let t = tick(src, "f");
    assert_eq!((t.matches("for i in").count(), t.matches("build __i < 2").count()), (0, 1), "{t}");
    assert!(at(&t, "lp.__tick") < at(&t, "let __out"), "{t}");
}

/// A flow of `n` pairs of `let`s, each pair a `let` the state keeps and a
/// `let` with a `prev~` and a `delay~` (the form of R-498): about 4 `n`
/// fields of the state.
fn wide(n: usize) -> String {
    let mut src = String::from("pub flow f(x: F32 at sample, p: F32 at param) -> F32 at sample {\n");
    let mut prev = "x".to_string();
    for k in 0..n {
        src += &format!("  let a{k}: F32 = p * {k}.5\n  let t{k} = {prev} + prev~(x * a{k}) + delay~(x, 2)\n");
        prev = format!("t{k}");
    }
    src + &format!("  {prev}\n}}\n")
}

/// The time of the lowering alone (not the analysis, not `dump`) of
/// [`wide`] of `n`: the least of three, apart from a pause of the machine.
fn lowering_time(n: usize) -> Duration {
    let (_, pkg) = crate::tests::package(&wide(n));
    let a = crate::tests::analyze(&pkg);
    assert!(a.diagnostics.is_empty(), "{} diagnostics", a.diagnostics.len());
    let once = |_| {
        let start = Instant::now();
        let m = crate::lower(&pkg, &a);
        let took = start.elapsed();
        assert!(m.is_ok(), "the lowering failed");
        took
    };
    (0..3).map(once).min().unwrap_or_default()
}

/// Four times the state takes about four times as long (linear), not
/// sixteen (the square of R-498): less than eight, apart from the speed of
/// the machine.
#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_the_lowering_of_a_flow_is_linear_in_its_state() {
    let (small, large) = (lowering_time(1000), lowering_time(4000));
    let ratio = large.as_secs_f64() / small.as_secs_f64();
    println!("1000: {small:?}, 4000: {large:?}, ratio {ratio:.2}");
    assert!(ratio < 8.0, "1000: {small:?}, 4000: {large:?}, ratio {ratio:.2}");
}

/// §11.5, S-1094: an `if~` evaluates its conditions to the one that holds,
/// then every branch in the order of the text (each instance goes on), then
/// chooses; in `ctl`, the field of a later condition is written while the
/// one before it is false, that of a branch with no condition (§11.3).
#[test]
fn an_if_tilde_evaluates_its_conditions_then_every_branch() {
    let src = "pub flow acc(x: F32 at sample) -> F32 at sample { x + prev~(x) }
pub flow f(x: F32 at sample, p: F32 at param, q: F32 at param) -> F32 at sample {
  if~ p > 1.0 { acc~(x) } else if q * 2.0 > 1.0 { acc~(x * (q + 1.0)) } else { x }
}";
    let t = tick(src, "f");
    let (taken, first, second, choice) = (
        at(&t, "let __taken"),
        at(&t, "acc.__tick(inout s.0"),
        at(&t, "acc.__tick(inout s.1"),
        at(&t, "(__taken == 0"),
    );
    assert!(taken < first && first < second && second < choice, "{t}");
    let ctl = crate::dump::dump_item(&crate::tests::core(src), "t.f.__ctl");
    let (c1, guard, c2, body) = (at(&ctl, "p@4.0 > 1.0"), at(&ctl, "if (!s."), at(&ctl, "* 2.0"), at(&ctl, "+ 1.0"));
    assert!(c1 < guard && guard < c2 && c2 < body, "{ctl}");
}

/// §11.5, S-1094 (1): a `match~` chooses its arm first (the scrutinee, then
/// the pattern and the guard of each arm while none is taken), then
/// evaluates every arm body in the order of the text (each instance goes
/// on), then takes the value of the arm chosen.
#[test]
fn a_match_tilde_chooses_its_arm_then_evaluates_every_arm_body() {
    let src = "pub flow acc(x: F32 at sample) -> F32 at sample { x + prev~(x) }
pub flow f(x: F32 at sample, k: U32 at sample) -> F32 at sample {
  match~ k { 0 => acc~(x), n if n > 5 => acc~(x * 2.0), _ => x }
}";
    let t = tick(src, "f");
    let (arm, first, second, body0, body1, choice) = (
        at(&t, "let __arm: U32 = 3:U32"),
        at(&t, "if ((__arm == 3:U32) && (k == 0:U32))"),
        at(&t, "if (n > 5:U32)"),
        at(&t, "acc.__tick(inout s.0"),
        at(&t, "acc.__tick(inout s.1"),
        at(&t, "if (__arm == 0:U32)"),
    );
    assert!(arm < first && first < second && second < body0 && body0 < body1 && body1 < choice, "{t}");
}

/// S-1131: a binding read at `param` has a place in `ctl`, declared at its
/// head; the arm of a node is chosen before it, once in a scope however
/// many nodes of the arm read it, and the arms before it with it.
#[test]
fn the_bindings_read_at_param_have_places_and_an_arm_is_chosen_once() {
    let src = "pub flow lp(x: F32 at sample, g: F32 at param) -> F32 at sample { x * g }
pub flow f(x: F32 at sample, o: Option[F32] at param, n: I32 at param) -> F32 at sample {
  match~ o {
    Some(v) if n > 0 => lp~(x, v + 1.0),
    Some(w) => lp~(x, w) + lp~(x, w * 2.0) + lp~(x, w * 3.0),
    None => x,
  }
}";
    let ctl = crate::dump::dump_item(&crate::tests::core(src), "t.f.__ctl");
    let (v, w, first) =
        (at(&ctl, "let __bind.v: F32 = unset"), at(&ctl, "let __bind.w: F32 = unset"), at(&ctl, "s.0 = p.0"));
    assert!(v < first && w < first, "{ctl}");
    // One choice of all the arms, with the field of the guard (S-1233: the
    // walk of the `match~` at its place chooses before the work of its arms).
    assert_eq!(ctl.matches(": U32 = 3:U32").count(), 1, "{ctl}");
    assert_eq!(ctl.matches("__bind.v = v").count(), 1, "{ctl}");
    assert_eq!(ctl.matches("__bind.w = w").count(), 1, "{ctl}");
    let (w_set, lp1) = (at(&ctl, "__bind.w = w"), at(&ctl, "Params { g: __bind.w }"));
    assert!(w_set < lp1, "{ctl}");
}

/// S-1244, S-1245: a `match~` that a `^name` chooses is chosen at the end of
/// the stage alone: the calls in its arms are where the delay is written, and
/// its binding has its value at the stage of a slower delay in an arm too.
#[test]
fn a_match_tilde_a_past_value_chooses_is_chosen_at_the_end_and_its_calls_are_where_they_are_written() {
    let src = "pub flow acc(x: F32 at sample) -> F32 at sample { x + prev~(x) }
pub flow f(x: F32 at sample, o: Option[F32] at param) -> F32 at sample {
  let y = prev~(match~ ^v { Some(b) => acc~(x) + ((prev~(b at (sample / 4))) at sample), None => acc~(x * 2.0) })
  let v: Option[F32] = o
  y + x
}";
    let t = tick(src, "f");
    let (call0, call1, read, choice) =
        (at(&t, "acc.__tick(inout s.2"), at(&t, "acc.__tick(inout s.4"), at(&t, "= s.1\n"), at(&t, "let __arm: U32"));
    assert!(call0 < call1 && call1 < read && read < choice, "{t}");
    let slow = crate::dump::dump_item(&crate::tests::core(src), "t.f.__tick_4");
    let (bound, store) = (at(&slow, "__bind.b = b\n"), at(&slow, "= __bind.b\n"));
    assert!(bound < store, "{slow}");
}

/// §11.4, S-1131: a binding read in the first argument of a delay in a
/// `par` has a place of each replica, which the stores at the end of
/// `tick` read.
#[test]
fn a_binding_a_delay_stores_in_a_par_has_a_place_of_each_replica() {
    let src = "pub flow f(x: F32 at sample, k: U32 at sample) -> F32 at sample {
  (par i in 0..<2 { match~ k { 0 => prev~(x), n => prev~(F32.from(n)) } })[0]
}";
    let t = tick(src, "f");
    let (place, write, store) = (
        at(&t, "let __bind.n: [U32; 2] = unset:[U32; 2]"),
        at(&t, "__bind.n[known __i] = n"),
        at(&t, "s.0[known i].1 = round.U32.F32(__bind.n[known i])"),
    );
    // The store is in the loop of the stores after the output.
    let stores = t.rfind("for i in").unwrap_or_default();
    assert!(place < write && write < stores && stores < store, "{t}");
}

/// §11.9: the body of `.down~(N)` reads a `sample_rate()` of 1/N, divided
/// at each boundary, the outermost first (as each part runs the one it
/// wraps), not once by the product, which rounds otherwise below the normal
/// floats; a call with no modifier passes the rate as it is. The value of
/// the chain is the output of its head, read at the tick of its frame.
#[test]
fn the_rate_of_a_child_under_down_is_divided_at_each_boundary() {
    let src = "flow rate() -> F32 at sample { sample_rate() }
pub flow f() -> F32 at sample {
  (rate~().down~(2).down~(4) at sample) + rate~()
}";
    let m = crate::tests::core(src);
    let init = crate::dump::dump_item(&m, "t.f.init");
    assert!(init.contains("t.rate.init(((sample_rate / 4.0:F32) / 2.0:F32))"), "{init}");
    assert!(init.contains("s.2 = t.rate.init(sample_rate)"), "{init}");
    let slow = crate::dump::dump_item(&m, "t.f.__tick_8");
    assert!(slow.contains("t.rate.__tick(inout s.1)"), "{slow}");
}

/// The flows of the tests of events, and `body` the rest of the module.
fn events(body: &str) -> String {
    let flows = "flow gen(x: U32 at sample) -> U32 at event { if x % 3 != 0 { Some(x) } else { None } }
flow fwd(m: U32 at event) -> U32 at event { Some(m) }
flow part(x: U32 at sample, c: U32 at event) -> U32 at event { let _ = 100 / c\n  Some(x) }
flow both(a: U32 at event, b: U32 at event) -> U32 at event { let _ = b\n  Some(a) }
flow cnt(m: U32 at event) -> U32 at sample { let n = prev~(^n) + m\n  n }
flow stamp(m: U32 at event) -> U32 at event { Some(m + sample_tick()) }
";
    format!("{flows}{body}")
}

/// The function `t.<name>` of [`events`] of `body`, as in the dump of the Core.
fn event_fn(body: &str, name: &str) -> String {
    crate::dump::dump_item(&crate::tests::core(&events(body)), &format!("t.{name}"))
}

/// That `text` holds each of `parts` once, in their order.
fn in_order(text: &str, parts: &[&str]) {
    let places: Vec<usize> = parts.iter().map(|p| at(text, p)).collect();
    assert!(places.is_sorted(), "{parts:?} at {places:?} in:\n{text}");
}

/// §11.11, S-1234, S-1235: the stage of the events of a call is run once,
/// where the call is written, after its run; a receiver above it has run by
/// then, and its own tick is in that stage, as what the delay there stores.
#[test]
fn the_stage_of_an_event_runs_after_the_run_of_the_call_that_gives_it() {
    let f = "pub flow f(x: U32 at sample) -> U32 at sample {
  let h = cnt~(prev~(^d))
  let d = gen~(x)
  h + (d at sample)
}";
    let t = event_fn(f, "f.__tick");
    in_order(
        &t,
        &[
            "t.cnt.__tick(inout",
            "let __event",
            "t.gen.__tick(inout",
            "Some =>",
            "t.f.__ev_0(inout s, payload(",
            "let __out",
        ],
    );
    let e = event_fn(f, "f.__ev_0");
    in_order(&e, &["ev: U32) -> ()", "t.cnt.__ev_0(inout", "let d: U32 = ev\n", "= d\n}"]);
    assert!(!e.contains("t.gen."), "{e}");
}

/// The call that gives an event and takes one of it (S-1235): at its event
/// its arguments, its tick, then the event as its value (in the normal form
/// in the order of the statements).
#[test]
fn a_call_that_takes_its_own_event_ticks_before_it_is_read() {
    let f = "pub flow f(x: U32 at sample) -> U32 at sample {
  let d = part~(x, prev~(^d))
  d at sample
}";
    let t = event_fn(f, "f.__tick");
    in_order(&t, &["t.part.__tick(inout", "t.f.__ev_0("]);
    assert!(!t.contains("t.part.__ev_0"), "{t}");
    in_order(&event_fn(f, "f.__ev_0"), &["d.prev_0: U32 = s.", "t.part.__ev_0(inout", "let d: U32 = ev\n", "= d\n}"]);
}

/// S-1236: one event of two inputs is a tick of each, in their order, and
/// what the first gives is done before the second.
#[test]
fn the_events_of_the_first_tick_are_before_the_second() {
    let f = "pub flow f(x: U32 at sample) -> U32 at sample {
  let m = gen~(x)
  let e = both~(m, m)
  e at sample
}";
    in_order(&event_fn(f, "f.__ev_0"), &["t.both.__ev_0(inout", "t.f.__ev_1(inout s, payload(", "t.both.__ev_1(inout"]);
}

/// An output that is the event of a call goes through the functions from the
/// stage that makes it to the one the caller runs, after the stores of each.
#[test]
fn the_functions_on_the_way_give_the_event_of_the_output() {
    let f = "pub flow line(x: U32 at sample) -> U32 at event {
  let a = gen~(x)
  let n = prev~(^n) + a
  let b = fwd~(n)
  Some(b)
}
pub flow f(x: U32 at sample) -> U32 at sample { cnt~(line~(x)) }";
    let option = "std.core.Option__U32";
    let (t, a, b) = (event_fn(f, "line.__tick"), event_fn(f, "line.__ev_0"), event_fn(f, "line.__ev_1"));
    in_order(
        &t,
        &[&format!("let __out: {option} = {option}.None"), "__out = t.line.__ev_0(", "t.fwd.__tick(", "  __out\n}"],
    );
    in_order(&a, &[&format!("let __out: {option} = {option}.None"), "__out = t.line.__ev_1(", "= n\n", "  __out\n}"]);
    in_order(&b, &[&format!("let __out: {option} = {option}.Some(b)"), "  __out\n}"]);
    // Both flows have their boundary functions (§11.6).
    let m = crate::tests::core(&events(f));
    let made =
        |n: &str| m.flows.iter().find(|x| x.name == n).map(|x| (x.fns.process.is_some(), x.fns.render.is_some()));
    assert_eq!([made("t.line"), made("t.f")], [Some((true, true)), Some((true, true))]);
}

/// §3.5, S-1241: a condition read where it is written is kept in a local
/// before the call below that gives the event it reads.
#[test]
fn a_condition_of_an_event_is_kept_before_the_stage_of_the_event() {
    let f = "pub flow f(x: U32 at sample) -> U32 at sample {
  let q = prev~(^z) > 3
  let y = prev~(prev~(x).reset_if~(q at sample))
  let z = gen~(x)
  y
}";
    in_order(
        &event_fn(f, "f.__tick"),
        &["let y.prev_0@5: Bool = s.0\n", "t.gen.__tick(", "t.f.__ev_0(", "if y.prev_0@5 {"],
    );
}

/// §3.5: a field read as a condition is kept in a local only in a function
/// a call gives out events in; not in a `tick` with events of an input
/// alone (`a`), nor in one whose call gives them out in the function of the
/// event of an input (`b`: `fwd~(m)`).
#[test]
fn a_condition_of_a_field_is_read_in_place_where_no_call_gives_events() {
    let flow = |name: &str, call: &str, cond: &str| {
        format!(
            "pub flow {name}(m: U32 at event, x: U32 at sample) -> U32 at sample {{\n{call}  cnt~(x).when~(({cond} > 3) at sample)\n}}\n"
        )
    };
    let src = format!(
        "flow fwd(m: U32 at event) -> U32 at event {{ Some(m) }}\nflow cnt(x: U32 at sample) -> U32 at sample {{ x / 2 }}\n{}{}",
        flow("a", "", "m"),
        flow("b", "  let e = fwd~(m)\n", "e")
    );
    for name in ["a", "b"] {
        let t = tick(&src, name);
        assert!(!t.contains("__cond") && t.contains("  if s."), "{name}:\n{t}");
    }
}

/// S-1240, S-1249: what a delay stores reads an event with no `^` in a local
/// made where it is written, after the work in it and whatever a condition
/// with a `^` chooses; a `^name` at the end of the stage. A part of
/// `sample / 4` of the end of its stage too, in the function of that tick.
#[test]
fn what_a_delay_stores_of_events_is_read_where_it_is_written() {
    let f = "pub flow f(x: U32 at sample) -> U32 at sample {
  let p = prev~(^d)
  let q = prev~((gen~(x + 1) at sample) + (if ^k > 1 { p at sample } else { ^d at sample }))
  let k = x + 1
  let d = gen~(x)
  q
}";
    let t = event_fn(f, "f.__tick");
    let (inner, outer) = (at(&t, "t.gen.__tick(inout s.3, __t"), at(&t, "let k: U32"));
    // The reads of the state (the `let q@` of the `prev~` is after them).
    let state = |r: usize| t[r..].lines().next().is_some_and(|l| l.contains(": U32 = s."));
    let reads: Vec<usize> = t.match_indices("let q@").map(|x| x.0).filter(|&r| state(r)).collect();
    assert_eq!(
        reads.iter().filter(|&&r| inner < r && r < outer).count(),
        3,
        "two reads and the value of the delay:\n{t}"
    );
    let f = "pub flow f(x: U32 at (sample / 4)) -> U32 at sample {
  let p = prev~(^d)
  let q = prev~(((p at (sample / 4)) * 2 + ^k) at sample)
  let k = x + 1
  let d = gen4~(x)
  q
}
flow gen4(x: U32 at (sample / 4)) -> U32 at event { Some(x) }";
    let t = event_fn(f, "f.__tick_4");
    in_order(
        &t,
        &[
            "let q._hoist_0: U32 = s.",
            "let k: U32",
            "t.gen4.__tick_4(",
            "t.f.__ev_0(",
            "= (q._hoist_0 * 2:U32)\n  s.5 = (__t + k)",
        ],
    );
    assert!(!event_fn(f, "f.__tick").contains("_hoist"), "{t}");
}

/// S-1250: a reset that an event ticks between the place a delay is written
/// at and its store waits for the store, of a delay in another too, whose
/// condition is read at the place of the delay; `reset` drops the flags, the
/// soft one does not read them.
#[test]
fn the_reset_of_an_event_in_the_stage_of_a_delay_is_after_its_store() {
    let f = "flow inner(x: U32 at sample) -> U32 at sample {
  let e = prev~(^d)
  let y = prev~(prev~(x, 9).reset_if~(e > 5), 7)
  let d = gen~(x)
  y
}
pub flow f(x: U32 at sample, c: Bool at sample) -> U32 at sample { inner~(x).reset_if~(c) }";
    let nine = "s.2 = const t.inner.__k0";
    at(&event_fn(f, "inner.__k0"), "9:U32");
    at(&event_fn(f, "inner.init"), nine);
    let t = event_fn(f, "inner.__tick");
    in_order(
        &t,
        &[
            "s.3 = true",
            "t.gen.__tick(",
            "t.inner.__ev_0(",
            "let y.prev_0: U32 = s.2",
            "s.2 = x\n",
            "s.3 = false",
            "if s.4 {",
            "s.4 = false",
            nine,
        ],
    );
    let ev = event_fn(f, "inner.__ev_0");
    in_order(&ev, &["if (e > 5:U32) {", "if s.3 {", "s.4 = true", "} else {", nine]);
    in_order(&event_fn(f, "inner.reset"), &[nine, "s.3 = false", "s.4 = false"]);
    let kept = event_fn(f, "inner.__reset_kept");
    assert!(kept.contains(nine) && !kept.contains("s.3") && !kept.contains("s.4"), "{kept}");
}

/// §11.11: the stage of a call in a `par` is of the replica that gave the
/// event. It takes the variables of the `par`s around the call alone, the
/// outermost first, after the time, and makes no loop of them; of those inside
/// it, in its work and in its stores, one (in `tick`, the `Build` of their
/// values, of a variable of its own); a replica past `U32` is at the
/// variable less the first.
#[test]
fn the_stage_of_a_call_in_a_par_is_of_the_replica_that_gave_the_event() {
    let f = "pub flow f(x: U32 at sample) -> U32 at sample {
  let r = par i in 0..<2 { par j in 1..<4 { cnt~(stamp~(gen~(x * i + j))) } }
  r[0][1] + r[1][2]
}";
    let t = event_fn(f, "f.__tick");
    let build = ["build __i < 2", "build __k < 3", "let __j: U32 = (__k +% 1:U32)"];
    in_order(&t, &[build[0], build[1], build[2], "t.f.__ev_0(inout s, t, __i, __j, payload("]);
    assert!(!t.contains("ev_1"), "{t}");
    let e = event_fn(f, "f.__ev_0");
    // The place of the replica, the variable less the first (`-%`), proved
    // in range of the values the callers give the parameters (V-37): no check.
    let place = "s.1[known i].0[known (j -% 1:U32)]";
    let call = format!("t.stamp.__ev_0(inout {place}.1, t, ev)");
    in_order(&e, &["inout s: t.f.State, t: U32, i: U32, j: U32, ev: U32) -> ()", &call]);
    in_order(&e, &[&call, "t.f.__ev_1(inout s, i, j, payload("]);
    let e1 = event_fn(f, "f.__ev_1");
    let header = "inout s: t.f.State, i: U32, j: U32, ev: U32) -> ()";
    in_order(&e1, &[header, &format!("t.cnt.__ev_0(inout {place}.0, ev)")]);
    assert!(!e.contains("for ") && !e1.contains("for "), "{e}{e1}");
    let f = "pub flow f(x: U32 at sample) -> U32 at sample {
  let d = gen~(x)
  let r = par i in 4294967294..=4294967295 {
    (match~ fwd~(d + i) { 0 => 9, n => (par j in 0..<3 { match~ n + j { 0 => 1, v => prev~(v) } })[2] }) at sample
  }
  r[0] + r[1]
}";
    let e = event_fn(f, "f.__ev_0");
    in_order(
        &e,
        &[
            "(inout s: t.f.State, ev: U32) -> ()",
            "for i in 4294967294:U32..=4294967295:U32",
            "t.f.__ev_1(inout s, i, payload(",
        ],
    );
    let e = event_fn(f, "f.__ev_1");
    in_order(
        &e,
        &[
            "(inout s: t.f.State, i: U32, ev: U32) -> ()",
            "let __bind.v: [U32; 3] = unset",
            "build __j < 3",
            "__bind.v[known __j] = v\n",
            "s.1[known (i -% 4294967294:U32)].1[known j].0 = __bind.v[known j]",
        ],
    );
    at(&e, "let __bind.n: U32 = unset");
    assert_eq!((e.matches("for ").count(), e.matches("for j in 0:U32..3:U32").count()), (1, 1), "{e}");
}

/// S-1240: a part a delay stores in a `par` is read where the delay is
/// written, of each replica, in loops over the `par`s inside the delay alone.
#[test]
fn what_a_delay_stores_of_events_in_a_par_is_read_of_each_replica() {
    let f = "pub flow f(x: U32 at sample) -> U32 at sample {
  let p = prev~(^d)
  let o = par i in 0..<2 {
    prev~((par j in 0..<3 { par l in 1..<5 { x + ((p * (i + j + l)) at sample) } })[1][2])
  }
  let d: U32 = gen~(x)
  o[0] + o[1]
}";
    let t = event_fn(f, "f.__tick");
    let parts = [
        "let __early",
        "let o@",
        "build __i < 2",
        "for j in",
        "for l in",
        "__early.o.prev_0[known __i][known j][known (l -% 1:U32)] = s.1[known __i].",
    ];
    let all: Vec<usize> = parts.iter().map(|p| t.find(p).unwrap_or_else(|| panic!("{p}: {t}"))).collect();
    assert!(all.is_sorted(), "{t}");
    in_order(
        &t,
        &[
            "let __early.o.prev_0: [[[U32; 4]; 3]; 2] = unset",
            "t.gen.__tick(",
            "(x + __early.o.prev_0[known i][known __j][known (__l -% 1:U32)])",
        ],
    );
}

/// §11.4: the stage of an event takes the time of the stage that ticks it.
#[test]
fn the_stage_of_an_event_takes_the_time_of_its_position() {
    let f = "pub flow f(x: U32 at sample) -> U32 at sample {
  let a = gen~(x)
  let b = stamp~(a)
  b at sample
}";
    at(&event_fn(f, "f.__tick"), "t.f.__ev_0(inout s, t, payload(");
    in_order(
        &event_fn(f, "f.__ev_0"),
        &["(inout s: t.f.State, t: U32, ev: U32)", "t.stamp.__ev_0(inout s.", "t.f.__ev_1(inout s, payload("],
    );
}

/// §11.11, S-1251: a tick whose runs of an `.up~` give several events gives
/// them in an array, made directly in their places in order (S-1264's P2,
/// at `__n & (N − 1)`, proved in range, S-1298). A `None` of the source
/// takes no place. The caller runs the stage of each after the callee, in their
/// order. The stage of an event gives one.
#[test]
fn a_tick_gives_several_events_in_an_array_in_their_order() {
    let f = "flow two() -> U32 at event { let d = gen~(1).up~(2)\n  let b = fwd~(d)\n  Some(b) }
flow four() -> U32 at event { let d = two~().up~(2)\n  Some(d) }
pub flow f() -> U32 at sample { cnt~(four~()) }";
    let t = event_fn(f, "two.__tick");
    // The event is made in its place (S-1264's P2): no temporary.
    assert!(!t.contains("let __t"), "{t}");
    in_order(
        &t,
        &[
            "-> [std.core.Option__U32; 2]",
            "let __out: [std.core.Option__U32; 2] = [std.core.Option__U32.None; 2]",
            "let __n: U32 = 0:U32",
            "for __j",
            "Some => {",
            "__out[known (__n & 1:U32)] = t.two.__ev_0(inout s, payload(__event, Some, 0))\n",
            "__n = (__n +% 1:U32)",
            "_ => {",
        ],
    );
    let e = event_fn(f, "two.__ev_0");
    in_order(&e, &["-> std.core.Option__U32", "__out = t.two.__ev_1(inout s, payload(__event, Some, 0))"]);
    let t = event_fn(f, "four.__tick");
    assert!(!t.contains("let __t"), "{t}");
    let events = "let __events: [std.core.Option__U32; 2] = t.two.__tick(inout s.0)";
    in_order(
        &t,
        &[
            "-> [std.core.Option__U32; 4]",
            "for __j",
            events,
            "for __i",
            "= __events[known __i]",
            "__out[known (__n & 3:U32)] = t.four.__ev_0(",
        ],
    );
    let t = event_fn(f, "f.__tick");
    in_order(
        &t,
        &[
            "-> U32",
            "t.four.__tick(inout s.",
            "for __i",
            "= __events[known __i]",
            "t.f.__ev_0(inout s, ",
            "t.cnt.__tick(",
        ],
    );
    assert!(!t.contains("__n"), "{t}");
}

/// S-1298: the place of the next event in an array of 2^k is `__n & (2^k −
/// 1)`, of the same value, which the stage proves in range (of 2 and 4
/// above, of 8 here); in one of another length (the lowering makes none: the
/// length is of the N of `.up~`s, §11.9), `__n`, checked.
#[test]
fn the_place_of_the_next_event_is_masked_in_an_array_of_a_power_of_two() {
    let f = "flow jv() -> U32 at event { Some(sample_tick()) }
flow w3() -> U32 at event { Some(jv~().up~(8).when~(sample_tick() % 3 == 0)) }
pub flow f() -> U32 at sample { cnt~(w3~()) }";
    let t = event_fn(f, "w3.__tick");
    let at = "__out[known (__n & 7:U32)] = t.w3.__ev_0(";
    in_order(&t, &["-> [std.core.Option__U32; 8]", "let __n: U32 = 0:U32", at, "__n = (__n +% 1:U32)"]);
    use crate::ir::*;
    let (mut tys, span) = (Types::default(), onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0));
    let place = |n: u32, tys: &mut Types| {
        let out = Expr::new(tys.intern(TyKind::Array(Types::U32, n)), span, ExprKind::Local(LocalId(0)));
        let next = Some(Expr::new(Types::U32, span, ExprKind::Local(LocalId(1))));
        super::Gave { out, next }.place(tys).ok().expect("a place")
    };
    let ExprKind::Index { index, bounds: Bounds::Checked, .. } = place(3, &mut tys).kind else { panic!("an index") };
    assert!(matches!(index.kind, ExprKind::Local(LocalId(1))), "{index:?}");
    let ExprKind::Index { index, .. } = place(4, &mut tys).kind else { panic!("an index") };
    let ExprKind::Binary { op: BinOp::BitAnd, rhs, .. } = index.kind else { panic!("a mask") };
    assert!(matches!(rhs.kind, ExprKind::Lit(Lit::Int(3))), "{rhs:?}");
}

/// §11.4, S-1217: the time of the stage of an event inside an `.up~` is that
/// of its run 0, of each `.up~` around it, and divided by a `.down~`.
#[test]
fn the_time_of_an_event_in_an_up_is_of_its_run_0() {
    let f = "pub flow f(x: U32 at sample) -> U32 at sample {
  let d = gen~(x)
  let a = stamp~(d).up~(2)
  let b = stamp~(d).up~(4).down~(2)
  (a at sample) + (b at sample)
}";
    let e = event_fn(f, "f.__ev_0");
    let parts = [
        "((t << 1:U32) | 0:U32)",
        "t.stamp.__ev_0(inout s.",
        "t.f.__ev_1(",
        "((t >> 1:U32) | (t_hi << 31:U32))",
        " << 2:U32) | 0:U32)",
    ];
    let places: Vec<usize> = parts.iter().map(|p| e.find(p).unwrap_or_else(|| panic!("{p}: {e}"))).collect();
    assert!(places.is_sorted(), "{e}");
}

/// The flow `name` of the package `pkg` and its plan in `a`.
fn plan_of<'a>(
    pkg: &onsa_sema::Package,
    a: &'a onsa_sema::Analysis,
    name: &str,
) -> (onsa_sema::DefId, &'a onsa_sema::flow::FlowInfo) {
    let id = crate::tests::own_def(a, name);
    assert_eq!(a.def(id).name_span.file, pkg.modules[0].file);
    (id, a.plan(onsa_sema::FlowId::decl(id)).unwrap())
}

/// The field `_ran` of a delay a guard stops is placed and read by the one
/// test `PlanNode::runs_guarded` (3c of W8-17): a plan whose node says it
/// runs guarded with no such field (the plan changed by hand, as the
/// mutant M11 of the field) is an internal error of the lowering at the
/// read, not a store of every tick.
#[test]
fn a_delay_a_guard_stops_with_no_field_of_its_run_is_an_internal_error() {
    let src = "pub flow f(c: Bool at sample, x: F32 at sample) -> F32 at sample {
  let a = prev~(x + 1.0).when~(c)
  let b = prev~(x + 2.0).reset_if~(c)
  a + b
}";
    let (sources, pkg) = crate::tests::package(src);
    let mut a = crate::tests::analyze(&pkg);
    assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&sources, &a.diagnostics));
    let lowered = crate::dump::dump(&crate::lower::lower(&pkg, &a).expect("the lowering"));
    assert!(lowered.contains("a._ran: Bool") && !lowered.contains("b._ran"), "{lowered}");
    let (id, _) = plan_of(&pkg, &a, "f");
    let info = a.flows.plan_mut(onsa_sema::FlowId::decl(id)).expect("the plan");
    let guards = info.nodes.iter().find(|n| n.runs_guarded()).expect("the delay of `.when~`").guards.clone();
    let reset = info.nodes.iter_mut().find(|n| n.chained_delay() && !n.runs_guarded()).expect("that of `.reset_if~`");
    std::sync::Arc::make_mut(&mut reset.shape).guards = guards;
    match crate::lower::lower(&pkg, &a) {
        Err(crate::LowerFailure::Internal { message, .. }) => assert!(message.contains("Ran"), "{message}"),
        Err(f) => panic!("another failure: {}", crate::tests::failure_text(&sources, &f)),
        Ok(_) => panic!("a lowering of a node with no field of its run"),
    }
}

/// The one way the body of a `par` is lowered of each replica
/// (`Replicas::scoped`, 5a of W8-17): the body runs in the scope of the
/// element, which is popped after it, whether it fails or not; a body
/// that makes no statement makes no loop, one that makes some a loop.
#[test]
fn the_scope_of_a_replica_is_popped_after_its_body_and_an_empty_body_makes_no_loop() {
    use super::*;
    let src = "pub flow f(x: F32 at sample) -> F32 at sample {
  let a = par i in 0 ..< 2 { prev~(x) }
  a[0] + a[1]
}";
    let (_, pkg) = crate::tests::package(src);
    let a = crate::tests::analyze(&pkg);
    let (flow, info) = plan_of(&pkg, &a, "f");
    let par = (0..info.nodes.len() as u32).map(NodeId).find(|&p| matches!(info.node(p).kind, PlanKind::Par { .. }));
    let (par, span) = (par.expect("the `par`"), a.def(flow).span);
    let mut lw = Lowerer::new(&pkg, &a, &crate::lower::LowerOptions::default(), 1);
    let Ok(fns) = lw.ensure_flow(FlowId::decl(flow)) else { panic!("the flow lowered") };
    let Ok(mut g) = Gen::of(&mut lw, (flow, span), info, ClockStage::SAMPLE, Types::UNIT) else { panic!("a function") };
    let s = g.param("s", Mode::Inout, lw.ty(TyKind::Struct(fns.state)));
    g.flow().push_scope(s.clone());
    let depth = |g: &mut Gen| g.flow().now.scopes.len();
    let mut out = Vec::new();
    let failed: R<()> = Replicas::scoped(&mut lw, &mut g.cx, (par, &s, span), &mut out, |_, cx, _, _, body| {
        assert_eq!(cx.flow.as_ref().expect("flow context").now.scopes.len(), 2, "the scope of the element");
        body.push(stmt(span, StmtKind::Break(0)));
        Err(internal(span, "the body"))
    });
    assert!(failed.is_err() && out.is_empty() && depth(&mut g) == 1, "{out:?}");
    let empty = Replicas::scoped(&mut lw, &mut g.cx, (par, &s, span), &mut out, |_, _, _, _, _| Ok(()));
    assert!(empty.is_ok(), "an empty body");
    assert!(out.is_empty() && depth(&mut g) == 1, "{out:?}");
    let some = Replicas::scoped(&mut lw, &mut g.cx, (par, &s, span), &mut out, |_, _, _, _, body| {
        body.push(stmt(span, StmtKind::Break(0)));
        Ok(())
    });
    assert!(some.is_ok(), "a body");
    assert!(matches!(&out[..], [Stmt { kind: StmtKind::ForRange { .. }, .. }]) && depth(&mut g) == 1, "{out:?}");
}

/// `init` writes `T.default()` in a loop of the replicas of a `par` whose
/// replica has such a field (`FlowInfo::starts_default_in`) and of no other:
/// one loop of it, before the loop of the other's `init`: of its variable,
/// over a range to the last of `U32` closed (S-257), and of no local of its own.
#[test]
fn the_defaults_of_init_loop_over_the_replicas_that_have_one() {
    let src = "flow g4(x: F32 at (sample * 4)) -> F32 at sample { x[0] + x[1] * 10.0 + x[2] * 100.0 + x[3] * 1000.0 }
pub flow f(x: F32 at sample) -> F32 at sample {
  let ys = par i in 4294967294 ..= 4294967295 {
    prev~(x + F32.from(i))
  }
  let zs = par i in 0 ..< 2 {
    (g4~(x + F32.from(i)).down~(4) at sample)
  }
  ys[0] + zs[1]
}";
    let m = crate::tests::core(src);
    let init = crate::dump::dump_item(&m, "t.f.init");
    // The default of `F32` is its literal (§6.3), no call.
    assert_eq!(init.matches(".default()").count(), 0, "{init}");
    let loops: Vec<&str> = init.lines().filter(|l| l.trim_start().starts_with("for ")).collect();
    assert_eq!(loops.len(), 3, "{init}");
    // The defaults are of the replicas of `zs` alone, in the first loop.
    let (first, second) = (at(&init, "[0.0:F32; 4]"), at(&init, "4294967294:U32..="));
    assert!(loops[0].contains("for i@") && first < second, "{init}");
    // A loop over them makes no local of its own (its variable is of the `par`).
    let f = m.fns.iter().find(|f| f.name == "t.f.init").expect("`init`");
    assert!(f.locals.iter().all(|l| l.name != "k"), "{init}");
    assert!(loops[1].contains("in 4294967294:U32..=4294967295:U32"), "{init}");
}

/// W8-07 U5 (V-27): the value an `.up~(N)` makes in the loop of its runs is
/// a local of the tick, `Unset` (each element is written before it is read).
#[test]
fn the_value_of_an_up_is_an_unset_local_of_the_tick() {
    let src = "flow cnt() -> F32 at sample {
  let y = 1.0 + prev~(^y)
  y
}
rt fn fold(x: [F32; 4]) -> F32 { x[0] + x[3] }
flow fold4(x: F32 at (sample * 4)) -> F32 at sample { fold(x) }
pub flow ch() -> F32 at sample { fold4~(cnt~().up~(4)) }
";
    at(&tick(src, "ch"), "let __value: [F32; 4] = unset:[F32; 4]");
}

#[test]
fn clock_constants_are_numbered_in_source_order_and_lowered_after_their_lets() {
    use crate::ConstKind;
    for (body, order) in [
        ("let y = prev~(x + (^a * 2))\nlet a = 3\ny", &[1, 0][..]),
        ("let a = 3\nlet b = a\nlet c = b * a\nx + c", &[0, 1, 2]),
        ("let y = prev~(x + (^a * 2))\nlet (a, b): (I32, I32) = (1, 2)\nlet c = b + a\ny + c", &[1, 2, 0]),
    ] {
        let m = crate::tests::core(&format!("pub flow f(x: I32 at sample) -> I32 at sample {{\n{body}\n}}"));
        let entries = m.consts.iter().filter(|c| c.kind == ConstKind::Clock);
        let names: Vec<_> = entries.map(|c| c.name.as_str()).collect();
        let want: Vec<_> = order.iter().map(|n| format!("t.f.__k{n}")).collect();
        assert_eq!(names, want, "{body}");
    }
}

#[test]
fn clock_initializer_has_only_its_own_bindings() {
    let m = crate::tests::core(
        "pub flow f(x: I32 at sample) -> I32 at sample {
  let (a, b): (I32, I32) = (1, 2)
  let d = match a { 0 => 1, v => v * b }
  x * d
}",
    );
    let k = m.consts.iter().find(|c| c.name == "t.f.__k1").unwrap();
    let Some(crate::ConstInit::Fn(id)) = k.init() else { panic!("{k:?}") };
    let f = m.fn_(*id);
    assert_eq!(f.name, "t.f.__k1.__init");
    let names: Vec<_> = f.locals.iter().map(|l| l.name.as_str()).collect();
    assert!(names.contains(&"v") && !names.iter().any(|&l| matches!(l, "x" | "a" | "b" | "d")), "{names:?}");
}

#[test]
fn clock_choice_follows_its_subject_only_when_needed() {
    // S-1368: a name alone needs the choice too. Repeated reads share it.
    for (tail, count) in [("v", 2), ("v + v", 2), ("(v * 2)", 3), ("(v * 2) + v", 3)] {
        let m = crate::tests::core(&format!(
            "const K: I32 = 3\npub flow f(x: I32 at sample) -> I32 at sample {{
                match~ K + 1 {{ v => prev~(x) + {tail} }}
            }}"
        ));
        let entries: Vec<_> = m.consts.iter().filter(|c| c.kind == crate::ConstKind::Clock).collect();
        assert_eq!(entries.len(), count, "{tail}");
        assert!(matches!(entries[0].init(), Some(crate::ConstInit::Expr(_))));
        assert_eq!(entries[0].span, entries[1].span);
        assert!(matches!(entries[1].init(), Some(crate::ConstInit::Fn(_))));
        if count == 3 {
            assert!(matches!(entries[2].init(), Some(crate::ConstInit::Expr(_))));
        }
    }
}

#[test]
fn clock_choice_skips_bindings_unread_in_the_body() {
    for (arms, count) in [("_ => prev~(x)", 1), ("v if v > 0 => prev~(x), _ => x", 2)] {
        let m = crate::tests::core(&format!(
            "const K: I32 = 3\npub flow f(x: I32 at sample) -> I32 at sample {{
                match~ K + 1 {{ {arms} }}
            }}"
        ));
        // Just the subject and, when present, the guard.
        assert_eq!(m.consts.iter().filter(|c| c.kind == crate::ConstKind::Clock).count(), count, "{arms}");
    }
}

#[test]
fn clock_choice_core_grows_linearly_with_the_arms() {
    fn size(n: usize, tilde: &str, x: &str) -> usize {
        let arms = (0..n).map(|i| format!("v if v == {i} => {x} + (v * 2),\n")).collect::<String>();
        let m = crate::tests::core(&format!(
            "const K: I32 = 3\npub flow f(x: I32 at sample) -> I32 at sample {{
                match{tilde} K {{ {arms} _ => x }}
            }}"
        ));
        if tilde.is_empty() {
            // One guard and one value per arm, plus the shared prefixes.
            assert_eq!(m.consts.iter().filter(|c| c.kind == crate::ConstKind::Clock).count(), 3 * n - 1);
        }
        let mut count = 0;
        for b in m.fns.iter().filter_map(|f| f.body.as_ref()) {
            crate::walk::walk_block(b, &mut |_| count += 1);
        }
        for c in &m.consts {
            if let Some(crate::ConstInit::Expr(e)) = c.init() {
                crate::walk::walk_expr(e, &mut |_| count += 1);
            }
        }
        count
    }
    for (tilde, x) in [("~", "prev~(x)"), ("", "x")] {
        let (small, large) = (size(50, tilde, x), size(100, tilde, x));
        assert!(small > 0 && small < large && large * 10 <= small * 21, "{small} -> {large}");
    }
}

#[test]
fn clock_initializers_choose_enclosing_arms_and_default_their_bindings() {
    for (body, names) in [
        ("match~ K { 0 => prev~(x), v => x + (v * 2) }", &["v"][..]),
        ("match~ K { v => match~ v { w if w > 0 => x + (w * 2), _ => prev~(x) } }", &["v", "w"]),
        ("match~ K { v => match~ K { w if w == v => x + (w * 2), _ => prev~(x) } }", &["v", "w"]),
    ] {
        let m = crate::tests::core(&format!(
            "const K: I32 = 0\npub flow f(x: I32 at sample) -> I32 at sample {{ {body} }}"
        ));
        let inits: Vec<_> =
            m.fns.iter().filter(|f| f.name.ends_with(".__init")).map(|f| crate::dump::dump_item(&m, &f.name)).collect();
        let choices: Vec<_> = inits.iter().filter(|s| s.contains("__bind.")).collect();
        assert_eq!(choices.len(), names.len(), "{body}");
        for (i, name) in names.iter().enumerate() {
            let init = choices[i].as_str();
            let set = at(init, &format!("__bind.{name} = {name}\n"));
            let default = at(init, &format!("__bind.{name} = 0:I32"));
            assert!(set < default && default < at(init, &format!("  __bind.{name}\n}}")), "{init}");
            if i > 0 {
                let guard = inits.iter().find(|s| !s.contains("__bind.")).unwrap();
                assert!(init.contains("const t.f.__k2"), "{init}");
                assert!(guard.contains("const t.f.__k0"), "{guard}");
            }
        }
        let inner = names.last().unwrap();
        let reader = m.consts.iter().rfind(|c| c.kind == crate::ConstKind::Clock).unwrap();
        at(&crate::dump::dump_item(&m, &reader.name), &format!("(const t.f.__k{} * 2:I32)", names.len() - 1));
        let tick = crate::dump::dump_item(&m, "t.f.__tick");
        assert!(tick.contains("const t.f.__k") && !tick.contains(&format!("__bind.{inner}")), "{tick}");
    }
}

#[test]
fn clock_path_stops_before_the_inner_test_and_shares_it() {
    use onsa_sema::flow::FlowStep::Test;
    let src = "const Z: I32 = 0
pub flow f(x: I32 at sample) -> I32 at sample {
  if false { if 1 / Z > 0 { x + (2 / Z) } else { x + (3 / Z) } } else { x }
}";
    let (_, pkg, a) = crate::tests::checked(src);
    let entries = &plan_of(&pkg, &a, "f").1.konsts;
    let [inner, yes, no] = entries.as_slice() else { panic!("{entries:?}") };
    let [outer @ Test { take: true, .. }] = inner.path.as_slice() else { panic!("{inner:?}") };
    let m = crate::tests::core(src);
    assert_eq!(m.consts.iter().filter(|c| c.kind == crate::ConstKind::Clock).count(), 3);
    for (part, take, n) in [(yes, true, 1), (no, false, 2)] {
        assert_eq!(part.path, [*outer, Test { cond: inner.expr, take }]);
        let init = crate::dump::dump_item(&m, &format!("t.f.__k{n}.__init"));
        let first = at(&init, "if false");
        let next = at(&init, "if const t.f.__k0");
        assert!(first < next && init[first..next].contains("panic(\"unreachable\")"), "{init}");
    }
}

#[test]
fn clock_path_retries_keep_the_completed_entry_and_the_reserved_init() {
    use crate::lower::{LowerOptions, Lowerer, Root};
    for (body, count) in
        [("if true { x + (2 * 3) + (K * 4) } else { x }", 2), ("match true { v if !v => x, _ => x + (K * 4) }", 3)]
    {
        let src = format!("const K: U32 = \"abc\".len()\npub flow f(x: U32 at sample) -> U32 at sample {{ {body} }}");
        let (_, pkg, a) = crate::tests::checked(&src);
        let flow = plan_of(&pkg, &a, "f").0;
        let lw = Lowerer::new(&pkg, &a, &LowerOptions::default(), pkg.modules[0].parsed.places())
            .lower_batch(&[(flow, Root::Flow)], None)
            .unwrap()
            .ok()
            .unwrap();
        assert_eq!(lw.holes.len(), 1);
        assert_eq!(lw.m.consts.iter().filter(|c| c.kind == crate::ConstKind::Clock).count(), count);
        let inits: Vec<_> = lw.m.fns.iter().filter(|f| f.name.ends_with(".__init")).collect();
        assert_eq!(inits.len(), count);
        assert!(inits.iter().all(|f| f.body.is_some()));
    }
}

#[test]
fn clock_path_binds_the_matching_alternative_before_reading_it() {
    let m = crate::tests::core(
        "const P: (I32, I32) = (3, 2)
pub flow f(x: I32 at sample) -> I32 at sample {
  match P { (1, v) | (v, 2) => x + (v * 2), _ => x }
}",
    );
    let init = crate::dump::dump_item(&m, "t.f.__k0.__init");
    let pick = at(&init, "pick(__choice; __match.1, __match.0)");
    assert!(pick < at(&init, "let v: I32") && pick < at(&init, "(v * 2:I32)"), "{init}");
}

#[test]
fn clock_path_records_the_arm_of_a_guard_and_of_an_unconditional_body() {
    use onsa_sema::flow::FlowStep::{Arm, Test};
    let (_, pkg, a) = crate::tests::checked(
        "const K: I32 = 3
pub flow f(x: I32 at sample) -> I32 at sample {
  match~ K {
    0 => prev~(x),
    3 if (6 / 2) > 0 => if true { x + (2 / 1) } else { x },
    _ => x,
  }
}",
    );
    let entries = &plan_of(&pkg, &a, "f").1.konsts;
    let [guard, body] = entries.as_slice() else { panic!("{entries:?}") };
    let [Arm { head, index: 1, guard: true }] = guard.path.as_slice() else { panic!("{guard:?}") };
    let [arm, Test { take: true, .. }] = body.path.as_slice() else { panic!("{body:?}") };
    assert_eq!(*arm, Arm { head: *head, index: 1, guard: false });
}

#[test]
fn clock_path_replaces_a_deferred_assert_at_its_site() {
    use crate::{ConstId, Deferred, ExprKind, MsgId, Outcome, PanicOrigin, Rule};
    let mut m =
        crate::tests::core("pub flow f(x: I32 at sample) -> I32 at sample { if x > 0 { x + (3 / 2) } else { x } }");
    let id = ConstId(m.consts.iter().position(|c| c.on_path).unwrap() as u32);
    let at = onsa_diag::Span::new(m.const_(id).span.file, 3, 7);
    let msg = MsgId(m.messages.len() as u32);
    m.messages.push("assert false".into());
    m.settle(id, Outcome::Deferred(Deferred { at, msg, origin: PanicOrigin::Assert }));
    let err = crate::verify(&m).unwrap_err();
    assert_eq!(err.rule, Rule::V20);
    assert!(err.message.contains("ConstOnPath"));
    assert!(super::constants::resolve(&mut m));
    crate::verify(&m).unwrap();
    let mut seen = 0;
    for b in m.fns.iter().filter_map(|f| f.body.as_ref()) {
        crate::walk::walk_block(b, &mut |e| {
            if let ExprKind::Panic { msg: got, origin, ref shown } = e.kind
                && got == msg
            {
                assert_eq!((e.span, origin, shown.len()), (at, PanicOrigin::Assert, 0));
                seen += 1;
            }
        });
    }
    assert_eq!(seen, 1);
}

const PARTS: &str = "flow lp(x: F32 at sample) -> F32 at sample {
  prev~(x) + x
}
flow add(x: F32 at sample, k: I32 at param) -> F32 at sample {
  let y = x + prev~(^y)
  y + F32.from(k)
}
";

/// §11.5: a part in a branch chosen at `sample` ticks in the block of its
/// branch, on the samples it is chosen alone; its `param` stage runs
/// whatever the choice, its argument of `param` under no condition of a
/// `sample` (`100 / d` panics where `d` is 0 even when `gate` is false).
#[test]
fn a_part_in_a_branch_ticks_in_its_block_and_its_param_stage_runs_always() {
    let src = format!(
        "{PARTS}pub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {{\n  if c {{ lp~(x) }} else {{ x }}\n}}\n\
         pub flow g(x: F32 at sample, d: I32 at param, gate: Bool at sample) -> F32 at sample {{\n  if gate {{ if d != 0 {{ add~(x, 100 / d) }} else {{ x }} }} else {{ x }}\n}}\n"
    );
    let t = tick(&src, "f");
    assert!(at(&t, "if c {") < at(&t, "t.lp.__tick(inout s.0, x)"), "{t}");
    assert!(at(&t, "} else {") > at(&t, "t.lp.__tick("), "{t}");
    let ctl = crate::dump::dump_item(&crate::tests::core(&src), "t.g.__ctl");
    at(&ctl, "(100:I32 / p.0)");
    assert!(!ctl.contains("if "), "{ctl}");
}

/// §11.5 (M11-10 U6a): the `init` and `param` stages of a part run under the
/// branches from the outermost that they decide, through a branch of
/// `sample` inside with no condition of it; a part whose `init` runs under a
/// condition is not initialized before it (S-27), and `reset` resets its
/// state only where it is. A part in no such branch keeps its `reset`.
#[test]
fn the_stages_of_a_part_run_under_the_branches_they_decide() {
    let src = format!(
        "{PARTS}pub flow g(x: F32 at sample, d: I32 at param, gate: Bool at sample) -> F32 at sample {{\n  if d != 0 {{ if gate {{ add~(x, 100 / d) }} else {{ x }} }} else {{ x }}\n}}\n\
         pub flow i(x: F32 at sample, a: Bool at init) -> F32 at sample {{\n  if a {{ lp~(x) }} else {{ lp~(x * 2.0) }}\n}}\n\
         pub flow o(x: F32 at sample, a: Bool at init) -> F32 at sample {{\n  lp~(if a {{ lp~(x) }} else {{ x }})\n}}\n\
         pub flow h(x: F32 at sample, d: I32 at param, e: I32 at param) -> F32 at sample {{\n  if x > F32.from(100 / d) {{ add~(x, 100 / e) }} else {{ x }}\n}}\n\
         pub flow j(x: F32 at sample, d: I32 at param) -> F32 at sample {{\n  match d {{ 5 => add~(x, 1), _ if x > 0.0 => add~(x, 2), _ => x }}\n}}\n\
         flow dv(x: F32 at sample, k: I32 at param) -> F32 at sample {{\n  x * F32.from(100 / (k - 7))\n}}\n\
         pub flow q(x: F32 at sample, n: I32 at init, d: I32 at param, e: I32 at param) -> F32 at sample {{\n  if x > 1.0 {{ dv~(x, if n > 0 {{ d }} else {{ e }}) }} else {{ x }}\n}}\n"
    );
    let m = crate::tests::core(&src);
    let ctl = crate::dump::dump_item(&m, "t.g.__ctl");
    assert!(at(&ctl, "if __early.__chosen {") < at(&ctl, "t.add.__ctl(inout s.0"), "{ctl}");
    assert_eq!((ctl.matches("if ").count(), ctl.matches("gate").count()), (1, 0), "{ctl}");
    let init = crate::dump::dump_item(&m, "t.i.init");
    let (off, cond, made) =
        (at(&init, "s.2.2 = false"), at(&init, "if __early.__chosen {"), at(&init, "s.1 = t.lp.init("));
    assert!(off < cond && cond < made && made < at(&init, "} else {\n    s.2 = t.lp.init("), "{init}");
    let reset = crate::dump::dump_item(&m, "t.i.reset");
    assert!(at(&reset, "if s.1.2 {\n    t.lp.reset(inout s.1)") < at(&reset, "if s.2.2 {"), "{reset}");
    let reset = crate::dump::dump_item(&m, "t.g.reset");
    assert!(reset.contains("t.add.reset(inout s.0)") && !reset.contains("if "), "{reset}");
    // Of the part around one in a branch, none (`FlowInfo::part_at`).
    let (init, reset) = (crate::dump::dump_item(&m, "t.o.init"), crate::dump::dump_item(&m, "t.o.reset"));
    assert!(init.contains("s.2.2 = false") && !init.contains("s.1.2 = false"), "{init}");
    assert!(reset.contains("{\n  t.lp.reset(inout s.1)\n  if s.2.2 {"), "{reset}");
    // Of a branch `param` does not decide, the work of its part after the choosing side (§11.3).
    let ctl = crate::dump::dump_item(&m, "t.h.__ctl");
    assert!(at(&ctl, "(100:I32 / p.0)") < at(&ctl, "(100:I32 / p.1)"), "{ctl}");
    // Its argument, as in no branch: the field of `param` it reads is written.
    let ctl = crate::dump::dump_item(&m, "t.q.__ctl");
    assert!(ctl.contains("t.dv"), "{ctl}");
    let ctl = crate::dump::dump_item(&m, "t.j.__ctl");
    assert!(
        at(&ctl, "exits {") < at(&ctl, "(inout s.1)") && at(&ctl, "  }\n  t.add") < at(&ctl, "(inout s.2)"),
        "{ctl}"
    );
}

/// §11.3, §11.5: a branch in the first argument of a delay chooses once where
/// it is written. Its part ticks under the condition, which is evaluated
/// once, in a local of the head that the store at the end of the tick reads
/// (a part in it too ticks once); the value of the part is in a local of
/// the head, which the store reads.
#[test]
fn a_branch_in_the_argument_of_a_delay_chooses_once() {
    let src = format!(
        "{PARTS}pub flow f(x: F32 at sample) -> F32 at sample {{\n  prev~(if lp~(x) > 0.0 {{ lp~(x * 2.0) }} else {{ x }})\n}}\n\
         pub flow m(x: F32 at sample, n: I32 at sample) -> F32 at sample {{\n  prev~(match n {{ 0 => lp~(x), k if k > 2 => 1.0, _ => x }})\n}}\n"
    );
    let t = tick(&src, "f");
    let (cond, guarded, store) = (
        at(&t, "__early.__chosen = (_out.lp_0 > 0.0:F32)"),
        at(&t, "__early._out.lp_1 = t.lp.__tick(inout s.2, (x * 2.0:F32))"),
        at(&t, "s.0 = if __early.__chosen {"),
    );
    assert!(at(&t, "t.lp.__tick(inout s.1, x)") < cond && cond < guarded && guarded < store, "{t}");
    assert!(at(&t, "if __early.__chosen {\n    __early._out.lp_1 =") < guarded, "{t}");
    assert_eq!(t.matches("> 0.0:F32").count(), 1, "{t}");
    let t = tick(&src, "m");
    assert_eq!(t.matches("t.lp.__tick(").count(), 1, "{t}");
    assert_eq!(t.matches("> 2:I32").count(), 1, "{t}");
}

/// §11.3, §11.5: a `match` in the first argument of a delay chooses once
/// where it is written: its scrutinee and the guard of an arm with a part are
/// evaluated once, in locals of the head that the store at the end of the
/// tick reads.
#[test]
fn a_match_in_the_argument_of_a_delay_chooses_once() {
    let src = format!(
        "{PARTS}pub flow m(x: F32 at sample, n: I32 at sample) -> F32 at sample {{\n  prev~(match n + 1 {{ 0 => lp~(x), _ => x }})\n}}\n\
         pub flow q(x: F32 at sample, n: I32 at sample) -> F32 at sample {{\n  prev~(match n {{ k if k > 2 => lp~(x), _ => x }})\n}}\n"
    );
    let t = tick(&src, "m");
    at(&t, "__early.__chosen = (n + 1:I32)");
    assert_eq!(t.matches("+ 1:I32").count(), 1, "{t}");
    assert_eq!(t.matches("if (__early.__chosen == 0:I32) {").count(), 2, "{t}");
    let t = tick(&src, "q");
    assert_eq!(t.matches("> 2:I32").count(), 1, "{t}");
    assert_eq!(t.matches("if __early.__chosen@6 {").count(), 2, "{t}");
}
