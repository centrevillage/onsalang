//! The choice of the hoisted subexpressions (§11.3, W7-05 U1, U2): the
//! largest slow Copy one, no name, `sample_rate()` or constant, the Copy
//! parts of one that is not Copy, guarded under conditions decided at `init`
//! or `param` (S-1157), of each replica in the body of a `par` (S-1140),
//! the stages its parts are read at, the checked constants (S-888 (c′)),
//! and the numbers and the order of the fields (§11.6, §12.4).

use std::collections::BTreeSet;

use onsa_syntax::ast::ExprId;

use crate::Analysis;
use crate::clock::ClockStage;
use crate::flow::{FieldOf, FlowInfo, Kept, Owner};
use crate::tests::check;

const HEAD: &str = "pub fn make(v: F32) -> F32 { v * 2.0 }
pub rt fn half(v: F32) -> F32 { v * 0.5 }
";

/// The analysis of `HEAD` and `src`, with no diagnostic, and its text.
fn flow(src: &str) -> (Analysis, String) {
    let text = format!("{HEAD}{src}");
    let a = check(&text);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    (a, text)
}

fn info(a: &Analysis) -> &FlowInfo {
    let id = crate::tests::own_def(a, "f");
    let f = a.plan(crate::FlowId::decl(id)).unwrap();
    assert!(f.complete);
    f
}

/// Each hoisted field: its path, its stage and the text of its subexpression.
fn hoists(src: &str) -> Vec<(String, ClockStage, String)> {
    let (a, text) = flow(src);
    let f = info(&a);
    f.hoists.iter().map(|h| (h.path.clone(), h.stage, h.span.text_in(&text).to_string())).collect()
}

fn one(path: &str, stage: ClockStage, text: &str) -> (String, ClockStage, String) {
    (path.to_string(), stage, text.to_string())
}

const B: ClockStage = ClockStage::Param;
const I: ClockStage = ClockStage::Init;

#[test]
fn the_largest_slow_subexpression_is_hoisted_and_its_names_are_read_at_its_stage() {
    let src = "pub flow f(x: F32 at sample, level: F32 at param) -> F32 at sample {
  x * (half(level) * 2.0 + 1.0)
}";
    assert_eq!(hoists(src), [one("_out._hoist_0", B, "(half(level) * 2.0 + 1.0)")]);
    let (a, _) = flow(src);
    let f = info(&a);
    let level = f.inputs[1];
    assert_eq!(f.read_at[&level].iter().copied().collect::<Vec<_>>(), [B]);
    assert!(!f.stored(Kept::Local(level)), "read at `param` only, in the field");
}

#[test]
fn names_sample_rate_and_constants_are_not_hoisted() {
    let src = "const K: F32 = 3.0
pub flow f(x: F32 at sample, level: F32 at param, p: (F32, F32) at param) -> F32 at sample {
  x * level + x * (level) + x * sample_rate() + x * (2.0 * K) + (level at sample)
}";
    assert_eq!(hoists(src), []);
}

#[test]
fn a_part_that_is_not_copy_stays_and_its_copy_parts_are_hoisted() {
    // Static literals only, so no value needs `Alloc` (§11.5).
    let src = "pub rt fn pick(o: Option[Str], x: F32) -> F32 { match o { Some(_) => x, None => 0.0 } }
pub flow f(x: F32 at sample, a: F32 at init) -> F32 at sample {
  pick(if a + 1.0 > 0.0 { Some(\"on\") } else { None }, x)
}";
    assert_eq!(hoists(src), [one("_out._hoist_0", I, "a + 1.0 > 0.0")]);
}

#[test]
fn a_call_that_is_not_rt_is_hoisted_to_init_with_what_holds_it_at_param() {
    let src = "pub flow f(x: F32 at sample, a: F32 at init, level: F32 at param) -> F32 at sample {
  let h = level * make(a)
  x * h + x * (make(a) * level)
}";
    // The field of a `let` at `param` holds its part at `init`; the outer
    // and the inner start at one place, the outer first (S-1164).
    assert_eq!(
        hoists(src),
        [
            one("h._hoist_0", I, "make(a)"),
            one("_out._hoist_0", B, "(make(a) * level)"),
            one("_out._hoist_1", I, "make(a)")
        ]
    );
}

/// Each hoisted field: its path, its stage, whether it is guarded and the
/// text of its subexpression.
fn guarded(src: &str) -> Vec<(String, ClockStage, bool, String)> {
    let (a, text) = flow(src);
    let f = info(&a);
    f.hoists.iter().map(|h| (h.path.clone(), h.stage, h.guarded, h.span.text_in(&text).to_string())).collect()
}

fn g(path: &str, stage: ClockStage, guarded: bool, text: &str) -> (String, ClockStage, bool, String) {
    (path.to_string(), stage, guarded, text.to_string())
}

/// S-1157 (D′): under conditions decided at `init` or `param` (an `if`, the
/// left of `&&`, the scrutinee of a `match`), a slow part has a guarded
/// field at the later of its stage and theirs; the conditions are hoisted
/// unguarded. The body of a `par` is no conditional position (S-1140).
#[test]
fn conditions_decided_at_init_or_param_guard_the_fields_under_them() {
    let src = "pub flow f(x: F32 at sample, a: F32 at init, level: F32 at param, n: I32 at param) -> F32 at sample {
  let p = if level > 0.5 { x * (level * 2.0) } else { x }
  let q = level > 0.5 && x > level * 2.0
  let r = match n { 0 => x * (level * 3.0), _ => x }
  let s = if a > 0.0 { x * (level + a) + x * (a * 2.0) } else { x }
  let t = if level > 0.5 { x * (a * 3.0) } else { x }
  let u = par i in 0 ..< 2 { x * (level * 4.0) }
  if q { p + r + s + t + u[0] } else { x }
}";
    assert_eq!(
        guarded(src),
        [
            g("p._hoist_0", B, false, "level > 0.5"),
            g("p._hoist_1", B, true, "(level * 2.0)"),
            g("q._hoist_0", B, false, "level > 0.5"),
            g("q._hoist_1", B, true, "level * 2.0"),
            g("r._hoist_0", B, true, "(level * 3.0)"),
            g("s._hoist_0", I, false, "a > 0.0"),
            g("s._hoist_1", B, true, "(level + a)"),
            g("s._hoist_2", I, true, "(a * 2.0)"),
            g("t._hoist_0", B, false, "level > 0.5"),
            g("t._hoist_1", B, true, "(a * 3.0)"),
            g("u.par_0._hoist_0", B, false, "(level * 4.0)"),
        ]
    );
}

/// A condition decided per sample (§11.3), or by a value that is not Copy
/// read at `sample` (S-1046 (a)), leaves what is under it where it is
/// reached; one in `at` is decided at the stage of its clock (S-1166).
#[test]
fn a_condition_decided_per_sample_leaves_its_branches_where_they_are_reached() {
    let src = "pub flow f(x: F32 at sample, a: I32 at init, level: F32 at param) -> F32 at sample {
  let c = level > 0.5
  let p = if x > 0.0 { if level > 0.5 { x * (level * 2.0) } else { x } } else { x }
  let q = match (if a > 0 { Some(\"on\") } else { None }) { Some(_) => x * (level * 3.0), None => x }
  let r = if (c at sample) { x * (level * 4.0) } else { x }
  p + q + r
}";
    let hoisted: Vec<String> = guarded(src).into_iter().map(|h| h.3).collect();
    assert_eq!(hoisted, ["a > 0"]);
}

/// The binding of an arm read in a guarded field is read at its stage, where
/// the arm binds it again; a condition that is a name is read there too.
#[test]
fn a_guarded_field_reads_its_conditions_and_the_bindings_of_its_arm_at_its_stage() {
    let src =
        "pub flow f(x: F32 at sample, o: Option[F32] at param, k: F32 at param, on: Bool at init) -> F32 at sample {
  let r = match o { Some(v) => v * k + x, None => x }
  r + (if on { x * (k * 2.0) } else { x })
}";
    assert_eq!(guarded(src), [g("r._hoist_0", B, true, "v * k"), g("_out._hoist_0", B, true, "(k * 2.0)")]);
    let (a, _) = flow(src);
    let f = info(&a);
    let on = f.inputs[3];
    assert!(f.read_at[&on].contains(&B), "`on` is read at `param` too");
    assert!(f.stored(Kept::Local(on)), "an input at `init` read at `param`");
    let v = f.read_at.iter().filter(|(l, _)| !f.inputs.contains(l) && f.clocks.locals[l] == crate::clock::Clock::Param);
    assert!(v.into_iter().any(|(_, s)| s.contains(&B)), "`v` is read at `param`");
}

/// S-888 (c′): a computed constant expression under conditions decided at
/// `init` or `param` is checked at their stage; under constants or a
/// condition per sample it is evaluated where it is reached. Each is
/// recorded with its conditions for W9-03.
#[test]
fn a_constant_expression_in_a_branch_is_checked_at_the_stage_of_its_conditions() {
    use crate::flow::Cond;
    let src = "const K: I32 = 2
const PAIR: (F32, F32) = (1.0, 2.0)
pub flow f(x: F32 at sample, n: I32 at param) -> F32 at sample {
  let p = if n == 0 { panic(\"bad n\") } else { x }
  let q = if K > 0 { x * (1.0 / 3.0) } else { x }
  let r = if x > 0.0 { x * (2.0 / 3.0) } else if n == 1 { 1.0 } else { (PAIR.1) }
  p + q + r
}";
    let (a, text) = flow(src);
    let f = info(&a);
    let ast = onsa_syntax::parse(onsa_diag::FileId(0), &text).ast;
    let mut found: Vec<(String, Option<ClockStage>, Cond)> = f
        .konsts
        .iter()
        .map(|k| (ast.expr(k.expr).span.text_in(&text).to_string(), f.check_of(k.expr), k.cond))
        .collect();
    found.sort();
    // A branch `{ e }` of a constant is the largest constant expression;
    // one of a literal, a name or a field of one (`{ 1.0 }`, `{ (PAIR.1) }`)
    // is not computed.
    let want = [
        ("(1.0 / 3.0)".to_string(), None, Cond::Const),
        ("(2.0 / 3.0)".to_string(), None, Cond::Late),
        ("K > 0".to_string(), None, Cond::None),
        // The tail of the block of a value only (its body).
        ("panic(\"bad n\")".to_string(), Some(B), Cond::Param),
    ];
    assert_eq!(found, want);
}

#[test]
fn the_arguments_of_a_node_are_roots_of_their_let() {
    let src = "pub flow f(x: F32 at sample, level: F32 at param) -> F32 at sample {
  let k = prev~((level * 2.0) at sample)
  k + x
}";
    assert_eq!(hoists(src), [one("k._hoist_0", B, "(level * 2.0)")]);
}

/// §11.6: numbered per `let` in the order of the starts; §12.4: after the
/// nodes of the output, the `let`s in their order and the output last.
#[test]
fn the_fields_are_numbered_per_let_and_follow_the_nodes() {
    let src = "pub flow f(x: F32 at sample, level: F32 at param) -> F32 at sample {
  let a = x * (level + 1.0) + x * (level + 2.0)
  let _ = x * (level + 3.0)
  a + x * (level + 4.0) + prev~(x)
}";
    let paths: Vec<String> = hoists(src).into_iter().map(|h| h.0).collect();
    assert_eq!(paths, ["a._hoist_0", "a._hoist_1", "_0._hoist_0", "_out._hoist_0"]);
    let (a, _) = flow(src);
    let f = info(&a);
    let names: Vec<&str> = f.fields.iter().map(|x| x.name.as_str()).collect();
    assert_eq!(
        names,
        ["_out.prev_0", "a._hoist_0", "a._hoist_1", "_0._hoist_0", "_out._hoist_0", "_poisoned", "_initialized"]
    );
    assert!(f.fields.iter().all(|x| !matches!(x.of, FieldOf::Hoist(h) if f.hoist(h).guarded)));
    assert_eq!(f.hoist(f.hoist_of(f.hoists[3].expr).expect("its field")).owner, Owner::Output);
}

/// S-1140 (its provisional form): a field of the body of a `par` is of
/// each replica: numbered in that body by itself in the order of the
/// starts, after the scope of the `par` (of a nested one too, and of one
/// in the output), in an argument of a node of the body (read at `param`
/// by `lp~`, its part at `init`), guarded under the conditions in that
/// body; the replica
/// holds it after its nodes, also a replica with no node, and the `State`
/// does not. A `par` whose body holds no node is named as one with no name,
/// the whole value of its `let` too (S-1175): `w.par_0`, `c.par_0`.
#[test]
fn the_fields_of_the_body_of_a_par_are_of_each_replica() {
    let src = "pub flow lp(x: F32 at sample, g: F32 at param) -> F32 at sample { x * g }
pub rt fn pair(xs: [F32; 2]) -> F32 { xs[0] + xs[1] }
pub flow f(x: F32 at sample, a: F32 at init, level: F32 at param, n: I32 at param) -> F32 at sample {
  let saws = par i in 0 ..< 2 { lp~(x, level * make(F32.from(i))) + x * (a * 2.0) }
  let m = x * (level + 1.0)
  let w = par i in 0 ..< 2 { pair(par j in 0 ..< 2 { x * make(F32.from(i + j)) }) }
  let c = par i in 0 ..< 2 { if n != 0 { x * F32.from(100 / n) } else { x } }
  saws[0] + m + w[1] + c[0] + pair(par k in 0 ..< 2 { x * (level * 3.0) })
}";
    assert_eq!(
        guarded(src),
        [
            g("m._hoist_0", B, false, "(level + 1.0)"),
            g("saws._hoist_0", I, false, "make(F32.from(i))"),
            g("saws._hoist_1", I, false, "(a * 2.0)"),
            g("w.par_0.par_0._hoist_0", I, false, "make(F32.from(i + j))"),
            g("c.par_0._hoist_0", B, false, "n != 0"),
            g("c.par_0._hoist_1", B, true, "F32.from(100 / n)"),
            g("_out.par_0._hoist_0", B, false, "(level * 3.0)"),
        ]
    );
    let (a, _) = flow(src);
    let f = info(&a);
    let names: Vec<&str> = f.fields.iter().map(|x| x.name.as_str()).collect();
    assert_eq!(names, ["saws", "w.par_0", "c.par_0", "_out.par_0", "m._hoist_0", "_poisoned", "_initialized"]);
    let replica = |path: &str| {
        let p = f.nodes.iter().find(|n| n.path == path).expect("the `par`");
        let owner = Owner::Par(f.node_of[&p.expr]);
        let fields = f.fields_of(owner).iter().map(|x| x.name.as_str()).collect::<Vec<_>>();
        let owned = f.hoists.iter().filter(|h| h.owner == owner).count();
        (fields, owned)
    };
    assert_eq!(replica("saws"), (vec!["lp_0", "_hoist_0", "_hoist_1"], 2));
    assert_eq!(replica("w.par_0"), (vec!["par_0"], 0));
    assert_eq!(replica("w.par_0.par_0"), (vec!["_hoist_0"], 1));
    assert_eq!(replica("_out.par_0"), (vec!["_hoist_0"], 1));
    let h = f.hoist_of(f.hoists[1].expr).expect("its field");
    assert_eq!((f.field(FieldOf::Hoist(h)), f.field_at(FieldOf::Hoist(h))), (Some("_hoist_0"), Some(1)));
}

/// A block of a value only (`{ b2 * 2.0 }`, the body of a branch or an arm)
/// is made of its tail in place, as parentheses: its tail is chosen.
#[test]
fn a_block_of_a_value_only_has_its_tail_hoisted() {
    let src = "pub flow f(x: F32 at sample, b2: F32 at param, c: I32 at init) -> F32 at sample {
  let a = if c == 0 { x } else { b2 * 2.0 }
  a + x * ({ b2 + 1.0 })
}";
    assert_eq!(
        guarded(src),
        [
            g("a._hoist_0", I, false, "c == 0"),
            g("a._hoist_1", B, true, "b2 * 2.0"),
            g("_out._hoist_0", B, false, "b2 + 1.0")
        ]
    );
}

/// S-1094: a guard of `match~` chooses, under the scrutinee and the guards
/// before it, so its slow part is guarded; an arm body, evaluated on every
/// sample, is under no more than the `match~`.
#[test]
fn the_guards_of_a_match_tilde_are_guarded_and_its_arm_bodies_are_not() {
    let src = "pub flow f(x: F32 at sample, level: F32 at param, n: I32 at param) -> F32 at sample {
  let r = match~ n { 0 if level * 2.0 > 1.0 => prev~(x) * (level * 3.0), _ => prev~(x) }
  r
}";
    assert_eq!(
        guarded(src),
        [g("r._hoist_0", B, true, "level * 2.0 > 1.0"), g("r._hoist_1", B, false, "(level * 3.0)")]
    );
}

/// S-1158 (c): a computed part and a node with no name of a tick slower
/// than the stage that reads them have fields written at the tick, guarded
/// under a condition decided at `init`; a name of a tick has none of its
/// own. The fields at a tick and the `let` of a tick read at `sample` start
/// at `T.default()` (S-1186, R-92), not those at `param` or `init`.
#[test]
fn a_computed_part_and_a_node_of_a_slow_tick_have_fields_at_the_tick() {
    use crate::clock::Ratio;
    let (t4, t8) = (ClockStage::Tick(Ratio(-2)), ClockStage::Tick(Ratio(-3)));
    let src = "pub flow f(x: F32 at sample, p: F32 at param, k: I32 at init) -> F32 at sample {
  let a = prev~(p at (sample / 4))
  let y = x * ((a * 2.0) at sample) + (a at sample) + (prev~(p at (sample / 8)) at sample)
  let z = if k > 0 { (a + 1.0) at sample } else { (p * 2.0) at sample }
  y + z
}";
    assert_eq!(
        guarded(src),
        [
            g("y._hoist_0", t4, false, "(a * 2.0)"),
            g("y._hoist_1", t8, false, "prev~(p at (sample / 8))"),
            g("z._hoist_0", I, false, "k > 0"),
            g("z._hoist_1", t4, true, "(a + 1.0)"),
            g("z._hoist_2", B, true, "(p * 2.0)"),
        ]
    );
    let (a, _) = flow(src);
    let f = info(&a);
    let starts: Vec<bool> =
        (0..f.hoists.len()).map(|h| f.starts_default(FieldOf::Hoist(super::HoistId(h as u32)))).collect();
    assert_eq!(starts, [true, true, false, true, false]);
    let local = |n: &str| f.lets.iter().find(|l| l.name.as_deref() == Some(n)).expect("the let").locals[0];
    assert!(f.starts_default(FieldOf::Let(local("a"))), "read at `sample` from its field");
    assert!(!f.starts_default(FieldOf::Let(local("y"))) && !f.starts_default(FieldOf::Input(f.inputs[1])));
}

#[test]
fn the_join_of_the_conditions_is_the_one_of_the_stages_that_decide_them() {
    use crate::clock::{EventSrc, Ratio};
    use crate::flow::Cond;
    let [a, b] = [0, 1].map(|i| ClockStage::Event(EventSrc::input(i)));
    // The letter's: constants, `init`, `param`, the two events, a `sample`.
    let atoms = [Cond::Const, Cond::Init, Cond::Param, Cond::Tick(a), Cond::Tick(b), Cond::Late];
    let of = |set: u32| -> Cond {
        let has = |i: u32| set & (1 << i) != 0;
        let ticks = [has(2), has(3), has(4), has(5)].into_iter().filter(|&x| x).count();
        match () {
            _ if has(5) || ticks > 1 => Cond::Late,
            _ if has(4) => Cond::Tick(b),
            _ if has(3) => Cond::Tick(a),
            _ if has(2) => Cond::Param,
            _ if has(1) => Cond::Init,
            _ if has(0) => Cond::Const,
            _ => Cond::None,
        }
    };
    let set_of = |c: Cond| atoms.iter().position(|&x| x == c).map_or(0, |i| 1u32 << i);
    for set in 0..1u32 << atoms.len() {
        // Any set of conditions, and one more on either side.
        for &x in &atoms {
            assert_eq!(of(set).join(x), of(set | set_of(x)), "{set:b} {x:?}");
            assert_eq!(x.join(of(set)), of(set | set_of(x)), "{x:?} {set:b}");
        }
        // §11.3: constants, `init` and the tick of the part only.
        for (part, i) in [(a, 3), (b, 4)] {
            assert_eq!(of(set).admits(part), set & !(0b11 | 1 << i) == 0, "{set:b}");
        }
        let periodic = ClockStage::Tick(Ratio(-2));
        assert_eq!(of(set).admits(periodic), set & !0b11 == 0, "{set:b}");
    }
    let at = ClockStage::SAMPLE;
    assert_eq!([Cond::Param, Cond::Tick(a), Cond::Late].map(|c| c.decided(at)), [B, a, at]);
}

#[test]
fn a_part_of_an_event_is_in_a_field_of_its_stage_and_its_names_are_not() {
    use crate::clock::{EventSrc, Ratio};
    let (v, s4) = (ClockStage::Event(EventSrc::input(0)), ClockStage::Tick(Ratio(-2)));
    let of = |body: &str| {
        hoists(&format!(
            "pub struct Bent: Default {{ note: F32 }}\npub flow f(v: F32 at event, m: Bent at event, x: F32 at sample, g: Bool at sample, p: F32 at param) -> F32 at sample {{\n  {body}\n}}"
        ))
    };
    let h = |n: usize| format!("_out._hoist_{n}");
    assert_eq!(of("half(v) * x"), [one(&h(0), v, "half(v)")]);
    assert_eq!(of("if v > 1.0 { half(v) } else { x }"), [one(&h(0), v, "v > 1.0"), one(&h(1), v, "half(v)")]);
    // A part of `param` is not hoisted under a condition of an event (S-1184).
    assert_eq!(of("if v > 1.0 { half(p) * x } else { x }"), [one(&h(0), v, "v > 1.0")]);
    // A name, and `at` of the stage that reads it; a field of it is a part (S-1197).
    let m = ClockStage::Event(EventSrc::input(1));
    assert_eq!(of("v * x + m.note + (v at sample)"), [one(&h(0), m, "m.note")]);
    assert_eq!(of("if g { m.note } else { v }"), [one(&h(0), m, "m.note")]);
    // S-1210's: an `at` of a slower tick is kept at the tick, of what is kept at the event.
    assert_eq!(of("(v at (sample / 4)) at sample"), [one(&h(0), s4, "(v at (sample / 4))")]);
    let two = [one(&h(0), s4, "(half(v) at (sample / 4))"), one(&h(1), v, "half(v)")];
    assert_eq!(of("(half(v) at (sample / 4)) at sample"), two);
    assert_eq!(of("((v at (sample / 4)) * 2.0) at sample"), [one(&h(0), s4, "((v at (sample / 4)) * 2.0)")]);
    assert_eq!(of("let w = v at (sample / 4)\n  w at sample"), []);
    // The node of an event.
    assert_eq!(of("prev~(v) * x"), [one(&h(0), v, "prev~(v)")]);
}

#[test]
fn a_part_of_an_event_is_refused_at_the_condition_of_another_stage() {
    for (body, stage) in [
        ("if p > 0.0 { half(v) } else { x }", "param"),
        ("if v > 1.0 { if p > 0.0 { half(v) } else { x } } else { x }", "param"),
        ("if v > 1.0 { if e { half(v) } else { x } } else { x }", "event"),
        ("if e { if x > 0.0 { half(v) } else { x } } else { x }", "event"),
        ("if v > 1.0 { if x > 0.0 { half(v) } else { x } } else { x }", "sample"),
    ] {
        let src = format!(
            "{HEAD}pub flow f(v: F32 at event, e: Bool at event, x: F32 at sample, p: F32 at param) -> F32 at sample {{\n  {body}\n}}\n"
        );
        let a = check(&src);
        let [d] = &a.diagnostics[..] else { panic!("{body}: {:?}", a.diagnostics) };
        assert_eq!((d.code, d.span.text_in(&src)), (onsa_diag::Code::E0815, "half(v)"), "{body}");
        assert!(d.message.contains(&format!("a condition decided at `{stage}`")), "{body}: {}", d.message);
    }
}

/// S-1197: a field read of a name of a tick under any condition, in a field
/// of its type written under no guard, the largest chain; of a binding that
/// its arm alone has, in a field written where its pattern matches, whatever
/// the conditions (S-1247): of no guard, the scrutinee being a name.
#[test]
fn a_field_read_of_a_name_under_a_condition_is_in_a_field_of_no_guard() {
    use crate::clock::EventSrc;
    let m = ClockStage::Event(EventSrc::input(0));
    let of = |body: &str| {
        guarded(&format!(
            "pub struct P: Default {{ a: F32, on: Bool }}
pub struct M: Default {{ p: P, q: F32 }}
flow lp(x: F32 at sample) -> F32 at sample {{ x + prev~(x) }}
pub flow f(m: M at event, x: F32 at sample, g: Bool at sample, k: I32 at init) -> F32 at sample {{
  {body}
}}"
        ))
    };
    let free = |n: usize, text: &str| g(&format!("_out._hoist_{n}"), m, false, text);
    assert_eq!(of("if g { m.p.a } else { (m).q }"), [free(0, "m.p.a"), free(1, "(m).q")]);
    assert_eq!(of("if g && m.p.on { x } else { 0.0 }"), [free(0, "m.p.on")]);
    let init = g("_out._hoist_0", I, false, "k > 0");
    assert_eq!(of("if k > 0 { m.q } else { x }"), [init.clone(), free(1, "m.q")]);
    // In a guarded part of the same tick it is read where it is.
    assert_eq!(of("if k > 0 { m.q * 2.0 } else { x }"), [init, g("_out._hoist_1", m, true, "m.q * 2.0")]);
    // A binding of a `match~` has a place, in the body of its arm.
    assert_eq!(of("match~ m { n => lp~(if g { n.q } else { x }) }"), [free(0, "n.q")]);
    // One of a `match` has none, nor one of a `match~` in a guard.
    let held = [free(0, "n.q")];
    assert_eq!(of("match m { n => x + n.q }"), held);
    assert_eq!(of("match~ m { n if x > 0.0 && n.q > x => lp~(x), _ => lp~(x) }"), held);
    assert_eq!(of("match~ m { n if n.q > x => lp~(x), _ => lp~(x) }"), held);
    assert_eq!(of("if g { match m { n => x + n.q } } else { x }"), held);
    assert_eq!(of("match m { n if g => x + n.q, n => n.p.a + x }"), [free(0, "n.q"), free(1, "n.p.a")]);
}

/// Walk the subtree anew for guarded fields of no arm, checks and the
/// work of each part in a branch. Even in a delay's first argument a
/// part runs where written, never at the end of the stage (§11.3).
fn writes_walked(f: &FlowInfo, ast: &onsa_syntax::ast::Ast, e: ExprId, s: ClockStage, late: bool) -> bool {
    let guarded = f.hoist_of(e).map(|h| f.hoist(h)).filter(|h| h.guarded && h.arms.is_empty());
    let here = guarded.map(|h| h.stage).or(f.check_of(e));
    (here == Some(s) && f.late.contains(&e) == late)
        || (!late && f.part_at(ast, e, s))
        || ast.sub_exprs(e).into_iter().any(|x| writes_walked(f, ast, x, s, late))
}

/// That `FlowInfo::writes_under` answers as [`writes_walked`] of every
/// expression of the `let`s and the output of each complete flow of the
/// module `text`, at each stage of their fields, checks and parts, of `late` and
/// not: the number of the flows and that of the true answers.
fn writes_agree(name: &str, text: &str) -> (usize, usize) {
    let p = crate::tests::pkg(&[("main", text)]);
    let a = crate::tests::analyze(&p);
    let ast = &p.modules[0].parsed.ast;
    let (mut flows, mut yes) = (0, 0);
    for (_, f) in
        crate::tests::own_plans(&a).filter(|(id, f)| f.complete && a.def(id.flow).name_span.file == p.modules[0].file)
    {
        flows += 1;
        let fields = f.hoists.iter().map(|h| h.stage).chain(f.checks.values().copied());
        let entries = f.nodes.iter().flat_map(|n| n.entries.iter().map(|x| x.caller));
        let stages: BTreeSet<_> = fields.chain(super::GUARDED).chain(entries).collect();
        let mut todo: Vec<ExprId> = f.lets.iter().map(|l| l.init).chain(f.output).collect();
        while let Some(e) = todo.pop() {
            for (&s, late) in stages.iter().flat_map(|s| [(s, false), (s, true)]) {
                let want = writes_walked(f, ast, e, s, late);
                assert_eq!(f.writes_under(ast, e, s, late), want, "{name} at {:?}", ast.expr(e).span);
                yes += usize::from(want);
            }
            todo.extend(ast.sub_exprs(e));
        }
    }
    (flows, yes)
}

/// `FlowInfo::writes_under` answers as the walk of the subtree did, in
/// every flow case: the set made once is the same judgment.
#[test]
fn writes_under_answers_as_the_walk_of_the_subtree() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/spec");
    let mut files = Vec::new();
    for sub in ["flow", "flow_clock", "flow_semantics", "flow_syntax"] {
        let paths = std::fs::read_dir(dir.join(sub)).expect("the cases").flatten().map(|d| d.path());
        files.extend(paths.filter(|p| p.extension().is_some_and(|x| x == "onsa")));
    }
    let (mut flows, mut yes) = (0, 0);
    for path in &files {
        let (f, y) = writes_agree(&path.display().to_string(), &std::fs::read_to_string(path).expect("a case"));
        (flows, yes) = (flows + f, yes + y);
    }
    assert!(files.len() >= 100 && flows >= 100 && yes > 0, "{} cases, {flows} flows, {yes} writes", files.len());
}

/// One part holds a guarded field of `param` of the end of the stage (it
/// reads `^m`, S-1244) and one that is not: both are under the `let`.
#[test]
fn a_part_with_a_late_write_and_an_early_one_of_one_stage_has_both() {
    let text = "pub flow f(x: F32 at sample, n: I32 at param) -> F32 at sample {
  let q = prev~(x + (if n != 0 { x * F32.from(100 / (n + ^m)) } else { x }) + (if n != 0 { x * F32.from(100 / n) } else { x }))
  let m = n - n
  q
}";
    assert_eq!(writes_agree("late and early", text).0, 1);
    let p = crate::tests::pkg(&[("main", text)]);
    let a = crate::tests::analyze(&p);
    let mine =
        crate::tests::own_plans(&a).find(|(id, f)| f.complete && a.def(id.flow).name_span.file == p.modules[0].file);
    let f = mine.expect("the flow").1;
    let (ast, q) = (&p.modules[0].parsed.ast, f.lets[0].init);
    assert!(f.writes_under(ast, q, B, true) && f.writes_under(ast, q, B, false));
}

/// The stages of a part in a branch (§11.5, M11-10 U6a): its `init` and
/// `param` under the branches from the outermost that the stage decides,
/// arm by arm (the scrutinee and the guards to it), and the branches the walk
/// of a stage goes through, from the first it does not decide; a scrutinee
/// that is not Copy is decided per sample, where it is read (§11.3), whatever
/// its clock, as the marking enters it (`FlowInfo::decided`).
#[test]
fn the_stages_of_a_part_in_a_branch_are_under_the_branches_they_decide() {
    let text = "flow acc(x: F32 at sample) -> F32 at sample {
  let y = x + prev~(^y)
  y
}
pub flow f(x: F32 at sample, n: I32 at init, d: I32 at param, gate: Bool at sample, a: F32 at init) -> F32 at sample {
  let p = if n != 0 { if gate { acc~(x) } else { x } } else { x }
  let q = match d { 0 => acc~(x * 2.0), _ if gate => acc~(x * 3.0), _ => acc~(x * 4.0) }
  let r = if gate { if d != 0 { acc~(x * 5.0) } else { x } } else { x }
  let s = match (if a > 0.0 { Some(\"on\") } else { None }) { Some(_) => acc~(x * 6.0), None => x }
  p + q + r + s
}";
    let p = crate::tests::pkg(&[("main", text)]);
    let a = crate::tests::analyze(&p);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let mine = crate::tests::own_plans(&a).find(|(id, f)| f.complete && a.def(id.flow).name == "f");
    let (f, ast) = (mine.expect("the flow").1, &p.modules[0].parsed.ast);
    let at = |t: &str| {
        let start = text.find(t).expect("the text") as u32;
        let x = (0..ast.exprs.len() as u32).map(ExprId).find(|&x| {
            let s = ast.expr(x).span;
            (s.start, s.end) == (start, start + t.len() as u32)
        });
        x.expect("an expression of the text")
    };
    let under = |t: &str| [I, B].map(|s| f.part_under(ast, at(t), s));
    assert_eq!(under("acc~(x)"), [true, true]);
    assert_eq!(under("acc~(x * 2.0)"), [false, true]);
    assert_eq!(under("acc~(x * 3.0)"), [false, false]);
    assert_eq!(under("acc~(x * 4.0)"), [false, false]);
    assert_eq!(under("acc~(x * 5.0)"), [false, false]);
    assert_eq!(under("acc~(x * 6.0)"), [false, false]);
    let seen = |t: &str| [I, B].map(|s| f.see_through(ast, at(t), s));
    assert_eq!(seen("{ if gate { acc~(x) } else { x } }"), [false, false]);
    assert_eq!(seen("{ acc~(x) }"), [true, true]);
    // An expression in such a branch, of which a part runs after the choosing side (§11.3).
    assert_eq!(seen("acc~(x)"), [true, true]);
    assert_eq!(seen("x * 5.0"), [true, true]);
    assert_eq!(seen("acc~(x * 2.0)"), [true, false]);
    assert_eq!(seen("acc~(x * 3.0)"), [true, true]);
    assert_eq!(seen("acc~(x * 4.0)"), [true, true]);
    assert_eq!(seen("acc~(x * 6.0)"), [true, true]);
}

/// The arguments a part in an arm reads at `init` and `param` (§11.5): under
/// the branches the stage decides, of an arm its whole choosing side, the
/// scrutinee and the guards to it ([`super::side`], as the writes). A guard
/// of `sample` leaves the arm undecided, so its scrutinee of `param` guards
/// none of the argument: its part of `init` is at `init`, and a call that is
/// not `rt` there is computed at `init` (no E0815), unlike in an arm that
/// `param` decides.
#[test]
fn the_arguments_of_a_part_in_an_arm_are_under_its_whole_choosing_side() {
    let src = "flow two(x: F32 at sample, g: F32 at param, k: F32 at init) -> F32 at sample {
  x + g + k
}
pub flow f(x: F32 at sample, d: I32 at param, e: F32 at param, a: F32 at init) -> F32 at sample {
  let p = match d { _ if x > 0.0 => two~(x, if a * 2.0 > 0.0 { e } else { make(a) }, a), _ => x }
  let q = match d { 0 => x, _ if e > 0.0 => two~(x, if a * 3.0 > 0.0 { e } else { e * 3.0 }, a), _ => x }
  p + q
}";
    assert_eq!(
        guarded(src),
        [
            g("p._hoist_0", I, false, "a * 2.0 > 0.0"),
            g("p._hoist_1", I, true, "make(a)"),
            // Of an arm `param` decides, the argument is evaluated at `param` under it, its part of `init` where it is.
            g("q._hoist_0", B, true, "e > 0.0"),
        ]
    );
}

/// The later `if`s of a chain of `if~` and the arms of `match~` are no branches (§11.5: `~` evaluates every branch
/// and arm body): a plain `if` in them that a stage decides guards the work of that stage under it, of a part and of an
/// expression that is no part; and an `if` in an argument a part reads at `init`, in a branch of `sample`, guards its own.
#[test]
fn a_chain_of_if_tilde_and_an_arm_of_match_tilde_are_no_branches() {
    let text = "flow acc(x: F32 at sample) -> F32 at sample {
  let y = x + prev~(^y)
  y
}
flow sc(x: F32 at sample, k: F32 at param) -> F32 at sample {
  x * k
}
pub flow f(x: F32 at sample, n: U32 at init, d: I32 at param, k: F32 at param) -> F32 at sample {
  let p = if~ x > 0.0 { acc~(x) } else if x > 1.0 { x } else { if n != 0 { acc~(x * F32.from(100 / n)) } else { x } }
  let q = match~ d { 0 => acc~(x), _ => if d > 1 { acc~(x * 3.0) } else { x } }
  let r = if x > 0.0 { sc~(x, if n != 0 { F32.from(100 / n) * k } else { 0.0 }) } else { x }
  p + q + r
}";
    let p = crate::tests::pkg(&[("main", text)]);
    let a = crate::tests::analyze(&p);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let mine = crate::tests::own_plans(&a).find(|(id, f)| f.complete && a.def(id.flow).name == "f");
    let (f, ast) = (mine.expect("the flow").1, &p.modules[0].parsed.ast);
    let at = |t: &str| {
        let start = text.find(t).expect("the text") as u32;
        let x = (0..ast.exprs.len() as u32).map(ExprId).find(|&x| {
            let s = ast.expr(x).span;
            (s.start, s.end) == (start, start + t.len() as u32)
        });
        x.expect("an expression of the text")
    };
    let under = |t: &str| [I, B].map(|s| f.part_under(ast, at(t), s));
    let seen = |t: &str| [I, B].map(|s| f.see_through(ast, at(t), s));
    assert_eq!((under("acc~(x * F32.from(100 / n))"), seen("x * F32.from(100 / n)")), ([true, true], [false, false]));
    assert_eq!((under("acc~(x * 3.0)"), seen("{ acc~(x * 3.0) }")), ([false, true], [true, false]));
    assert_eq!((under("acc~(x)"), seen("acc~(x)")), ([false, false], [false, false]));
    assert_eq!(seen("F32.from(100 / n) * k"), [false, false]);
    assert_eq!(seen("sc~(x, if n != 0 { F32.from(100 / n) * k } else { 0.0 })"), [true, true]);
}

/// The instances whose own work of `init` or `param` runs whatever a branch around them chooses (S-1570), with the
/// stage and the choosing expression of the outermost branch it does not decide; none in an arm of `match~` or in no
/// branch. And the binding of an arm of `match~` in a branch of `sample` read in an argument read at `param` and at
/// `init` is read where the argument is (R-685, no internal error).
#[test]
fn the_parts_that_run_whatever_a_branch_chooses_have_its_choosing_side() {
    let text = "flow sc(x: F32 at sample, k: F32 at param) -> F32 at sample {
  x * k
}
flow two(x: I32 at sample, g: I32 at param, k: I32 at init) -> I32 at sample {
  x + g + k
}
pub flow f(x: F32 at sample, d: I32 at param, k: F32 at param, y: I32 at sample, n: I32 at init) -> F32 at sample {
  let p = if x > 0.0 { if d > 0 { sc~(x, k) } else { x } } else { x }
  let q = if d > 1 { sc~(x * 2.0, k) } else { x }
  let r = match x > 1.0 { true => sc~(x * 3.0, k), false => x }
  let s = match~ d { 0 => sc~(x * 4.0, k), _ => x }
  let t = sc~(x * 5.0, k)
  let u = if y > 0 { match~ d { 0 => y, b0 => two~(y, b0 * 2, n) } } else { y }
  let v = if y > 0 { match~ n { 0 => y, b0 => two~(y, d, b0) } } else { y }
  p + q + r + s + t + F32.from(u + v)
}";
    let p = crate::tests::pkg(&[("main", text)]);
    let a = crate::tests::analyze(&p);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let mine = crate::tests::own_plans(&a).find(|(id, f)| f.complete && a.def(id.flow).name == "f");
    let (f, ast) = (mine.expect("the flow").1, &p.modules[0].parsed.ast);
    let shown = |e: ExprId| ast.expr(e).span.text_in(text).to_string();
    use crate::flow::Choosing::{Guard, If, Match};
    let kind = |k| match k {
        If => If,
        Match => Match,
        Guard(g) => Guard(shown(g)),
    };
    let mut free: Vec<_> = f.free_parts(ast).into_iter().map(|(e, s, h, k)| (shown(e), s, shown(h), kind(k))).collect();
    free.sort();
    let one = |e: &str, s, h: &str, m| (e.to_string(), s, h.to_string(), m);
    assert_eq!(
        free,
        [
            one("sc~(x * 2.0, k)", I, "d > 1", If),
            one("sc~(x * 3.0, k)", I, "x > 1.0", Match),
            one("sc~(x * 3.0, k)", B, "x > 1.0", Match),
            one("sc~(x, k)", I, "x > 0.0", If),
            one("sc~(x, k)", B, "x > 0.0", If),
            one("two~(y, b0 * 2, n)", I, "y > 0", If),
            one("two~(y, b0 * 2, n)", B, "y > 0", If),
            one("two~(y, d, b0)", I, "y > 0", If),
            one("two~(y, d, b0)", B, "y > 0", If),
        ]
    );
    // Made of what the base keeps (`decided`, the nodes), not kept itself: a flow of std read back from it has them too.
    let back: FlowInfo = postcard::from_bytes(&postcard::to_stdvec(f).unwrap()).unwrap();
    assert_eq!(back.free_parts(ast), f.free_parts(ast));
}

/// The steps to the receiver, with the first one guarding its event (§11.5).
/// Only the bodies before that step can be walked without a condition.
fn at_event(inputs: &str, body: &str, depth: usize, first: Option<usize>) {
    let text = format!(
        "pub flow acc(e: U32 at event) -> U32 at sample {{ e at sample }}
pub flow det(x: U32 at sample) -> U32 at event {{ Some(x) }}
pub flow f({inputs}) -> U32 at sample {{ {body} }}"
    );
    let p = crate::tests::pkg(&[("main", &text)]);
    let a = crate::tests::analyze(&p);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let (f, ast) = (info(&a), &p.modules[0].parsed.ast);
    let n = f.nodes.iter().find(|n| ast.expr(n.expr).span.text_in(&text).starts_with("acc~")).unwrap();
    let crate::clock::Clock::Event(src) = n.args.last().unwrap().at else { panic!("no event") };
    let s = ClockStage::Event(src);
    let mut path = Vec::new();
    let mut x = f.output.unwrap();
    while x != n.expr {
        let mut parts = super::branching::steps(ast, x);
        let child = parts.find(|p| ast.expr(p.x).span.contains(ast.expr(n.expr).span.start)).unwrap();
        path.extend(child.to.map(|step| (step, child.x)));
        x = child.x;
    }
    assert_eq!(path.len(), depth);
    assert_eq!(super::Guards::at_event(f, ast, src, path.iter().copied()), first);
    for (i, &(_, body)) in path.iter().enumerate() {
        assert_eq!(f.see_through(ast, body, s), i < first.unwrap_or(depth));
    }
    assert!(f.part_at(ast, n.expr, s));
}

#[test]
fn at_event_an_input_is_outside_every_branch() {
    at_event("m: U32 at event", "if m != 0 { match m { v => acc~(v) } } else { 0 }", 2, Some(0));
}

#[test]
fn at_event_a_reset_is_guarded_at_the_event_of_its_condition() {
    at_event(
        "m: U32 at event, r: U32 at event",
        "if sample_tick() > 1 { acc~(m).reset_if~(r > 0) } else { 0 }",
        1,
        Some(0),
    );
}

#[test]
fn at_event_a_call_before_the_branch_is_outside_it() {
    at_event("x: U32 at sample, k: Bool at param", "let e = det~(x)\nif k { acc~(e) } else { 0 }", 1, Some(0));
}

#[test]
fn a_param_part_of_an_event_argument_needs_all_conditions_decided_at_param_to_hoist() {
    for (outer, inner, hoisted) in
        [("d != 0", "x % 2 == 0", false), ("x % 2 == 0", "d != 0", false), ("d != 4", "d != 0", true)]
    {
        let src = format!(
            "flow acc(e: U32 at event) -> U32 at sample {{ e at sample }}
flow every() -> U32 at event {{ Some(sample_tick()) }}
pub flow f(d: U32 at param, x: U32 at sample) -> U32 at sample {{
  if {outer} {{ if {inner} {{ acc~(every~() + 100 / d) }} else {{ 0 }} }} else {{ 0 }}
}}"
        );
        let fields = guarded(&src);
        let part = fields.iter().find(|h| h.3 == "100 / d");
        assert_eq!(part.map(|h| (h.1, h.2)), hoisted.then_some((B, true)), "{outer}: {fields:?}");
    }
}

#[test]
fn a_sample_argument_of_the_maker_keeps_the_branches_around_the_event() {
    for (outer, hoisted) in [("x % 2 == 0", false), ("d != 4", true)] {
        let src = format!(
            "flow acc(e: U32 at event) -> U32 at sample {{ e at sample }}
flow mk(x: U32 at sample) -> U32 at event {{ Some(x) }}
pub flow f(d: U32 at param, x: U32 at sample) -> U32 at sample {{
  if {outer} {{ acc~(mk~(if d != 0 {{ x + 100 / d }} else {{ x }})) }} else {{ 7 }}
}}"
        );
        let fields = guarded(&src);
        assert_eq!(fields.iter().any(|h| h.3 == "100 / d"), hoisted, "{outer}: {fields:?}");
    }
}

#[test]
fn at_event_the_maker_is_inside_both_branches() {
    at_event("x: U32 at sample", "if x > 1 { match x { 2 => acc~(det~(x)), _ => 0 } } else { 0 }", 2, None);
}

#[test]
fn at_event_the_maker_in_the_scrutinee_is_outside_the_arm() {
    at_event(
        "k: Bool at param, x: U32 at sample",
        "if k { match det~(x) { 1 => 0, v => acc~(v) } } else { 0 }",
        2,
        Some(1),
    );
}

/// The guards of parts by their modules and expressions.
type Seen = Vec<((usize, ExprId), super::Guards)>;

thread_local! {
    static EVENT_ARGS: std::cell::RefCell<BTreeSet<super::Cond>> = Default::default();
    /// The guards of the parts on the path of the marking ([`marked`]) and on that
    /// of the walk of the writes ([`walked`]), by the module and the part.
    static GUARDS: std::cell::RefCell<[Seen; 2]> = Default::default();
}

pub(in crate::flow) fn marked_arg(s: ClockStage, g: super::Cond) {
    if matches!(s, ClockStage::Event(_)) {
        EVENT_ARGS.with(|r| r.borrow_mut().insert(g));
    }
}

#[test]
fn an_event_argument_keeps_all_conditions_even_around_its_maker() {
    let inputs = "d: U32 at param, x: U32 at sample";
    EVENT_ARGS.with(|r| r.take());
    for (outer, inner) in [("x > 0", "d != 0"), ("d != 0", "x > 0")] {
        let body = format!("if {outer} {{ if {inner} {{ acc~(det~(x) + 100 / d) }} else {{ 0 }} }} else {{ 0 }}");
        at_event(inputs, &body, 2, None);
        assert_eq!(EVENT_ARGS.with(|r| r.take()), BTreeSet::from([super::Cond::Late]));
    }
}

/// Keeps the guards of the part `e` of the module `ast` on the path the marking takes.
pub(in crate::flow) fn marked(ast: &onsa_syntax::ast::Ast, e: ExprId, g: super::Guards) {
    GUARDS.with(|r| r.borrow_mut()[0].push(((std::ptr::from_ref(ast) as usize, e), g)));
}

/// Keeps the guards of `e`, of a part, on the path the walk of the writes takes.
pub(super) fn walked(f: &FlowInfo, ast: &onsa_syntax::ast::Ast, e: ExprId, g: super::Guards) {
    if f.node_of.get(&e).is_some_and(|&n| matches!(f.node(n).kind, crate::flow::PlanKind::Instance { .. })) {
        GUARDS.with(|r| r.borrow_mut()[1].push(((std::ptr::from_ref(ast) as usize, e), g)));
    }
}

/// The steps of the paths to the parts are one judgment (`branching::steps`): the guards of each part on the
/// path the marking takes, of the arguments it reads and the conditions it reads at `init` and `param` (R-686), are
/// those of the walk of the writes, at each stage; of an `if`, an `else if`, a chain of `if` and a
/// `match` with guards, `&&` and `||`, branches in branches, and a part in an argument of a part.
#[test]
fn the_marking_and_the_walk_of_the_writes_take_one_path_to_a_part() {
    let text = "flow acc(x: F32 at sample) -> F32 at sample {
  let y = x + prev~(^y)
  y
}
flow sc(x: F32 at sample, k: F32 at param) -> F32 at sample {
  x * k
}
flow two(x: F32 at sample, k: F32 at init) -> F32 at sample {
  x + k
}
pub flow f(x: F32 at sample, n: I32 at init, d: I32 at param, k: F32 at param, gate: Bool at sample) -> F32 at sample {
  let a = if d > 0 { sc~(x, k) } else { x }
  let b = if gate { x } else if d > 1 { sc~(x * 2.0, k) } else if n > 0 { acc~(x) } else { x }
  let c = if d > 2 { sc~(x * 3.0, k) } else if n > 1 { acc~(x * 3.0) } else { two~(x, 3.0) }
  let e = match d { 0 => x, v if v > n => sc~(x * 4.0, k), _ if gate => acc~(x * 4.0), _ => two~(x, 4.0) }
  let g = match n { 0 => sc~(x * 5.0, k), w if w > 1 => acc~(x * 5.0), _ => two~(x, 5.0) }
  let h = if gate && d > 3 { sc~(x * 6.0, k) } else if d > 2 || n > 2 { acc~(x * 6.0) } else { x }
  let i = if n > 3 { if gate { if d > 4 { sc~(x * 7.0, k) } else { x } } else { two~(x, 7.0) } } else { x }
  let j = if d > 5 { sc~(if n > 4 { acc~(x * 8.0) } else { x }, k) } else { two~(x, if n > 5 { 8.0 } else { 9.0 }) }
  a + b + c + e + g + h + i + j
}";
    GUARDS.with(|r| r.take());
    let p = crate::tests::pkg(&[("main", text)]);
    let a = crate::tests::analyze(&p);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let mine = crate::tests::own_plans(&a).find(|(id, f)| f.complete && a.def(id.flow).name == "f");
    let (f, ast) = (mine.expect("the flow").1, &p.modules[0].parsed.ast);
    assert!(!f.part_at(ast, f.output.expect("the output"), I));
    let [marked, walked] = GUARDS.with(|r| r.take());
    let of = |g: super::Guards| (g.len, g.reach, g.cut, g.top);
    let mut parts = 0;
    for &((m, e), g) in walked.iter().filter(|((m, _), _)| *m == std::ptr::from_ref(ast) as usize) {
        let here: Vec<_> = marked.iter().filter(|(k, _)| *k == (m, e)).map(|&(_, h)| of(h)).collect();
        let shown = ast.expr(e).span.text_in(text);
        assert!(!here.is_empty() && here.iter().all(|&h| h == of(g)), "{shown}: {here:?} {:?}", of(g));
        parts += 1;
    }
    assert_eq!(parts, 19);
}
