//! What each stage reads of the plan (§11.3, §11.4, S-05): the `let`s of a
//! stage, the shared constants and what it reads from the state.

use crate::Analysis;
use crate::body::LocalId;
use crate::clock::ClockStage;
use crate::flow::{FieldOf, FlowInfo, Kept};
use crate::tests::check;

const SRC: &str = "pub flow f(x: F32 at sample, k: F32 at param, t: F32 at init) -> F32 at sample {
  let c = 2.0
  let d = 3.0
  let w = k * c / sample_rate()
  let u = t * d
  let y = x * w * u * c
  y
}
";

fn flow(a: &Analysis) -> &FlowInfo {
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let f = &a.flows.plans[&crate::tests::own_def(a, "f")];
    assert!(f.complete);
    f
}

fn local(f: &FlowInfo, name: &str) -> LocalId {
    LocalId(f.body.locals.iter().position(|l| l.name == name).unwrap_or_else(|| panic!("no local {name}")) as u32)
}

fn names<'a>(ls: impl Iterator<Item = &'a crate::flow::FlowLet>) -> Vec<&'a str> {
    ls.map(|l| l.name.as_deref().unwrap_or("_")).collect()
}

/// The `let`s of each stage in their order, and the one table of constants.
#[test]
fn a_stage_has_its_lets_and_the_flow_has_its_constants() {
    let a = check(SRC);
    let f = flow(&a);
    assert_eq!(names(f.lets_at(ClockStage::Init)), ["u"]);
    assert_eq!(names(f.lets_at(ClockStage::Param)), ["w"]);
    assert_eq!(names(f.lets_at(ClockStage::SAMPLE)), ["y"]);
    assert_eq!(names(f.konsts.iter().map(|k| &f.lets[k.binding.unwrap()])), ["c", "d"]);
}

/// A stage reads from the state what the state keeps and is of another
/// stage: `w` and `u` at `sample`, not at their own; `sample_rate()` at all
/// but `init`; never what the state does not keep (`x`, `c`).
#[test]
fn a_stage_reads_from_the_state_what_another_stage_made() {
    let a = check(SRC);
    let f = flow(&a);
    let at = |n: &str, s: ClockStage| f.from_state(Kept::Local(local(f, n)), s);
    assert!(at("w", ClockStage::SAMPLE) && !at("w", ClockStage::Param));
    assert!(at("u", ClockStage::SAMPLE) && !at("u", ClockStage::Init));
    assert!(!at("x", ClockStage::SAMPLE) && !at("c", ClockStage::SAMPLE) && !at("k", ClockStage::SAMPLE));
    assert!(f.from_state(Kept::SampleRate, ClockStage::Param) && !f.from_state(Kept::SampleRate, ClockStage::Init));
    assert_eq!(f.kept_field(local(f, "w")), Some(FieldOf::Let(local(f, "w"))));
    assert_eq!(f.kept_field(local(f, "x")), None);
    assert_eq!(f.own_stage(local(f, "k")), Some(ClockStage::Param));
    assert_eq!(f.own_stage(local(f, "c")), None);
}

/// What `init` writes of each kind of field (`FlowInfo::init_by`, V-17):
/// `Later` the inputs, `let`s and hoisted fields of `param`, a field hoisted
/// to `init` and written under conditions, `_ran`; all others `Set`, of the
/// replica of a `par` too, one hoisted to an event and written by arms.
#[test]
fn init_sets_each_field_but_those_written_later() {
    use crate::flow::{FieldInit, PlanKind};
    let src = "flow gen(x: U32 at sample) -> U32 at event {
  Some(x)
}
flow thru(x: F32 at sample) -> F32 at sample { x }
pub flow f(x: F32 at sample, k: F32 at param, a: I32 at init, o: Option[I32] at init, c: Bool at sample) -> F32 at sample {
  let w = k * 2.0
  let u = F32.from(a) * sample_rate()
  let p = prev~(x + 1.0).when~(c)
  let g = if a != 0 { x * F32.from(100 / (a - 1)) } else { x }
  let m = match o {
    Some(v) => x * F32.from(100 / (v - 1)),
    None => x,
  }
  let r = par i in 1 ..< 3 { prev~(x + F32.from(i), u).when~(c) }
  p + w + u + g + m + r[0] + x * (k * 3.0) + sample_rate()
}
pub flow late(x: U32 at sample) -> U32 at sample {
  let e = prev~(^d)
  let q = delay~(x, 2).reset_if~(e >= 5)
  let d = gen~(x)
  q
}
pub flow slow(l: F32 at (sample / 4), b: Bool at param) -> F32 at sample {
  prev~(l).reset_if~(b at (sample / 16)).when~(l > 0.0) at sample
}
pub flow chained(x: F32 at sample) -> F32 at sample { thru~(x).up~(2).down~(2) }
flow acc(x: F32 at sample) -> F32 at sample {
  let y = x + prev~(^y)
  y
}
pub flow fa(x: F32 at sample, n: U32 at init) -> F32 at sample {
  match~ n {
    b2 if b2 < 2 && x > 0.0 => acc~(x),
    _ => 0.5,
  }
}
pub struct P { vel: F32 }
pub flow arm(x: F32 at sample, o: Option[P] at init) -> F32 at sample {
  match o {
    Some(q) => x + q.vel,
    None => x,
  }
}
pub enum V { A, B(P) }
impl Default for V {
  rt fn default() -> V {
    V.A
  }
}
pub flow bare(v: V at event, x: F32 at sample) -> F32 at sample {
  match v {
    V.B(q) => x + q.vel,
    V.A => x,
  }
}
pub flow nest(x: F32 at sample, a: Bool at init) -> F32 at sample {
  acc~(if a { acc~(x) } else { x })
}
";
    let a = check(src);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let ast = &crate::tests::module(src).parsed.ast;
    let later = |flow: &str| {
        let f = a.plan(crate::FlowId::decl(crate::tests::def(&a, flow))).unwrap();
        let reps =
            f.nodes.iter().filter_map(|n| if let PlanKind::Par { fields, .. } = &n.kind { Some(fields) } else { None });
        let all = f.fields.iter().chain(reps.flatten());
        let mut out: Vec<(&str, bool)> =
            all.map(|x| (x.name.as_str(), f.init_by(ast, x.of) == FieldInit::Later)).collect();
        out.sort();
        out
    };
    let want = |set: &[&'static str], later: &[&'static str]| {
        let mut w: Vec<(&str, bool)> =
            set.iter().map(|&n| (n, false)).chain(later.iter().map(|&n| (n, true))).collect();
        w.sort();
        w
    };
    let fixed = ["_poisoned", "_initialized"];
    let f_set = ["_sample_rate", "o", "u", "p", "p.held", "r", "g._hoist_0", "prev_0", "prev_0.init", "prev_0.held"];
    let f_later = ["w", "p._ran", "g._hoist_1", "m._hoist_0", "_out._hoist_0", "prev_0._ran"];
    assert_eq!(later("f"), want(&[&f_set[..], &fixed, &["_hoist_0"]].concat(), &f_later));
    let late_set = ["e.prev_0", "q.buf", "q.w", "q._open", "q._back_0", "d.gen_0"];
    assert_eq!(later("late"), want(&[&late_set[..], &fixed].concat(), &[]));
    let slow_set =
        ["_tick", "_out.prev_0", "_out.prev_0._on_0", "_out.prev_0._tick_0", "_out.prev_0.held", "_out._hoist_0"];
    assert_eq!(later("slow"), want(&[&slow_set[..], &fixed].concat(), &["b", "_out.prev_0._ran"]));
    let chained = ["_tick", "_out.thru_0", "_out.thru_0._gather_1_0", "_out.thru_0._deal_1"];
    assert_eq!(later("chained"), want(&[&chained[..], &fixed].concat(), &[]));
    // Under the conditions of `init` (of an `if`, a `match`, the guard of a
    // `match~` under its arm); of arms only a tick or an event (`Choose::place`).
    assert_eq!(later("fa"), want(&[&["n", "_out.acc_0"][..], &fixed].concat(), &["_out._hoist_0"]));
    assert_eq!(later("arm"), want(&[&["o"][..], &fixed].concat(), &["_out._hoist_0"]));
    assert_eq!(later("bare"), want(&[&["v", "_out._hoist_0"][..], &fixed].concat(), &[]));
    // The state of a part whose `init` runs under a condition, not of one around it (§11.5).
    assert_eq!(later("nest"), want(&[&["a", "_out.acc_0"][..], &fixed].concat(), &["_out.acc_1"]));
}
