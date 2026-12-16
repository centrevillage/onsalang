//! V-17 (R-92, W8-07): what `init` writes of its state. Each rule broken
//! alone in the Core of a flow is rejected; a field written later (`_ran`,
//! one hoisted under conditions) may be left, one written twice is no error. `init` and `reset` write the flags of each node alike.

use crate::ir::*;
use crate::lower::flow::FlowMeta;
use crate::{Rule, verify};
use onsa_sema::flow::FieldInit;

const SRC: &str = "pub flow f(x: F32 at sample, c: Bool at sample, o: Option[I32] at init) -> F32 at sample {
  let p = prev~(x + 1.0).when~(c)
  let m = match o {
    Some(v) => x * F32.round_from(100 / (v - 1)),
    None => x,
  }
  let r = par~ i in 1 ..< 3 { prev~(x + F32.round_from(i)).when~(c) }
  let q = delay~(x, 2)
  p + m + r[0] + q
}
pub flow slow(l: F32 at (sample / 4), b: Bool at block) -> F32 at sample {
  prev~(l).reset_if~(b at (sample / 16)).when~(l > 0.0) at sample
}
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
";

fn meta<'m>(m: &'m Module, flow: &str) -> &'m FlowMeta {
    m.flows.iter().find(|f| f.name == format!("t.{flow}")).expect("the flow")
}

/// The statements of the body of `init` of `flow` in `m`.
fn init_stmts<'m>(m: &'m mut Module, flow: &str) -> &'m mut Vec<Stmt> {
    let f = meta(m, flow).fns.init;
    &mut m.fns[f.0 as usize].body.as_mut().expect("a body").stmts
}

/// The index in `stmts` of the assignment of the field named `name` of the state.
fn write_of(m: &Module, flow: &str, name: &str) -> usize {
    let fl = meta(m, flow);
    let TypeDefKind::Struct { fields } = &m.types[fl.fns.state.0 as usize].kind else { panic!("the state") };
    let k = fields.iter().position(|f| f.0 == name).expect("the field") as u32;
    let stmts = &m.fns[fl.fns.init.0 as usize].body.as_ref().expect("a body").stmts;
    let written = |s: &Stmt| matches!(&s.kind, StmtKind::Assign(Place::Field(b, j), _) if *j == k && matches!(**b, Place::Local(_)));
    stmts.iter().position(written).expect("the write")
}

/// `m` is rejected by V-17 with `message`.
fn rejected(m: &Module, message: &str) {
    let err = verify(m).expect_err(message);
    assert!(err.rule == Rule::V17 && err.message.contains(message), "{err}");
}

/// The first loop of the replicas at the top of `init` of `f`.
fn replica_loop(m: &mut Module) -> &mut StmtKind {
    let stmts = init_stmts(m, "f");
    &mut stmts.iter_mut().find(|s| matches!(s.kind, StmtKind::ForRange { .. })).expect("a loop").kind
}

/// A field `Set` is written at the top of the body of `init`: not left, nor
/// written only under an `if` or in a `while`.
#[test]
fn a_field_set_and_not_written_at_the_top_of_init_is_rejected() {
    let m = crate::tests::core(SRC);
    let k = write_of(&m, "f", "_poisoned");
    let field = format!(
        "`s.{}`",
        match &init_stmts(&mut m.clone(), "f")[k].kind {
            StmtKind::Assign(Place::Field(_, j), _) => *j,
            _ => unreachable!(),
        }
    );
    let mut left = m.clone();
    init_stmts(&mut left, "f").remove(k);
    rejected(&left, &field);
    let block = |s: Stmt| Block { stmts: vec![s], value: None };
    let cond = |b: bool| Expr::new(Types::BOOL, m.fns[0].span, ExprKind::Lit(Lit::Bool(b)));
    for in_while in [false, true] {
        let mut under = m.clone();
        let stmts = init_stmts(&mut under, "f");
        let s = block(stmts[k].clone());
        stmts[k].kind =
            if in_while { StmtKind::While(cond(false), s) } else { StmtKind::If(cond(true), s, Block::default()) };
        rejected(&under, &field);
    }
}

/// The fields of the replicas are written in a loop over all of them, each
/// index of `i -% 1` of a loop from 1: not of one fewer, nor at the index 0.
#[test]
fn a_loop_of_the_replicas_of_init_covers_them_all() {
    let m = crate::tests::core(SRC);
    let mut short = m.clone();
    let StmtKind::ForRange { lo, hi, .. } = replica_loop(&mut short) else { unreachable!() };
    assert!(matches!(lo.kind, ExprKind::Lit(Lit::Int(1))) && matches!(hi.kind, ExprKind::Lit(Lit::Int(3))));
    hi.kind = ExprKind::Lit(Lit::Int(2));
    rejected(&short, "[*]");
    let mut first = m.clone();
    let StmtKind::ForRange { body, .. } = replica_loop(&mut first) else { unreachable!() };
    for s in &mut body.stmts {
        if let StmtKind::Assign(p, _) = &mut s.kind {
            zero_index(p);
        }
    }
    rejected(&first, "[*]");
}

/// The first index of `p` the literal 0.
fn zero_index(p: &mut Place) {
    match p {
        Place::Index(_, i, ..) => i.kind = ExprKind::Lit(Lit::Int(0)),
        Place::Field(b, _) | Place::Payload(b, ..) => zero_index(b),
        Place::Local(_) | Place::Pick { .. } => {}
    }
}

/// The record of a state is of the fields of its type, that of a write
/// position below a length `Set`.
#[test]
fn a_record_of_the_state_matches_its_type() {
    let m = crate::tests::core(SRC);
    let mut fewer = m.clone();
    let fl = fewer.flows.iter_mut().find(|f| f.name == "t.f").expect("the flow");
    fl.states[0].1.pop();
    rejected(&fewer, "fields of the type of");
    let mut below = m.clone();
    let fl = below.flows.iter_mut().find(|f| f.name == "t.f").expect("the flow");
    let w = fl.states.iter_mut().flat_map(|s| s.1.iter_mut()).find(|x| x.below.is_some()).expect("a write position");
    w.init = FieldInit::Later;
    rejected(&below, "below a length is not `Set`");
}

/// The fields of the state of `flow` its record says `Later`.
fn later<'m>(m: &'m Module, flow: &str) -> Vec<&'m str> {
    let fl = meta(m, flow);
    let TypeDefKind::Struct { fields } = &m.types[fl.fns.state.0 as usize].kind else { panic!("the state") };
    let record = &fl.states.iter().find(|s| s.0 == fl.fns.state).expect("the record of the state").1;
    fields.iter().zip(record).filter(|(_, x)| x.init == FieldInit::Later).map(|(f, _)| &f.0[..]).collect()
}

/// `Later` fields may be left (`_ran`, one hoisted to `init` under the arm
/// of a `match`, or of a `match~` in its guard) and a field written twice is
/// no error.
#[test]
fn a_field_written_later_may_be_left_and_one_written_twice_is_no_error() {
    let mut m = crate::tests::core(SRC);
    assert_eq!(later(&m, "f"), ["p._ran", "m._hoist_0"]);
    assert_eq!(later(&m, "fa"), ["_out._hoist_0"]);
    let init = crate::dump::dump_item(&m, "t.fa.init");
    assert!(init.contains("if (__arm == 2:U32) {"), "{init}");
    let k = write_of(&m, "f", "_poisoned");
    let stmts = init_stmts(&mut m, "f");
    stmts.insert(k, stmts[k].clone());
    assert!(verify(&m).is_ok());
}

/// `init` and `reset` write the flags of a node alike (`node_flags`): the
/// condition and the count of a guard, not `_ran`.
#[test]
fn init_and_reset_write_the_flags_of_a_node() {
    let m = crate::tests::core(SRC);
    for f in ["init", "reset"] {
        let text = crate::dump::dump_item(&m, &format!("t.slow.{f}"));
        // `_on_0` and `_tick_0` are the fields 3 and 4, `_ran` the 6.
        assert!(text.contains("s.3 = false\n") && text.contains("s.4 = 0:U32\n"), "{text}");
        assert!(!text.contains("s.6 ="), "{text}");
    }
}

/// The value of the `init` of a delay is named once, read more than once
/// (W8-03). A written literal reads a shared constant directly.
#[test]
fn the_init_of_a_delay_is_named_but_a_literal() {
    let m = crate::tests::core(
        "pub flow g(x: F32 at sample, n: I32 at init) -> F32 at sample {
  prev~(x, F32.round_from(n * 2)) + prev~(x, -1.5) + delay~(x, 2)
}",
    );
    let init = crate::dump::dump_item(&m, "t.g.init");
    assert_eq!(init.matches(".init: F32 = ").count(), 1, "{init}");
    assert!(init.contains(" = round.I32.F32(") && init.contains(" = const t.g.__k0\n"), "{init}");
    assert!(crate::dump::dump_item(&m, "t.g.__k0").contains(" = -1.5:F32\n"));
    assert!(init.contains(" = [0.0:F32; 2]\n"), "{init}");
}
