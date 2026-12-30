//! The lengths the fields of the states are below, inferred of their writes
//! in the stage's first pass and recorded (`bounds/states.rs`, W8-20 U4):
//! of a flow lowered from a source, then with a write added by hand to the
//! Core of the first pass, which the stage infers again. A field of a
//! write of no bound, given `inout`, named by an alias written through or
//! by an alt of one of a `Pick` has none; a literal of the state counts, in
//! any function; the writes of the functions of two flows count alike, and
//! the record is in both. The verifier proves the record of every write
//! of the later Core and rejects a write of no bound of a field of a
//! record or of a ring (V-26).

use onsa_diag::{FileId, Span};

use crate::bounds::{Env, tables};
use crate::ir::*;
use crate::{Rule, verify};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn stmt(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn u32_(n: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(n)))
}

fn field(s: &Expr, i: u32, ty: CTy) -> Expr {
    Expr::new(ty, sp(), ExprKind::Field { base: Box::new(s.clone()), index: i })
}

/// A counter of 8 in field 0, its last value in field 1 (`_out.prev_0`)
/// the index of `TAB`, and an input `n` of every value.
fn counter(of: &str) -> String {
    format!(
        "const TAB: [F32; 8] = [0.0; 8]\npub flow f(x: F32 at sample, n: {of} at sample) -> F32 at sample {{\n  \
         let p: {of} = (prev~(^p) +% 1) % 8\n  TAB[prev~(p){cast}] * x + {n}\n}}\n",
        cast = if of == "U32" { "" } else { " as U32" },
        n = if of == "U32" { "F32.from(n)" } else { "(n as F32)" }
    )
}

fn named<'m>(m: &'m mut Module, name: &str) -> &'m mut FnDef {
    m.fns.iter_mut().find(|f| f.name == name).unwrap_or_else(|| panic!("{name}"))
}

/// Of the function `name` of `m`: its first parameter (the state) and its
/// type, and its last (an input of every value).
fn params(m: &mut Module, name: &str) -> (Expr, Expr) {
    let f = named(m, name);
    let (s, n) = (&f.params[0], f.params.last().expect("a parameter"));
    (Expr::new(s.ty, sp(), ExprKind::Local(s.local)), Expr::new(n.ty, sp(), ExprKind::Local(n.local)))
}

/// The lengths the first `n` fields of a value of `ty` are below, of the tables of `m`.
fn belows(m: &Module, ty: CTy, n: u32) -> Vec<Option<u32>> {
    let t = tables(m);
    let env = Env::new(Parts { tys: &m.tys, types: &m.types }, &t, None, None);
    (0..n).map(|i| env.below(ty, i)).collect()
}

/// The counter of `U32` of the first pass (`first`, of a stage that infers
/// again) or of the later Core, with `add` (given `s` and `n`) at the end of
/// `tick`: the lengths of its fields 0 and 1, and what the verifier says.
fn with(first: bool, add: impl FnOnce(&mut Module, &Expr, &Expr) -> Vec<Stmt>) -> (Vec<Option<u32>>, Result<(), Rule>) {
    let mut m =
        if first { crate::tests::core_unnormalized(&counter("U32")) } else { crate::tests::core(&counter("U32")) };
    let (s, n) = params(&mut m, "t.f.__tick");
    let stmts = add(&mut m, &s, &n);
    named(&mut m, "t.f.__tick").body.as_mut().expect("a body").stmts.extend(stmts);
    // The table of what a call writes is of the body before (V-29).
    m.writes = Default::default();
    if first {
        crate::bounds::module(&mut m);
    }
    (belows(&m, s.ty, 2), verify(&m).map_err(|e| e.rule))
}

/// Of the first pass: the lengths inferred, and the verifier proves them.
fn inferred(add: impl FnOnce(&mut Module, &Expr, &Expr) -> Vec<Stmt>) -> Vec<Option<u32>> {
    let (lengths, verified) = with(true, add);
    assert_eq!(verified, Ok(()), "{lengths:?}");
    lengths
}

/// Of the later Core, of the record of [8, 8]: what the verifier says.
fn later(add: impl FnOnce(&mut Module, &Expr, &Expr) -> Vec<Stmt>) -> Result<(), Rule> {
    let (lengths, verified) = with(false, add);
    assert_eq!(lengths, [Some(8), Some(8)]);
    verified
}

fn assign(s: &Expr, i: u32, v: Expr) -> Stmt {
    stmt(StmtKind::Assign(field(s, i, v.ty).as_place().expect("a place"), v))
}

/// A function `h(inout a: ty)` of no statement, added to `m`.
fn h(m: &mut Module, mode: Mode, ty: CTy) -> FnId {
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "h".into(),
        params: vec![Param { local: LocalId(0), mode, ty }],
        ret: Types::UNIT,
        sret: false,
        rt: true,
        locals: vec![Local::value("a", ty)],
        body: Some(Block::default()),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    FnId(m.fns.len() as u32 - 1)
}

fn call(g: FnId, mode: Mode, arg: Expr) -> Stmt {
    let args = vec![Arg { mode, expr: arg }];
    stmt(StmtKind::Expr(Expr::new(Types::UNIT, sp(), ExprKind::Call { callee: Callee::Fn(g), args })))
}

/// A literal of the state `ty` of 3 in its field 0 and `w` in its field 1.
fn literal_of(m: &mut Module, ty: CTy, w: i128) -> Expr {
    let TyKind::Struct(id) = *m.tys.kind(ty) else { panic!("a state") };
    let TypeDefKind::Struct { fields } = &m.types[id.0 as usize].kind else { panic!("a struct") };
    let tys: Vec<CTy> = fields.iter().map(|f| f.1).collect();
    let value =
        |(i, t): (u32, CTy)| (i, [u32_(3), u32_(w)].get(i as usize).cloned().unwrap_or_else(|| m.leaf(t, sp())));
    let fields = (0..).zip(tys).map(value).collect();
    Expr::new(ty, sp(), ExprKind::Struct { ty: id, fields })
}

/// `p = (prev + 1) % 8` gives its field a length of 8 and that of the
/// `prev~` of it too, of `U32` and of `U8`: the index of `TAB` is proved.
#[test]
fn a_counter_of_a_state_is_below_its_modulus() {
    for (of, read) in [("U32", "TAB[known _out.prev_0]"), ("U8", "TAB[known (_out.prev_0 as U32)]")] {
        let mut m = crate::tests::core(&counter(of));
        let s = params(&mut m, "t.f.__tick").0;
        assert_eq!(belows(&m, s.ty, 4), [Some(8), Some(8), None, None], "{of}");
        let d = crate::dump::dump_item(&m, "t.f.__tick");
        assert!(d.contains(read), "{of}: {d}");
    }
}

/// One write of no bound leaves the field none; one below 8 keeps it, one
/// of 9 makes 10. Of the later Core, the verifier proves no write of the
/// field of no bound or of 9 below its record (V-26).
#[test]
fn one_write_of_no_bound_leaves_the_field_none() {
    assert_eq!(inferred(|_, s, n| vec![assign(s, 1, n.clone())]), [Some(8), None]);
    assert_eq!(inferred(|_, s, _| vec![assign(s, 1, u32_(7))]), [Some(8), Some(8)]);
    assert_eq!(inferred(|_, s, _| vec![assign(s, 1, u32_(9))]), [Some(8), Some(10)]);
    assert_eq!(inferred(|_, s, n| vec![assign(s, 0, n.clone())]), [None, Some(8)]);
    // One round: a read of another field inferred is of every value (a
    // `prev~` of a value of a slower clock, a hoisted field, is so).
    assert_eq!(inferred(|_, s, _| vec![assign(s, 0, field(s, 1, Types::U32))]), [None, Some(8)]);
    assert_eq!(later(|_, s, n| vec![assign(s, 1, n.clone())]), Err(Rule::V26));
    assert_eq!(later(|_, s, _| vec![assign(s, 1, u32_(9))]), Err(Rule::V26));
    assert_eq!(later(|_, s, _| vec![assign(s, 1, u32_(7))]), Ok(()));
}

/// R-647: a write in an empty loop contributes no value to the first pass.
#[test]
fn an_unreachable_write_does_not_raise_the_bound() {
    let writes = |m: &mut Module, s: &Expr, n: &Expr| {
        let f = named(m, "t.f.__tick");
        let local = LocalId(f.locals.len() as u32);
        f.locals.push(Local::value("i", Types::U32));
        let body = Block { stmts: vec![assign(s, 1, n.clone())], value: None };
        vec![stmt(StmtKind::ForRange { local, lo: u32_(1), hi: u32_(1), inclusive: false, body })]
    };
    assert_eq!(inferred(writes), [Some(8), Some(8)]);
    assert_eq!(later(writes), Ok(()));
}

/// A field given `inout` has none (V-26 rejects that of a length); the
/// state given whole does not end it: the callee's writes count.
#[test]
fn a_field_given_inout_has_no_length() {
    let given = |i: u32| {
        move |m: &mut Module, s: &Expr, _: &Expr| {
            let g = h(m, Mode::Inout, Types::U32);
            vec![call(g, Mode::Inout, field(s, i, Types::U32))]
        }
    };
    assert_eq!(inferred(given(1)), [Some(8), None]);
    assert_eq!(inferred(given(0)), [None, Some(8)]);
    assert_eq!(later(given(1)), Err(Rule::V26));
    let whole = |m: &mut Module, s: &Expr, _: &Expr| vec![call(h(m, Mode::Inout, s.ty), Mode::Inout, s.clone())];
    assert_eq!(inferred(whole), [Some(8), Some(8)]);
    assert_eq!(later(whole), Ok(()));
}

/// The statements of an alias `a` of the field 1 of `s` (of a `Pick` of
/// it twice of a local `c`, of `pick`), written through of `write`.
fn alias_of(write: bool, pick: bool) -> impl Fn(&mut Module, &Expr, &Expr) -> Vec<Stmt> + Copy {
    move |m: &mut Module, s: &Expr, _: &Expr| {
        let f = named(m, "t.f.__tick");
        let (a, c) = (LocalId(f.locals.len() as u32), LocalId(f.locals.len() as u32 + 1));
        f.locals.push(Local { kind: LocalKind::Alias { write }, ..Local::value("a", Types::U32) });
        f.locals.push(Local::value("c", Types::U32));
        let one = field(s, 1, Types::U32).as_place().expect("a place");
        let choice = Box::new(Expr::new(Types::U32, sp(), ExprKind::Local(c)));
        let place = match pick {
            true => Place::Pick { choice, alts: vec![one.clone(), one] },
            false => one,
        };
        let mut stmts = vec![stmt(StmtKind::Let(c, u32_(0))), stmt(StmtKind::Alias(a, place))];
        if write {
            stmts.push(stmt(StmtKind::Assign(Place::Local(a), u32_(3))));
        }
        stmts
    }
}

/// A field named by an alias written through has none, and so has one of
/// an alt of a `Pick` of one; the verifier rejects both of a field of a
/// record (V-26). An alias read only writes nothing, of a `Pick` too.
#[test]
fn a_field_named_by_an_alias_written_has_no_length() {
    for pick in [false, true] {
        assert_eq!(inferred(alias_of(true, pick)), [Some(8), None], "{pick}");
        assert_eq!(later(alias_of(true, pick)), Err(Rule::V26), "{pick}");
        assert_eq!(inferred(alias_of(false, pick)), [Some(8), Some(8)], "{pick}");
        assert_eq!(later(alias_of(false, pick)), Ok(()), "{pick}");
    }
}

/// V-26: an alias written through of the write position of a delay, below
/// the length of its ring, is rejected; one read only is not.
#[test]
fn an_alias_written_of_a_ring_is_rejected() {
    let of = |write: bool| {
        let mut m = crate::tests::core("pub flow d(x: F32 at sample) -> F32 at sample {\n  delay~(x, 3)\n}\n");
        let s = params(&mut m, "t.d.__tick").0;
        let TyKind::Struct(id) = *m.tys.kind(s.ty) else { panic!("a state") };
        let fs = &m.flows.iter().flat_map(|f| &f.states).find(|(t, _)| *t == id).expect("the state").1;
        let k = fs.iter().position(|f| f.below.is_some()).expect("a write position") as u32;
        let f = named(&mut m, "t.d.__tick");
        let a = LocalId(f.locals.len() as u32);
        let ty = match &m.types[id.0 as usize].kind {
            TypeDefKind::Struct { fields } => fields[k as usize].1,
            _ => panic!("a struct"),
        };
        let f = named(&mut m, "t.d.__tick");
        f.locals.push(Local { kind: LocalKind::Alias { write }, ..Local::value("a", ty) });
        let place = field(&s, k, ty).as_place().expect("a place");
        f.body.as_mut().expect("a body").stmts.push(stmt(StmtKind::Alias(a, place)));
        verify(&m).map_err(|e| e.rule)
    };
    assert_eq!(of(true), Err(Rule::V26));
    assert_eq!(of(false), Ok(()));
}

/// A literal of the state counts its elements, in any function (of no
/// local of the state too): one of 9 makes 10, and the verifier rejects it
/// of the later Core (V-26).
#[test]
fn a_literal_of_the_state_counts() {
    let literal = |w: i128| {
        move |m: &mut Module, s: &Expr, _: &Expr| {
            let lit = literal_of(m, s.ty, w);
            vec![stmt(StmtKind::Assign(s.as_place().expect("a place"), lit))]
        }
    };
    assert_eq!(inferred(literal(9)), [Some(8), Some(10)]);
    assert_eq!(inferred(literal(5)), [Some(8), Some(8)]);
    assert_eq!(later(literal(9)), Err(Rule::V26));
    // In a function `g` of no local and no result of a type of a state.
    let elsewhere = |w: i128| {
        move |m: &mut Module, s: &Expr, _: &Expr| {
            let lit = literal_of(m, s.ty, w);
            let taker = h(m, Mode::Borrow, s.ty);
            let mut g = m.fns[taker.0 as usize].clone();
            (g.name, g.params, g.locals) = ("g".into(), Vec::new(), Vec::new());
            g.body = Some(Block { stmts: vec![call(taker, Mode::Borrow, lit)], value: None });
            m.fns.push(g);
            Vec::new()
        }
    };
    assert_eq!(inferred(elsewhere(9)), [Some(8), Some(10)]);
    assert_eq!(later(elsewhere(9)), Err(Rule::V26));
    assert_eq!(later(elsewhere(5)), Ok(()));
}

/// The state of `f` in two flows: of the writes of the functions of both,
/// through the field of the instance (`s.k.1`), recorded in every state
/// its type is of.
#[test]
fn the_state_of_one_flow_in_two() {
    let src = format!(
        "{}pub flow a(x: F32 at sample) -> F32 at sample {{\n  f~(x, 1)\n}}\n\
         pub flow b(x: F32 at sample) -> F32 at sample {{\n  f~(x * 2.0, 2)\n}}\n",
        counter("U32")
    );
    let of = |v: Option<i128>| {
        let mut m = crate::tests::core_unnormalized(&src);
        let inner = params(&mut m, "t.f.__at_xi.__tick").0.ty;
        let s = params(&mut m, "t.b.__tick").0;
        let TyKind::Struct(id) = *m.tys.kind(s.ty) else { panic!("a state") };
        let TypeDefKind::Struct { fields } = &m.types[id.0 as usize].kind else { panic!("a struct") };
        let k = fields.iter().position(|f| f.1 == inner).expect("the instance") as u32;
        if let Some(v) = v {
            let write = assign(&field(&s, k, inner), 1, u32_(v));
            named(&mut m, "t.b.__tick").body.as_mut().expect("a body").stmts.push(write);
        }
        crate::bounds::module(&mut m);
        let TyKind::Struct(inner_id) = *m.tys.kind(inner) else { panic!("a state") };
        let records: Vec<_> = m
            .flows
            .iter()
            .flat_map(|f| &f.states)
            .filter(|(t, _)| *t == inner_id)
            .map(|(_, fs)| fs[1].inferred)
            .collect();
        assert!(!records.is_empty() && records.iter().all(|r| *r == records[0]), "{records:?}");
        belows(&m, inner, 2)
    };
    assert_eq!(of(None), [Some(8), Some(8)]);
    assert_eq!(of(Some(9)), [Some(8), Some(10)]);
}

/// V-26 proves the record of every write: of a record below a value
/// written, the verifier rejects the Core; one above it is weaker.
#[test]
fn a_record_below_a_write_is_rejected() {
    let of = |n: u32| {
        let mut m = crate::tests::core(&counter("U32"));
        let s = params(&mut m, "t.f.__tick").0;
        let TyKind::Struct(id) = *m.tys.kind(s.ty) else { panic!("a state") };
        for (_, fs) in m.flows.iter_mut().flat_map(|f| &mut f.states).filter(|(t, _)| *t == id) {
            fs[0].inferred = Some(n);
        }
        verify(&m).map_err(|e| e.rule)
    };
    assert_eq!(of(4), Err(Rule::V26));
    assert_eq!(of(100), Ok(()));
}
