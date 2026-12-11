//! The lengths the fields of the states are below, inferred of their writes
//! (`bounds/states.rs`, W8-20 U4): of a flow lowered from a source, then
//! with a write added by hand. A field of a write of no bound, given
//! `inout`, named by an alias written through or by an alt of a `Pick` has
//! none; a literal of the state counts; the writes of the functions of two
//! flows count alike; the verifier proves an index of one again (V-25) and
//! a write it does not count below it (V-26); the stage's first pass infers
//! no less than the later Core.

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
        n = if of == "U32" { "F32.round_from(n)" } else { "(n as F32)" }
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

/// The counter of `U32` with `add` (given `s` and `n`) at the end of `tick`:
/// the lengths of its fields 0 and 1, and what the verifier says.
fn with(add: impl FnOnce(&mut Module, &Expr, &Expr) -> Vec<Stmt>) -> (Vec<Option<u32>>, Result<(), Rule>) {
    let mut m = crate::tests::core(&counter("U32"));
    let (s, n) = params(&mut m, "t.f.__tick");
    let stmts = add(&mut m, &s, &n);
    named(&mut m, "t.f.__tick").body.as_mut().expect("a body").stmts.extend(stmts);
    // The table of what a call writes is of the body before (V-29).
    m.writes = Default::default();
    (belows(&m, s.ty, 2), verify(&m).map_err(|e| e.rule))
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

/// One write of no bound leaves the field none, and the verifier does not
/// prove the index again (V-25); one below 8 keeps it, one of 9 makes 10.
#[test]
fn one_write_of_no_bound_leaves_the_field_none() {
    assert_eq!(with(|_, s, n| vec![assign(s, 1, n.clone())]), (vec![Some(8), None], Err(Rule::V25)));
    assert_eq!(with(|_, s, _| vec![assign(s, 1, u32_(7))]), (vec![Some(8), Some(8)], Ok(())));
    assert_eq!(with(|_, s, _| vec![assign(s, 1, u32_(9))]), (vec![Some(8), Some(10)], Err(Rule::V25)));
    // Of the field 0, the index stays proved.
    assert_eq!(with(|_, s, n| vec![assign(s, 0, n.clone())]), (vec![None, Some(8)], Ok(())));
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
    assert_eq!(with(given(1)), (vec![Some(8), None], Err(Rule::V25)));
    assert_eq!(with(given(0)), (vec![None, Some(8)], Ok(())));
    let whole = |m: &mut Module, s: &Expr, _: &Expr| vec![call(h(m, Mode::Inout, s.ty), Mode::Inout, s.clone())];
    assert_eq!(with(whole), (vec![Some(8), Some(8)], Ok(())));
}

/// A field named by an alias written through has none, and so has one of
/// an alt of a `Pick`, of an alias read only too.
#[test]
fn a_field_named_by_an_alias_written_or_a_pick_has_no_length() {
    let alias = |write: bool, pick: bool| {
        move |m: &mut Module, s: &Expr, n: &Expr| {
            let f = named(m, "t.f.__tick");
            let a = LocalId(f.locals.len() as u32);
            f.locals.push(Local { name: "a".into(), ty: Types::U32, kind: LocalKind::Alias { write } });
            let one = field(s, 1, Types::U32).as_place().expect("a place");
            let place = match pick {
                true => Place::Pick { choice: Box::new(n.clone()), alts: vec![one.clone(), one] },
                false => one,
            };
            let mut stmts = vec![stmt(StmtKind::Alias(a, place))];
            if write {
                stmts.push(stmt(StmtKind::Assign(Place::Local(a), u32_(3))));
            }
            stmts
        }
    };
    assert_eq!(with(alias(true, false)).0, [Some(8), None]);
    assert_eq!(with(alias(false, true)).0, [Some(8), None]);
    // A read alias of no `Pick` writes nothing.
    assert_eq!(with(alias(false, false)), (vec![Some(8), Some(8)], Ok(())));
}

/// A literal of the state counts its elements: one of 9 makes 10.
#[test]
fn a_literal_of_the_state_counts() {
    let literal = |w: i128| {
        move |m: &mut Module, s: &Expr, _: &Expr| {
            let lit = literal_of(m, s.ty, w);
            vec![stmt(StmtKind::Assign(s.as_place().expect("a place"), lit))]
        }
    };
    assert_eq!(with(literal(9)), (vec![Some(8), Some(10)], Err(Rule::V25)));
    assert_eq!(with(literal(5)), (vec![Some(8), Some(8)], Ok(())));
}

/// The state of `f` in two flows: of the writes of the functions of both,
/// through the field of the instance (`s.k.1`).
#[test]
fn the_state_of_one_flow_in_two() {
    let src = format!(
        "{}pub flow a(x: F32 at sample) -> F32 at sample {{\n  f~(x, 1)\n}}\n\
         pub flow b(x: F32 at sample) -> F32 at sample {{\n  f~(x * 2.0, 2)\n}}\n",
        counter("U32")
    );
    let of = |v: Option<i128>| {
        let mut m = crate::tests::core(&src);
        let inner = params(&mut m, "t.f.__tick").0.ty;
        let s = params(&mut m, "t.b.__tick").0;
        let TyKind::Struct(id) = *m.tys.kind(s.ty) else { panic!("a state") };
        let TypeDefKind::Struct { fields } = &m.types[id.0 as usize].kind else { panic!("a struct") };
        let k = fields.iter().position(|f| f.1 == inner).expect("the instance") as u32;
        if let Some(v) = v {
            let write = assign(&field(&s, k, inner), 1, u32_(v));
            named(&mut m, "t.b.__tick").body.as_mut().expect("a body").stmts.push(write);
        }
        belows(&m, inner, 2)
    };
    assert_eq!(of(None), [Some(8), Some(8)]);
    assert_eq!(of(Some(9)), [Some(8), Some(10)]);
}

/// V-26: a literal of the state in a function of no local and no result
/// of a type of a state, which the inference does not walk, is proved
/// below the length of the others.
#[test]
fn a_literal_the_inference_does_not_walk_is_proved_below() {
    let literal = |w: i128| {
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
    assert_eq!(with(literal(9)), (vec![Some(8), Some(8)], Err(Rule::V26)));
    assert_eq!(with(literal(5)), (vec![Some(8), Some(8)], Ok(())));
}

/// Monotone: of each flow, the first pass (of the Core before the normal
/// form) infers a length of each field the later Core infers one of, and
/// no less.
#[test]
fn the_later_core_infers_no_more() {
    let sources = [
        counter("U32"),
        counter("U8"),
        "const TAB: [F32; 64] = [0.0; 64]\npub flow c(sel: U32 at block, i: U32 at sample) -> F32 at sample {\n  \
         let base = sel & 31\n  TAB[base + (i & 7)]\n}\n"
            .into(),
        "pub flow t(x: F32 at sample) -> [F32; 3] at sample {\n  let a = par~ i in 2 ..< 5 { delay~(x, 3) }\n  \
         par i in 2 ..< 5 { a[i - 2] }\n}\n"
            .into(),
    ];
    for src in &sources {
        let lengths = |mut m: Module| {
            let states: Vec<(TypeId, u32)> =
                m.flows.iter().flat_map(|f| &f.states).map(|(t, fs)| (*t, fs.len() as u32)).collect();
            let tys: Vec<(CTy, u32)> = states.iter().map(|(t, n)| (m.tys.intern(TyKind::Struct(*t)), *n)).collect();
            tys.iter().flat_map(|(ty, n)| belows(&m, *ty, *n)).collect::<Vec<_>>()
        };
        let (first, later) = (lengths(crate::tests::core_unnormalized(src)), lengths(crate::tests::core(src)));
        assert!(first.iter().any(Option::is_some), "{src}");
        for (a, b) in first.iter().zip(&later) {
            assert!(a.is_none() || b.is_some_and(|b| Some(b) <= *a), "{src}: {first:?} {later:?}");
        }
    }
}
