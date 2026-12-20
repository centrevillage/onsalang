//! W8-06 U6: the place of a binding of a choice, `Place::Pick`, in a Core
//! made by hand (no lowering makes one yet, U7): V-35, each rule broken
//! alone, and the forms it accepts (a nested `Pick`, an alt at an index of
//! a local); V-11, a `Move` of one requires each alt and leaves its root
//! opaque; V-21, an alias of one names the union of its alts; its walk,
//! its paths, its effects, its dump, and the stage of the bounds.

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::paths::{Path, Step};
use crate::verify::{Form, verify_form};
use crate::walk::{Child, PlaceRole, place_children};
use crate::{Rule, VerifyError};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn n(v: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(v)))
}

/// The locals of `f(k: U32) -> U32`.
const K: u32 = 0;
const C: u32 = 1;
const D: u32 = 2;
const P: u32 = 3;
const A: u32 = 4;
const B: u32 = 5;
const E: u32 = 6;
const Z: u32 = 7;
const Y: u32 = 8;
const V: u32 = 9;
const I: u32 = 10;
const T: u32 = 11;

/// The types of [`module`]: `(U32, U32, U32)`, `Buf[F32]`, `(Buf[F32],
/// Buf[F32])`, `[U32; 3]`, `(U32, U32)`, `((U32, U32), (U32, U32))`.
struct Tys {
    p: CTy,
    buf: CTy,
    z: CTy,
    v: CTy,
    t: CTy,
}

fn tys(t: &mut Types) -> Tys {
    let pair = t.intern(TyKind::Tuple(Box::new([Types::U32, Types::U32])));
    Tys {
        p: t.intern(TyKind::Tuple(Box::new([Types::U32; 3]))),
        buf: t.intern(TyKind::Buf(Types::float(FloatKind::F32))),
        z: {
            let b = t.intern(TyKind::Buf(Types::float(FloatKind::F32)));
            t.intern(TyKind::Tuple(Box::new([b, b])))
        },
        v: t.intern(TyKind::Array(Types::U32, 3)),
        t: t.intern(TyKind::Tuple(Box::new([pair, pair]))),
    }
}

fn ty_of(l: u32, y: &Tys) -> CTy {
    match l {
        P => y.p,
        Z => y.z,
        Y => y.buf,
        V => y.v,
        T => y.t,
        _ => Types::U32,
    }
}

fn local(l: u32) -> Expr {
    let mut t = Types::default();
    Expr::new(ty_of(l, &tys(&mut t)), sp(), ExprKind::Local(LocalId(l)))
}

fn at(l: u32) -> Place {
    Place::Local(LocalId(l))
}

fn fld(p: Place, i: u32) -> Place {
    Place::Field(Box::new(p), i)
}

fn idx(p: Place, i: Expr) -> Place {
    Place::Index(Box::new(p), Box::new(i), sp(), Bounds::Checked)
}

/// `pick(c; alts)` of the choice `c`.
fn pick(c: u32, alts: Vec<Place>) -> Place {
    Place::Pick { choice: Box::new(local(c)), alts }
}

fn let_(l: u32, e: Expr) -> Stmt {
    st(StmtKind::Let(LocalId(l), e))
}

/// `let c = k; let d = k; let p = (1, 2, 3); let v = [1, 2, 3]; let i = k`.
fn head() -> Vec<Stmt> {
    let mut t = Types::default();
    let y = tys(&mut t);
    let tuple = Expr::new(y.p, sp(), ExprKind::Tuple(vec![n(1), n(2), n(3)]));
    let array = Expr::new(y.v, sp(), ExprKind::Array(vec![n(1), n(2), n(3)]));
    vec![let_(C, local(K)), let_(D, local(K)), let_(P, tuple), let_(V, array), let_(I, local(K))]
}

/// `let z = (buf.zeroed(1), buf.zeroed(2))`.
fn bufs() -> Stmt {
    let mut t = Types::default();
    let y = tys(&mut t);
    let zeroed = |len| {
        let args = vec![Arg { mode: Mode::Borrow, expr: n(len) }];
        Expr::new(y.buf, sp(), ExprKind::Prim { prim: crate::prim::Prim::BufZeroed, args })
    };
    let_(Z, Expr::new(y.z, sp(), ExprKind::Tuple(vec![zeroed(1), zeroed(2)])))
}

fn drop_(p: Place) -> Stmt {
    st(StmtKind::Drop { place: p, when: DropWhen::Sure, via: None })
}

/// `if c == 0 { then } else { else_ }`.
fn if_c(then: Vec<Stmt>, else_: Vec<Stmt>) -> Stmt {
    let cmp = ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(local(C)), rhs: Box::new(n(0)) };
    let blk = |stmts| Block { stmts, value: None };
    st(StmtKind::If(Expr::new(Types::BOOL, sp(), cmp), blk(then), blk(else_)))
}

/// The module of `f(k: U32) -> U32 { stmts; 0 }`, its locals of [`K`] on.
fn module(stmts: Vec<Stmt>) -> Module {
    let mut tys_ = Types::default();
    let y = tys(&mut tys_);
    let names = ["k", "c", "d", "p", "a", "b", "e", "z", "y", "v", "i", "t"];
    let locals = names.iter().enumerate().map(|(l, name)| {
        let kind = if matches!(l as u32, A | B) { LocalKind::Alias { write: false } } else { LocalKind::Value };
        Local { name: (*name).into(), ty: ty_of(l as u32, &y), kind }
    });
    let f = FnDef {
        env: 0,
        wrapper: false,
        name: "f".into(),
        params: vec![Param { local: LocalId(K), mode: Mode::Borrow, ty: Types::U32 }],
        ret: Types::U32,
        sret: false,
        rt: false,
        locals: locals.collect(),
        body: Some(Block { stmts, value: Some(Box::new(n(0))) }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    };
    let mut m = Module { tys: tys_, fns: vec![f], ..Module::default() };
    m.fill_all_facts();
    m
}

fn body(more: Vec<Stmt>) -> Module {
    module([head(), more].concat())
}

fn accepted(m: &Module) {
    if let Err(e) = verify_form(m, Form::Lowered) {
        panic!("rejected: {e}");
    }
}

fn rejected(m: &Module, rule: Rule, message: &str) -> VerifyError {
    let err = verify_form(m, Form::Lowered).expect_err(message);
    assert!(err.message.contains(message) && err.rule == rule, "{rule} {message}: {err}");
    err
}

fn alias(a: u32, p: Place) -> Stmt {
    st(StmtKind::Alias(LocalId(a), p))
}

fn read(l: u32) -> Stmt {
    let_(E, local(l))
}

/// The two forms V-35 accepts: a `Pick` of a `Pick` and of an alt at an
/// index of a local, at an `Alias` read after; and of a `Move` and a
/// `Drop` (of V-11 below).
#[test]
fn a_nested_pick_and_an_alt_at_an_index_of_a_local_are_accepted() {
    accepted(&body(vec![alias(A, pick(C, vec![pick(D, vec![fld(at(P), 0), fld(at(P), 1)]), fld(at(P), 2)])), read(A)]));
    accepted(&body(vec![alias(A, pick(C, vec![idx(at(V), local(I)), idx(at(V), n(0))])), read(A)]));
}

/// V-35, each rule broken alone.
#[test]
fn v35_rejects_each_rule_broken_alone() {
    let p01 = || pick(C, vec![fld(at(P), 0), fld(at(P), 1)]);
    let under = fld(pick(C, vec![fld(at(T), 0), fld(at(T), 1)]), 0);
    rejected(&body(vec![alias(A, under), read(A)]), Rule::V35, "a `Pick` under a step");
    let assign = st(StmtKind::Assign(p01(), n(5)));
    rejected(&body(vec![assign]), Rule::V35, "not of an `Alias`, a `Move`, a `Dup` or a `Drop`");
    rejected(&body(vec![alias(A, pick(C, vec![fld(at(P), 0)])), read(A)]), Rule::V35, "fewer than two alts");
    let lit = Place::Pick { choice: Box::new(n(0)), alts: vec![fld(at(P), 0), fld(at(P), 1)] };
    rejected(&body(vec![alias(A, lit), read(A)]), Rule::V35, "the choice of a `Pick` not a local");
    let of = |c| alias(A, pick(c, vec![fld(at(P), 0), fld(at(P), 1)]));
    rejected(&body(vec![of(K), read(A)]), Rule::V35, "not a local of a `U32` value");
    rejected(&body(vec![of(P), read(A)]), Rule::V35, "not a local of a `U32` value");
    let roots = pick(C, vec![fld(at(P), 0), fld(fld(at(T), 0), 0)]);
    rejected(&body(vec![alias(A, roots), read(A)]), Rule::V35, "of different roots or types");
    let types = pick(C, vec![fld(fld(at(T), 0), 0), fld(at(T), 1)]);
    rejected(&body(vec![alias(A, types), read(A)]), Rule::V35, "of different roots or types");
    let sum = Expr::new(
        Types::U32,
        sp(),
        ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Wrap, lhs: Box::new(local(I)), rhs: Box::new(n(1)) },
    );
    let index = pick(C, vec![idx(at(V), sum), idx(at(V), n(0))]);
    rejected(&body(vec![alias(A, index), read(A)]), Rule::V35, "neither steady nor a local");
    let written = st(StmtKind::Assign(at(C), n(1)));
    rejected(&body(vec![of(C), written, read(A)]), Rule::V35, "the choice of a `Pick` written past it");
    // Written before it, by its choosing statements: accepted.
    accepted(&body(vec![st(StmtKind::Assign(at(C), n(1))), of(C), read(A)]));
}

/// W8-06 U7b (decided 4): V-35 lets a `Pick` be the place of a `Dup` (of
/// an owned binding of a Dup value, `expr::take`; no lowering makes one
/// yet: a Shared type is E0200): what rejects a `dup` of a `Buf` is V-12.
#[test]
fn a_dup_of_a_pick_is_no_break_of_v35() {
    let mut t = Types::default();
    let buf = tys(&mut t).buf;
    let dup = let_(Y, Expr::new(buf, sp(), ExprKind::Dup(pick(C, vec![fld(at(Z), 0), fld(at(Z), 1)]))));
    rejected(&body(vec![bufs(), dup, drop_(at(Y)), drop_(at(Z))]), Rule::V12, "of no `RefCount` type");
}

/// V-21: an alias of a `Pick` names each of its alts: a write of either,
/// not through it, loses it; one of another field does not.
#[test]
fn v21_an_alias_of_a_pick_names_the_union_of_its_alts() {
    let named = || alias(A, pick(C, vec![fld(at(P), 0), fld(at(P), 1)]));
    let write = |i| st(StmtKind::Assign(fld(at(P), i), n(5)));
    accepted(&body(vec![named(), write(2), read(A)]));
    for i in [0, 1] {
        rejected(&body(vec![named(), write(i), read(A)]), Rule::V21, "used after a place it names was written");
    }
    // Through a nested one, the inner alts too.
    let nested = alias(B, pick(C, vec![pick(D, vec![fld(at(P), 0), fld(at(P), 2)]), fld(at(P), 1)]));
    rejected(&body(vec![nested, write(2), read(B)]), Rule::V21, "used after a place it names was written");
}

/// V-11: a `Move` of a `Pick` of an owned root requires each alt live, and
/// leaves the root opaque: the flat `Drop`s of the parts not named, under
/// the choice, then pass, and the end of the function sees no leak.
#[test]
fn v11_a_move_of_a_pick_requires_each_alt_and_leaves_its_root_opaque() {
    let mv = || {
        let mut t = Types::default();
        let buf = tys(&mut t).buf;
        let_(Y, Expr::new(buf, sp(), ExprKind::Move(pick(C, vec![fld(at(Z), 0), fld(at(Z), 1)]))))
    };
    let rest = || vec![if_c(vec![drop_(fld(at(Z), 1))], vec![drop_(fld(at(Z), 0))]), drop_(at(Y))];
    accepted(&body([vec![bufs(), mv()], rest()].concat()));
    // A `Drop` of a `Pick`, then of the other alt.
    let dropped = drop_(pick(C, vec![fld(at(Z), 0), fld(at(Z), 1)]));
    accepted(&body(vec![bufs(), dropped, if_c(vec![drop_(fld(at(Z), 1))], vec![drop_(fld(at(Z), 0))])]));
    // An alt gone before: rejected.
    rejected(&body([vec![bufs(), drop_(fld(at(Z), 0)), mv()], rest()].concat()), Rule::V11, "moved");
    // Its `drop if_live`: of a path, not of a local whole.
    let if_live =
        st(StmtKind::Drop { place: pick(C, vec![fld(at(Z), 0), fld(at(Z), 1)]), when: DropWhen::IfLive, via: None });
    rejected(&body(vec![bufs(), if_live]), Rule::V11, "a `drop if_live` of a path");
}

/// The children of a `Pick`: its choice read, then each alt used as it is.
#[test]
fn the_children_of_a_pick_are_its_choice_then_its_alts() {
    let p = pick(C, vec![fld(at(P), 0), fld(at(P), 1)]);
    let mut seen = Vec::new();
    place_children(&p, PlaceRole::Move, &mut |c| {
        seen.push(match c {
            Child::Expr(x, ..) => format!("expr {:?}", x.kind),
            Child::Place(q, role) => format!("place {:?} {role:?}", q.root()),
            Child::Block(..) => "block".into(),
        })
    });
    assert_eq!(seen, ["expr Local(LocalId(1))", "place LocalId(3) Move", "place LocalId(3) Move"]);
}

/// The paths of a `Pick`, and of an alias of one under a step, one by alt;
/// `Path::one` none of them. Its root, its type, its text and its
/// indices; it is `Pure` itself (an index of an alt is the alt's).
#[test]
fn a_pick_is_the_union_of_its_alts() {
    let m = body(vec![alias(A, pick(C, vec![pick(D, vec![fld(at(T), 0), fld(at(T), 1)]), fld(at(T), 1)]))]);
    let t = crate::alias::table(&m.fns[0], &m.tys);
    let of = |p: &Place| Path::of_place(&t, p);
    let steps = |v: Vec<Path>| v.into_iter().map(|p| (p.root.0, p.steps)).collect::<Vec<_>>();
    let f = |i| vec![Step::Field(i)];
    assert_eq!(
        steps(of(&fld(at(A), 0))),
        [(T, [f(0), f(0)].concat()), (T, [f(1), f(0)].concat()), (T, [f(1), f(0)].concat())]
    );
    assert_eq!(Path::one(of(&fld(at(A), 0))), None);
    let p = pick(C, vec![idx(at(V), local(I)), idx(at(V), n(0))]);
    assert_eq!((p.root(), p.indexed()), (LocalId(V), true));
    let parts = Parts { tys: &m.tys, types: &m.types };
    assert_eq!(parts.place(&m.fns[0].locals, &p), Ok(Types::U32));
    assert!(p.same_text(&p.clone()) && !p.same_text(&pick(D, vec![idx(at(V), local(I)), idx(at(V), n(0))])));
    assert!(!p.same_path(&p.clone()), "an index is never the same path");
    assert_eq!(crate::effects::place(&p), crate::effects::Own::Pure);
}

/// The dump of a `Pick`: `pick(c; p0, p1)`, an inner one in its place.
#[test]
fn the_dump_of_a_pick_is_pick_of_its_choice_and_alts() {
    let p = pick(C, vec![pick(D, vec![fld(at(P), 0), fld(at(P), 1)]), fld(at(P), 2)]);
    let text = crate::dump::dump(&body(vec![alias(A, p), read(A)]));
    assert!(text.contains(" = pick(c; pick(d; p.0, p.1), p.2)"), "{text}");
}

/// The stage of the bounds marks an index of an alt it proves in range,
/// as of any place; the alts written are what `writes` and `paths::reads`
/// give, each.
#[test]
fn the_bounds_mark_an_index_of_an_alt() {
    let mut m = body(vec![alias(A, pick(C, vec![idx(at(V), n(2)), idx(at(V), n(0))])), read(A)]);
    crate::bounds::module(&mut m);
    let s = &m.fns[0].body.as_ref().expect("a body").stmts[5];
    let StmtKind::Alias(_, Place::Pick { alts, .. }) = &s.kind else { panic!("{s:?}") };
    assert!(alts.iter().all(|a| matches!(a, Place::Index(_, _, _, Bounds::Known))), "{alts:?}");
}

/// What a `Drop` of a `Pick` writes (`writes::each`, V-29, V-21): each alt.
#[test]
fn a_drop_of_a_pick_writes_each_alt() {
    let m = body(vec![bufs(), drop_(pick(C, vec![fld(at(Z), 0), fld(at(Z), 1)]))]);
    let t = crate::alias::table(&m.fns[0], &m.tys);
    let b = m.fns[0].body.as_ref().expect("a body");
    let mut written = Vec::new();
    let c = Child::Block(b, crate::walk::Scope::Opens, crate::walk::Eval::Always);
    crate::writes::each(&crate::writes::Writes::default(), &t, c, &mut |p| written.push(p));
    let z = |i| Some(Path { root: LocalId(Z), steps: vec![Step::Field(i)] });
    assert_eq!(written, [z(0), z(1)]);
}

#[test]
fn v35_rejects_an_assignment_to_the_choice_of_a_pick_in_its_value() {
    let a = alias(A, pick(C, vec![fld(at(P), 0), fld(at(P), 1)]));
    let b = Block { stmts: vec![a], value: Some(Box::new(local(A))) };
    let value = Expr::new(Types::U32, sp(), ExprKind::Block(b));
    rejected(&body(vec![st(StmtKind::Assign(at(C), value))]), Rule::V35, "the choice of a `Pick` written past it");
}
