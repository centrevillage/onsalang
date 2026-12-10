//! W8-06 U6: a `Place::Pick` on hand-built Core (no lowering makes one
//! yet, U7): the place is the alt its choice numbers, at an `Alias` (a
//! nested `Pick` too), a `Move` and a `Drop`; an alt not chosen is not
//! evaluated (its index unchecked); a choice past the alts is an internal
//! error. Each module passes the verifier (V-35).

use onsa_core::prim::Prim;
use onsa_core::*;

use super::{internal_error_of, on_stack, sp};
use crate::{Interp, Value};

/// The locals of `f(k: U32, j: U32) -> U32`.
const K: u32 = 0;
const J: u32 = 1;
const C: u32 = 2;
const D: u32 = 3;
const P: u32 = 4;
const A: u32 = 5;
const V: u32 = 6;
const I: u32 = 7;
const Z: u32 = 8;
const Y: u32 = 9;

/// The types of `p`, `v`, `z` and `y`.
fn tys(t: &mut Types) -> [CTy; 4] {
    let buf = t.intern(TyKind::Buf(Types::float(FloatKind::F32)));
    [
        t.intern(TyKind::Tuple(Box::new([Types::U32; 3]))),
        t.intern(TyKind::Array(Types::U32, 3)),
        t.intern(TyKind::Tuple(Box::new([buf, buf]))),
        buf,
    ]
}

fn ty_of(l: u32) -> CTy {
    let [p, v, z, y] = tys(&mut Types::default());
    match l {
        P => p,
        V => v,
        Z => z,
        Y => y,
        _ => Types::U32,
    }
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn n(v: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(v)))
}

fn local(l: u32) -> Expr {
    Expr::new(ty_of(l), sp(), ExprKind::Local(LocalId(l)))
}

fn at(l: u32) -> Place {
    Place::Local(LocalId(l))
}

fn fld(p: Place, i: u32) -> Place {
    Place::Field(Box::new(p), i)
}

fn pick(c: u32, alts: Vec<Place>) -> Place {
    Place::Pick { choice: Box::new(local(c)), alts }
}

fn let_(l: u32, e: Expr) -> Stmt {
    st(StmtKind::Let(LocalId(l), e))
}

fn drop_(p: Place) -> Stmt {
    st(StmtKind::Drop { place: p, when: DropWhen::Sure, via: None })
}

/// `let c = k; let d = j; let p = (10, 20, 30); let v = [10, 20, 30]; let i = j`.
fn head() -> Vec<Stmt> {
    let tuple = Expr::new(ty_of(P), sp(), ExprKind::Tuple(vec![n(10), n(20), n(30)]));
    let array = Expr::new(ty_of(V), sp(), ExprKind::Array(vec![n(10), n(20), n(30)]));
    vec![let_(C, local(K)), let_(D, local(J)), let_(P, tuple), let_(V, array), let_(I, local(J))]
}

/// `f(k, j)` of the body `head(); stmts; value`, verified: its value of
/// `U32` (`None` of a panic of the program), and the live `Buf`s after it.
fn run(stmts: Vec<Stmt>, value: Expr, k: u32, j: u32) -> (Option<u32>, i64) {
    let m = module(stmts, value);
    verify::verify(&m).expect("verified");
    call(&m, k, j)
}

/// The module of `f(k: U32, j: U32) -> U32 { head(); stmts; value }`.
fn module(stmts: Vec<Stmt>, value: Expr) -> Module {
    let names = ["k", "j", "c", "d", "p", "a", "v", "i", "z", "y"];
    let mut m = Module::default();
    tys(&mut m.tys);
    let locals = names.iter().enumerate().map(|(l, name)| {
        let kind = if l as u32 == A { LocalKind::Alias { write: false } } else { LocalKind::Value };
        Local { name: (*name).into(), ty: ty_of(l as u32), kind }
    });
    let params = [K, J].map(|l| Param { local: LocalId(l), mode: Mode::Borrow, ty: Types::U32 });
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "f".into(),
        params: params.to_vec(),
        ret: Types::U32,
        sret: false,
        rt: false,
        locals: locals.collect(),
        body: Some(Block { stmts: [head(), stmts].concat(), value: Some(Box::new(value)) }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
    });
    m.fill_all_facts();
    m
}

/// `f(k, j)` of `m` ([`run`]).
fn call(m: &Module, k: u32, j: u32) -> (Option<u32>, i64) {
    let mut out = None;
    on_stack(|| {
        let interp = Interp::new(m);
        let v = match interp.call(FnId(0), vec![Value::U32(k), Value::U32(j)]) {
            Ok(Value::U32(v)) => Some(v),
            Err(crate::Failure::Panic(_)) => None,
            r => panic!("not a `U32`: {r:?}"),
        };
        out = Some((v, interp.bufs()));
    });
    out.expect("run")
}

fn value(stmts: Vec<Stmt>, k: u32, j: u32) -> Option<u32> {
    run(stmts, local(A), k, j).0
}

/// An alias of a `Pick` of a `Pick`: the alt of each choice.
#[test]
fn an_alias_of_a_nested_pick_is_the_alt_of_each_choice() {
    let a = || {
        vec![st(StmtKind::Alias(LocalId(A), pick(C, vec![pick(D, vec![fld(at(P), 0), fld(at(P), 1)]), fld(at(P), 2)])))]
    };
    let got: Vec<_> = [(0, 0), (0, 1), (1, 0), (1, 1)].map(|(k, j)| value(a(), k, j)).into();
    assert_eq!(got, [Some(10), Some(20), Some(30), Some(30)]);
}

/// An alt at an index of a local: the index of the alt chosen alone is
/// evaluated and checked; out of range there, a panic of the program.
#[test]
fn the_index_of_an_alt_is_checked_when_it_is_chosen_alone() {
    let index = |i| Place::Index(Box::new(at(V)), Box::new(i), sp(), Bounds::Checked);
    let a = || vec![st(StmtKind::Alias(LocalId(A), pick(C, vec![index(local(I)), index(n(0))])))];
    assert_eq!([(0, 2), (1, 2), (1, 5)].map(|(k, j)| value(a(), k, j)), [Some(30), Some(10), Some(10)]);
    assert_eq!(value(a(), 0, 5), None, "a panic of the program");
}

/// `let z = (buf.zeroed(1), buf.zeroed(2))`.
fn bufs() -> Stmt {
    let zeroed = |len| {
        let args = vec![Arg { mode: Mode::Borrow, expr: n(len) }];
        Expr::new(ty_of(Y), sp(), ExprKind::Prim { prim: Prim::BufZeroed, args })
    };
    let_(Z, Expr::new(ty_of(Z), sp(), ExprKind::Tuple(vec![zeroed(1), zeroed(2)])))
}

/// The other alt dropped, under the choice: `if c == 0 { drop z.1 } else { drop z.0 }`.
fn other() -> Stmt {
    let cmp = ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(local(C)), rhs: Box::new(n(0)) };
    let blk = |p| Block { stmts: vec![drop_(p)], value: None };
    st(StmtKind::If(Expr::new(Types::BOOL, sp(), cmp), blk(fld(at(Z), 1)), blk(fld(at(Z), 0))))
}

/// A `Move` of a `Pick` takes the alt chosen, a `Drop` of one ends it: with
/// the other dropped under the choice, each `Buf` is freed once.
#[test]
fn a_move_and_a_drop_of_a_pick_take_the_alt_chosen() {
    let z01 = || pick(C, vec![fld(at(Z), 0), fld(at(Z), 1)]);
    let moved = || vec![bufs(), let_(Y, Expr::new(ty_of(Y), sp(), ExprKind::Move(z01()))), other(), drop_(at(Y))];
    let dropped = || vec![bufs(), drop_(z01()), other()];
    for k in [0, 1] {
        assert_eq!(run(moved(), n(k), k as u32, 0).1, 0, "moved, {k}");
        assert_eq!(run(dropped(), n(k), k as u32, 0).1, 0, "dropped, {k}");
    }
}

/// A choice past the alts: an internal error (the choosing statements of
/// the lowering write a number of an alt).
#[test]
fn a_choice_past_the_alts_is_an_internal_error() {
    let a = vec![st(StmtKind::Alias(LocalId(A), pick(C, vec![fld(at(P), 0), fld(at(P), 1)])))];
    let msg = internal_error_of(|| value(a, 2, 0));
    assert!(msg.contains("the choice of a `Pick` past its alts"), "{msg}");
}

/// W8-06 U7b (decided 4): a `Dup` of a `Pick` copies the alt its choice
/// numbers. Not verified: a `dup` copies a `RefCount` type alone (V-12),
/// of which phase 1 has none, so the place of a `U32` stands for one.
#[test]
fn a_dup_of_a_pick_copies_the_alt_chosen() {
    let dup = || Expr::new(Types::U32, sp(), ExprKind::Dup(pick(C, vec![fld(at(P), 0), fld(at(P), 2)])));
    assert_eq!([0, 1].map(|k| call(&module(Vec::new(), dup()), k, 0).0), [Some(10), Some(30)]);
}
