//! W8-04 U3a1: V-11, its first part, in a Core made by hand: each rule
//! broken alone (the design memo of U3a, 6.1, 1 to 13, and a `__drop`
//! that reads a part of its value dropped), the forms it accepts (6.2, but
//! the turns of a loop past the first: U3a2), and the Core lowered from
//! sources of every kind of owned local, each function of which passes, in
//! both forms (the net of U3 to U5, which place the `Move`s and `Drop`s).

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::{Rule, verify};

const SRC: &str = "pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\n\
pub flow cnt() -> F32 at sample {\n  let n = prev~(^n) + 1.0\n  n\n}\n\
pub fn bump(inout n: U32) {\n  n = n + 1\n}\n\
pub enum Two {\n  P,\n  Q,\n}\n\
pub fn kinds(move h: H, st: cnt.State, w: Two) -> U32 uses {Alloc} {\n  0\n}\n\
pub enum E {\n  A(Buf[F32]),\n  B(U32),\n  C,\n  D(Buf[F32]),\n}\n\
pub fn kinds2(move e: E, move p: (E, U32), z: [Buf[F32]; 0]) -> U32 uses {Alloc} {\n  0\n}\n\
pub fn poke(inout e: E) {\n}\n\
pub fn kinds5(move q: (E, Buf[F32])) -> U32 uses {Alloc} {\n  0\n}\n\
pub fn kinds3(move xs: [Buf[F32]; 2]) -> U32 uses {Alloc} {\n  0\n}\n\
pub fn kinds4(move w: (Buf[F32], Buf[F32])) -> U32 uses {Alloc} {\n  0\n}\n";

fn module() -> &'static Module {
    use std::sync::OnceLock;
    static M: OnceLock<Module> = OnceLock::new();
    M.get_or_init(|| {
        let mut m = super::core(SRC);
        for k in m.tys.kinds().to_vec() {
            let t = m.tys.intern(k);
            m.leaf(t, sp());
        }
        m
    })
}

/// A value of `ty` of no effect: the leaf of it [`module`] adds
/// (`Module::leaf`, of each type).
fn leaf(ty: CTy) -> Expr {
    let c =
        module().consts.iter().position(|c| c.ty == ty && c.name.starts_with("__leaf")).expect("a leaf of the type");
    Expr::new(ty, sp(), ExprKind::Const(ConstId(c as u32)))
}

fn fn_id(m: &Module, name: &str) -> FnId {
    FnId(m.fns.iter().position(|f| f.name == name).unwrap_or_else(|| panic!("no {name}")) as u32)
}

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

/// The locals of `g`: `h`, `x`, `r` its parameters of `H` (borrowed,
/// `inout`, borrowed: of W8-04 U6-2, a `move` one would leak at a `return`
/// the tests place), `a` and `z` locals of `H`, `t` one that owns nothing,
/// `y` an alias of a `Buf`, `st` the state of a flow (not Copy, of no kind
/// of drop), `k` a `U32`.
const H_: u32 = 0;
const X: u32 = 1;
const R_: u32 = 2;
const A: u32 = 3;
const T: u32 = 4;
const Y: u32 = 5;
const ST: u32 = 6;
const Z: u32 = 7;
const K: u32 = 8;

/// The types `H`, `Buf[F32]`, the state, and the `__drop` of `H`.
struct Tys {
    h: CTy,
    buf: CTy,
    st: CTy,
    drop_h: FnId,
    two: CTy,
}

fn tys() -> Tys {
    let m = module();
    let kinds = m.fn_(fn_id(m, "t.kinds"));
    let h = kinds.params[0].ty;
    let TypeDefKind::Struct { fields } = &m.types[m.types.iter().position(|d| d.name == "t.H").expect("H")].kind else {
        panic!("H")
    };
    Tys { h, buf: fields[0].1, st: kinds.params[1].ty, drop_h: fn_id(m, "__drop.N3_t.H"), two: kinds.params[2].ty }
}

fn ty_of(l: u32) -> CTy {
    let t = tys();
    match l {
        Y => t.buf,
        ST => t.st,
        K => Types::U32,
        _ => t.h,
    }
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn blk(stmts: Vec<Stmt>) -> Block {
    Block { stmts, value: None }
}

fn whole(l: u32) -> Place {
    Place::Local(LocalId(l))
}

/// `l.i`: `.0` the `Buf`, `.1` the `U32`.
fn part(l: u32, i: u32) -> Place {
    Place::Field(Box::new(whole(l)), i)
}

fn ty_at(p: &Place) -> CTy {
    match p {
        Place::Field(_, 0) => tys().buf,
        Place::Field(..) => Types::U32,
        p => ty_of(p.root().0),
    }
}

fn local(l: u32) -> Expr {
    Expr::new(ty_of(l), sp(), ExprKind::Local(LocalId(l)))
}

fn u(l: u32) -> Stmt {
    st(StmtKind::Expr(local(l)))
}

fn m(p: Place) -> Stmt {
    st(StmtKind::Expr(Expr::new(ty_at(&p), sp(), ExprKind::Move(p))))
}

fn drop_(p: Place, when: DropWhen) -> Stmt {
    let via = matches!(p, Place::Local(_)).then(|| tys().drop_h);
    st(StmtKind::Drop { place: p, when, via })
}

fn d(p: Place) -> Stmt {
    drop_(p, DropWhen::Sure)
}

fn i(p: Place) -> Stmt {
    drop_(p, DropWhen::IfLive)
}

fn made(l: u32) -> Expr {
    leaf(ty_of(l))
}

fn l(x: u32) -> Stmt {
    st(StmtKind::Let(LocalId(x), made(x)))
}

fn s(p: Place) -> Stmt {
    let ty = ty_at(&p);
    st(StmtKind::Assign(p, leaf(ty)))
}

fn n(v: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(v)))
}

/// A condition that may not hold.
fn some() -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(n(0)), rhs: Box::new(n(0)) })
}

fn yes() -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true)))
}

fn if_(a: Vec<Stmt>, b: Vec<Stmt>) -> Stmt {
    st(StmtKind::If(some(), blk(a), blk(b)))
}

fn wh(b: Vec<Stmt>) -> Stmt {
    st(StmtKind::While(some(), blk(b)))
}

fn wt(b: Vec<Stmt>) -> Stmt {
    st(StmtKind::While(yes(), blk(b)))
}

fn ex(arms: Vec<Vec<Stmt>>) -> Stmt {
    st(StmtKind::exits(sp(), arms.into_iter().map(blk).collect()))
}

/// `some() && { stmts; true }`.
fn lg(stmts: Vec<Stmt>) -> Stmt {
    let rhs = Expr::new(Types::BOOL, sp(), ExprKind::Block(Block { stmts, value: Some(Box::new(yes())) }));
    let and = ExprKind::Logic { op: LogicOp::And, lhs: Box::new(some()), rhs: Box::new(rhs) };
    st(StmtKind::Expr(Expr::new(Types::BOOL, sp(), and)))
}

fn alias(p: Place) -> Stmt {
    st(StmtKind::Alias(LocalId(Y), p))
}

/// The `Let` of `t`, which owns nothing, of `e`.
fn lt(e: Expr) -> Stmt {
    st(StmtKind::Let(LocalId(T), e))
}

/// The module with `g` of the body `stmts` and, as the lowering ends a
/// body (W8-04 U6-2, decision 2), a `drop if_live` of each local of a leaf
/// to drop with a `let` among them, of the `hoisted` locals `hoisted`.
fn g(stmts: Vec<Stmt>, hoisted: &[u32]) -> Module {
    let tops = [A, Z].into_iter().filter(|&x| stmts.iter().any(|s| matches!(s.kind, StmtKind::Let(l, _) if l.0 == x)));
    let ends: Vec<Stmt> = tops.map(|x| i(whole(x))).collect();
    g_bare([stmts, ends].concat(), hoisted)
}

/// The module with `g` of the body `stmts`, of the `hoisted` locals `hoisted`.
fn g_bare(stmts: Vec<Stmt>, hoisted: &[u32]) -> Module {
    let mut m = module().clone();
    m.messages.push("x".into());
    let names = ["h", "x", "r", "a", "t", "y", "st", "z", "k"];
    let locals = names.iter().enumerate().map(|(i, name)| {
        let kind = match i as u32 {
            T => LocalKind::Unowned,
            Y => LocalKind::Alias { write: false },
            _ => LocalKind::Value,
        };
        Local { name: (*name).into(), ty: ty_of(i as u32), kind }
    });
    let params = [(H_, Mode::Borrow), (X, Mode::Inout), (R_, Mode::Borrow)];
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "g".into(),
        params: params.iter().map(|&(l, mode)| Param { local: LocalId(l), mode, ty: ty_of(l) }).collect(),
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals: locals.collect(),
        body: Some(blk(stmts)),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: hoisted.iter().map(|&h| LocalId(h)).collect(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    m
}

/// `m` is rejected by V-11 with `message`, at a node.
fn rejected(m: &Module, message: &str) {
    let err = verify(m).expect_err(message);
    assert!(err.rule == Rule::V11 && err.message == message && err.span.is_some(), "{message}: {err}");
}

fn ret() -> Stmt {
    st(StmtKind::Return(None))
}

/// V-04 of a `hoisted` local (W8-04 U4-2): dropped if live out of the scope
/// of its `let` (after the arm, in another arm, past a loop's body), it
/// passes; dropped there not `hoisted`, of a path, or surely, read or
/// written there, it is refused.
#[test]
fn v04_lets_a_hoisted_local_be_dropped_if_live_out_of_its_scope() {
    let arm = || if_(vec![l(Z)], vec![]);
    for stmts in [
        vec![arm(), i(whole(Z))],
        vec![if_(vec![l(Z)], vec![i(whole(Z)), ret()]), i(whole(Z))],
        vec![wh(vec![arm(), i(whole(Z))])],
    ] {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&g(stmts, &[Z])), Ok(()), "{text}");
    }
    let refused = [
        (vec![if_(vec![l(Z), d(whole(Z))], vec![]), i(whole(Z))], &[][..], "local `z` dropped before definition"),
        (vec![arm(), i(part(Z, 0))], &[Z][..], "local `z` dropped before definition"),
        (vec![arm(), d(whole(Z))], &[Z][..], "local `z` dropped before definition"),
        (vec![arm(), u(Z), i(whole(Z))], &[Z][..], "local `z` read before definition"),
        (vec![arm(), s(whole(Z)), i(whole(Z))], &[Z][..], "local `z` written before definition"),
    ];
    for (stmts, hoisted, message) in refused {
        let err = verify(&g(stmts, hoisted)).expect_err(message);
        assert!(err.rule == Rule::V04 && err.message == message, "{message}: {err}");
    }
}

/// Each rule broken alone (memo 6.1, 1 to 13).
#[test]
fn v11_rejects_each_rule_broken_alone() {
    let lv = || st(StmtKind::Leave(None));
    let cases: Vec<(Vec<Stmt>, &str)> = vec![
        // 1 to 3: a read, a second move, a drop past a move (R1, R3).
        (vec![l(A), m(whole(A)), u(A)], "the local `a` read after a move or a drop"),
        (vec![l(A), m(whole(A)), m(whole(A))], "the local `a` moved after a move or a drop"),
        (vec![l(A), m(whole(A)), d(whole(A))], "the local `a` dropped after a move or a drop"),
        (vec![l(A), d(whole(A)), u(A)], "the local `a` read after a move or a drop"),
        // 4, 5: moved on a path (an arm, the right operand of a `&&`).
        (
            vec![l(A), if_(vec![m(whole(A))], vec![]), u(A)],
            "the local `a` read where a path may have moved or dropped it",
        ),
        (vec![l(A), lg(vec![m(whole(A))]), u(A)], "the local `a` read where a path may have moved or dropped it"),
        // 6, 7: an `Exits`: its arm falls through to the next; past it, the `Leave`s.
        (
            vec![l(A), ex(vec![vec![m(whole(A)), if_(vec![lv()], vec![])], vec![u(A), lv()]])],
            "the local `a` read after a move or a drop",
        ),
        (
            vec![l(A), ex(vec![vec![if_(vec![m(whole(A)), lv()], vec![])], vec![lv()]]), u(A)],
            "the local `a` read where a path may have moved or dropped it",
        ),
        // 8: what owns no value (R6).
        (vec![m(whole(R_))], "the local `r` moved owns no value (a borrowed parameter, an `Unowned`, an alias)"),
        (
            vec![lt(local(H_)), m(whole(T))],
            "the local `t` moved owns no value (a borrowed parameter, an `Unowned`, an alias)",
        ),
        (
            vec![alias(part(H_, 0)), d(whole(Y))],
            "the local `y` dropped owns no value (a borrowed parameter, an `Unowned`, an alias)",
        ),
        // 9: `IfLive` of a path (R5).
        (vec![l(A), i(part(A, 0))], "a `drop if_live` of a path, not of a local whole"),
        // 10: a `let` of a local live (R7).
        (vec![l(A), l(A)], "the local `a` defined by a `let` while it is live"),
        (
            vec![l(A), if_(vec![m(whole(A))], vec![]), l(A)],
            "the local `a` defined by a `let` where a path may leave it live",
        ),
        // 11: the root of a place past a move (R2).
        (vec![l(A), m(whole(A)), s(part(A, 1))], "the local `a` the root of a write after a move or a drop"),
        (vec![l(A), m(whole(A)), alias(part(A, 0))], "the local `a` named by an alias after a move or a drop"),
        (vec![l(A), m(whole(A)), d(part(A, 0))], "the local `a` dropped after a move or a drop"),
        (vec![l(A), m(whole(A)), m(part(A, 0))], "the local `a` moved after a move or a drop"),
        // 12: an `inout` parameter gone where the function returns (R11).
        (vec![m(whole(X)), ret()], "the local `x` given back `inout` after a move or a drop"),
        (
            vec![if_(vec![d(whole(X))], vec![])],
            "the local `x` given back `inout` where a path may have moved or dropped it",
        ),
        // 13: a `let` of what owns nothing of a value made (R12).
        (vec![lt(made(T))], "the local `t` that owns nothing is of a value not of places"),
        (vec![lt(local(H_)), s(whole(T))], "the local `t` that owns nothing is assigned whole"),
        // A `while` may leave by its condition, so a move in it may be undone past it.
        (
            vec![l(A), m(whole(A)), wh(vec![s(whole(A)), st(StmtKind::Break(0))]), u(A)],
            "the local `a` read where a path may have moved or dropped it",
        ),
    ];
    for (stmts, message) in cases {
        rejected(&g(stmts, &[]), message);
    }
    // 11: an `inout` argument is read.
    let bump = fn_id(module(), "t.bump");
    let field = Expr::new(Types::U32, sp(), ExprKind::Field { base: Box::new(local(A)), index: 1 });
    let call = ExprKind::Call { callee: Callee::Fn(bump), args: vec![Arg { mode: Mode::Inout, expr: field }] };
    let stmts = vec![l(A), m(whole(A)), st(StmtKind::Expr(Expr::new(Types::UNIT, sp(), call)))];
    rejected(&g(stmts, &[]), "the local `a` read after a move or a drop");
    // 13: what owns nothing is no parameter and of a type not Copy.
    let mut m = g(vec![], &[]);
    m.fns.last_mut().expect("g").locals[R_ as usize].kind = LocalKind::Unowned;
    rejected(&m, "the local `r` that owns nothing is a parameter");
    let mut m = g(vec![], &[]);
    m.fns.last_mut().expect("g").locals[K as usize].kind = LocalKind::Unowned;
    rejected(&m, "the local `k` that owns nothing is of a type Copy");
}

/// R6 of an alias (W8-04 U5-1, the overwrite of a place of an index): the
/// root of the `Drop` of an alias written through is the place it names,
/// so the pair of an overwrite through it passes, of a local or an `inout`
/// parameter, and the root is as it was past it (U6-1); of one read through, or one
/// that names a part of what owns no value, it is refused, and its
/// `IfLive` is of a path (R5).
#[test]
fn v11_resolves_the_alias_written_through_of_a_drop() {
    let g_ = |stmts: Vec<Stmt>, write: bool| {
        let mut m = g(stmts, &[]);
        m.fns.last_mut().expect("g").locals[Y as usize].kind = LocalKind::Alias { write };
        m
    };
    let dy = |when| st(StmtKind::Drop { place: whole(Y), when, via: None });
    for stmts in [
        vec![l(A), alias(part(A, 0)), dy(DropWhen::Sure), s(whole(Y)), u(A)],
        vec![alias(part(X, 0)), dy(DropWhen::Sure), s(whole(Y))],
        vec![l(A), alias(part(A, 0)), dy(DropWhen::Sure), s(whole(Y)), m(whole(A))],
    ] {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&g_(stmts, true)), Ok(()), "{text}");
    }
    let pair = || vec![l(A), alias(part(A, 0)), dy(DropWhen::Sure), s(whole(Y))];
    rejected(&g_(pair(), false), "the local `y` dropped owns no value (a borrowed parameter, an `Unowned`, an alias)");
    let past = [l(A), m(whole(A))].into_iter().chain(pair().into_iter().skip(1)).collect();
    rejected(&g_(past, true), "the local `a` named by an alias after a move or a drop");
    // Of a borrowed parameter, the alias itself is refused (V-05); of an `Unowned`, the `Drop` (R6).
    let err = verify(&g_(vec![alias(part(R_, 0)), dy(DropWhen::Sure)], true)).expect_err("a borrowed root");
    assert!(err.rule == Rule::V05, "{err}");
    rejected(
        &g_(vec![lt(local(H_)), alias(part(T, 0)), dy(DropWhen::Sure)], true),
        "the local `t` dropped owns no value (a borrowed parameter, an `Unowned`, an alias)",
    );
    rejected(
        &g_(vec![l(A), alias(part(A, 0)), dy(DropWhen::IfLive)], true),
        "a `drop if_live` of a path, not of a local whole",
    );
}

/// A `__drop` that reads a part of its value past a drop of the whole (memo 6.4).
#[test]
fn v11_rejects_a_drop_of_parts_that_reads_its_value_dropped() {
    let mut m = module().clone();
    let id = fn_id(&m, "__drop.N3_t.H");
    let h = m.fn_(id).params[0].ty;
    let x = Expr::new(h, sp(), ExprKind::Local(LocalId(0)));
    let read = Expr::new(tys().buf, sp(), ExprKind::Field { base: Box::new(x), index: 0 });
    let drop_x = StmtKind::Drop { place: whole(0), when: DropWhen::Sure, via: Some(id) };
    m.fns[id.0 as usize].body = Some(blk(vec![st(drop_x), st(StmtKind::Expr(read))]));
    let err = verify(&m).expect_err("read");
    assert!(err.rule == Rule::V11 && err.message == "the local `x` read after a move or a drop", "{err}");
}

/// The forms V-11 accepts (memo 6.2 but the turns past the first; the
/// opaque root of a path moved; a local of no kind of drop and a `hoisted`
/// one defined again live).
#[test]
fn v11_accepts_the_paths_that_leave_a_local_live_where_it_is_used() {
    let lv = || st(StmtKind::Leave(None));
    let brk = || st(StmtKind::Break(0));
    let tail = |p: u32| Block { stmts: vec![], value: Some(Box::new(local(p))) };
    let tails = Expr::new(tys().h, sp(), ExprKind::IfExpr { cond: Box::new(some()), then: tail(H_), else_: tail(R_) });
    let block = Expr::new(tys().h, sp(), ExprKind::Block(tail(X)));
    let tag = Box::new(leaf(tys().two));
    let arms = vec![(0, tail(H_)), (1, tail(R_))];
    let switch = Expr::new(tys().h, sp(), ExprKind::Switch { scrutinee: tag, arms, default: None });
    let accepted: Vec<Vec<Stmt>> = vec![
        // A drop `IfLive` of a local some paths moved; a move, an assignment, a read.
        vec![l(A), if_(vec![m(whole(A))], vec![]), i(whole(A))],
        vec![l(A), m(whole(A)), s(whole(A)), u(A)],
        vec![l(A), d(whole(A)), l(A), u(A)],
        // No path reaches past a `return` or a `panic`; an arm that leaves an `Exits`.
        vec![l(A), if_(vec![m(whole(A)), ret()], vec![]), u(A)],
        vec![l(A), wh(vec![m(whole(A)), ret()]), u(A)],
        vec![l(A), ex(vec![vec![if_(vec![m(whole(A)), lv()], vec![])], vec![u(A), d(whole(A)), lv()]])],
        vec![l(A), ex(vec![vec![m(whole(A)), lv()], vec![u(A), lv()]]), s(whole(A)), u(A)],
        // A local defined in a scope is undefined past it, also out of a jump
        // (dropped there, decision 2 of W8-04 U6).
        vec![if_(vec![l(A), d(whole(A))], vec![]), l(A), d(whole(A))],
        vec![wh(vec![l(A), if_(vec![d(whole(A)), brk()], vec![]), d(whole(A))]), l(A)],
        vec![ex(vec![vec![l(A), d(whole(A)), lv()]]), l(A)],
        // A move before a `break`; a `while true` leaves by its `break`s alone (decision 1, 8).
        vec![l(A), wh(vec![if_(vec![m(whole(A)), brk()], vec![])]), i(whole(A))],
        vec![l(A), m(whole(A)), wt(vec![s(whole(A)), brk()]), u(A)],
        // Of several tails, places: what owns nothing.
        vec![lt(tails), u(T)],
        vec![lt(block), u(T)],
        vec![lt(switch), u(T)],
        // The root of a path moved or dropped is of a tree (U6-3): assigned
        // whole again, read; its other part read.
        vec![l(A), m(part(A, 0)), s(whole(A)), u(A)],
        vec![l(A), d(part(A, 0)), rf(A, 1)],
        // Of no kind of drop (the state of a flow), defined again live.
        vec![l(ST), l(ST), s(whole(ST)), u(ST)],
        // An `inout` parameter assigned again past a move.
        vec![m(whole(X)), s(whole(X))],
    ];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&g(stmts, &[])), Ok(()), "{text}");
    }
    // R7 of a `hoisted` local of a kind of drop too (W8-04 U4-2 drops it if
    // live out of the scope of its `let`): defined again while live, it is
    // refused; past its drop, not.
    let twice = vec![if_(vec![l(Z), l(Z)], vec![]), if_(vec![l(Z)], vec![])];
    rejected(&g(twice.clone(), &[Z]), "the local `z` defined by a `let` while it is live");
    rejected(&g(twice, &[]), "the local `z` defined by a `let` while it is live");
    let again = vec![if_(vec![l(Z)], vec![]), i(whole(Z)), if_(vec![l(Z)], vec![]), i(whole(Z))];
    assert_eq!(verify(&g(again, &[Z])), Ok(()));
    let looped = vec![wh(vec![if_(vec![l(Z)], vec![]), i(whole(Z))])];
    assert_eq!(verify(&g(looped.clone(), &[Z])), Ok(()));
    let leaked = vec![wh(vec![if_(vec![l(Z)], vec![])])];
    rejected(&g(leaked, &[Z]), "the local `z` defined by a `let` where a path may leave it live");
}

/// The locals of `ge`, none a parameter: `e` of `E` (`A(Buf)`, `B(U32)`,
/// `C`, `D(Buf)`), `p` of `(E, U32)`, `z` of `[Buf[F32]; 0]`, `k` a `U32`.
const E_: u32 = 0;
const P_: u32 = 1;
const Z_: u32 = 2;
const K_: u32 = 3;

fn ty_e(l: u32) -> CTy {
    let m = module();
    let params = &m.fn_(fn_id(m, "t.kinds2")).params;
    match l {
        K_ => Types::U32,
        l => params[l as usize].ty,
    }
}

/// The module with `ge` of the body `stmts` (W8-04 U6-1: the leaves and
/// the facts of the tags) and, as the lowering ends a body (U6-2), a `drop
/// if_live` of `e` and `p` where a `let` among them defines it.
fn ge(stmts: Vec<Stmt>) -> Module {
    let mut m = module().clone();
    let ends = [(E_, "__drop.N3_t.E"), (P_, "__drop.T2_N3_t.E_U32")].into_iter().filter_map(|(x, via)| {
        let via = Some(fn_id(&m, via));
        let top = stmts.iter().any(|s| matches!(s.kind, StmtKind::Let(l, _) if l.0 == x));
        top.then(|| st(StmtKind::Drop { place: whole(x), when: DropWhen::IfLive, via }))
    });
    let stmts = [stmts.clone(), ends.collect()].concat();
    let locals = ["e", "p", "z", "k"].iter().zip(0..);
    let locals = locals.map(|(name, l)| Local { name: (*name).into(), ty: ty_e(l), kind: LocalKind::Value });
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "ge".into(),
        params: vec![],
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals: locals.collect(),
        body: Some(blk(stmts)),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: vec![],
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    m
}

fn el(l: u32) -> Expr {
    Expr::new(ty_e(l), sp(), ExprKind::Local(LocalId(l)))
}

/// `l = zeroed`, whole.
fn se(l: u32) -> Stmt {
    st(StmtKind::Assign(whole(l), leaf(ty_e(l))))
}

/// `p.0`, of `E`.
fn p0() -> Expr {
    Expr::new(ty_e(E_), sp(), ExprKind::Field { base: Box::new(el(P_)), index: 0 })
}

/// The `Let` of `l` of a value made.
fn le(l: u32) -> Stmt {
    st(StmtKind::Let(LocalId(l), leaf(ty_e(l))))
}

/// `tag(x) == t`.
fn tag_is(x: Expr, t: i128) -> Expr {
    let u8_ = Types::int(IntKind::U8);
    let tag = Expr::new(u8_, sp(), ExprKind::Tag(Box::new(x)));
    let lit = Expr::new(u8_, sp(), ExprKind::Lit(Lit::Int(t)));
    Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(tag), rhs: Box::new(lit) })
}

/// `b == a` of the comparison `a == b`.
fn flip(c: Expr) -> Expr {
    let ExprKind::Cmp { op, lhs, rhs } = c.kind else { panic!("{c:?}") };
    Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op, lhs: rhs, rhs: lhs })
}

/// `k == v`, of no tag.
fn k_is(v: i128) -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(el(K_)), rhs: Box::new(n(v)) })
}

fn and(a: Expr, b: Expr) -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Logic { op: LogicOp::And, lhs: Box::new(a), rhs: Box::new(b) })
}

fn either(a: Expr, b: Expr) -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Logic { op: LogicOp::Or, lhs: Box::new(a), rhs: Box::new(b) })
}

fn ife(c: Expr, a: Vec<Stmt>, b: Vec<Stmt>) -> Stmt {
    st(StmtKind::If(c, blk(a), blk(b)))
}

/// `switch e { t => a, … }`, `default` its last block if given.
fn sw(arms: Vec<(u32, Vec<Stmt>)>, default: Option<Vec<Stmt>>) -> Stmt {
    let arms = arms.into_iter().map(|(t, b)| (t, blk(b))).collect();
    let x = ExprKind::Switch { scrutinee: Box::new(el(E_)), arms, default: default.map(blk) };
    st(StmtKind::Expr(Expr::new(Types::UNIT, sp(), x)))
}

/// `k = payload(e, 1, 0)`, the `U32` of `B`.
fn read_b() -> Stmt {
    let x = ExprKind::Payload { base: Box::new(el(E_)), tag: 1, index: 0 };
    st(StmtKind::Assign(whole(K_), Expr::new(Types::U32, sp(), x)))
}

/// W8-04 U6-1, decision 1 and 3: a type holds a leaf to drop but under an
/// array of no element, and a local that holds none on the facts of its
/// tags is opaque, which a `let` (R7) shows: of a local live, it is refused.
#[test]
fn v11_reads_the_leaves_on_the_facts_of_the_tags() {
    let live = |l: u32| -> String {
        let name = ["e", "p", "z", "k"][l as usize];
        format!("the local `{name}` defined by a `let` while it is live")
    };
    let c = || vec![le(E_)];
    let cases: Vec<(Vec<Stmt>, Option<u32>)> = vec![
        // An array of no `Buf` holds no leaf: no R7, assigned whole.
        (vec![le(Z_), le(Z_), se(Z_)], None),
        // The arms of a `Switch`: of a unit or a Copy payload, of its `default`.
        (vec![le(E_), sw(vec![(0, vec![]), (1, c()), (2, c()), (3, vec![])], None)], None),
        (vec![le(E_), sw(vec![(0, c()), (1, vec![]), (2, vec![]), (3, vec![])], None)], Some(E_)),
        (vec![le(E_), sw(vec![(0, vec![]), (3, vec![])], Some(c()))], None),
        (vec![le(E_), sw(vec![(1, vec![]), (2, vec![])], Some(c()))], Some(E_)),
        // The atoms of the `&&`s of a condition, of a literal compared too.
        (vec![le(K_), le(P_), ife(and(tag_is(p0(), 2), k_is(0)), vec![le(P_)], vec![])], None),
        (vec![le(K_), le(P_), ife(and(k_is(0), tag_is(p0(), 3)), vec![le(P_)], vec![])], Some(P_)),
        // Else, of one atom, another tag; of more, not known (opaque).
        (vec![le(E_), ife(tag_is(el(E_), 0), vec![], vec![sw(vec![(3, vec![])], Some(c()))])], None),
        (vec![le(E_), ife(tag_is(el(E_), 3), vec![], vec![le(E_)])], Some(E_)),
        (vec![le(E_), ife(and(tag_is(el(E_), 0), tag_is(el(E_), 3)), vec![], vec![le(E_)])], None),
        // A payload read is of its variant.
        (vec![le(K_), le(E_), read_b(), le(E_)], None),
        // A write of the root clears its facts, and makes it live again.
        (vec![le(E_), ife(tag_is(el(E_), 1), vec![se(E_), ife(tag_is(el(E_), 0), vec![], c())], vec![])], Some(E_)),
        (vec![le(P_), ife(tag_is(p0(), 2), vec![st(StmtKind::Assign(part(P_, 1), n(1))), le(P_)], vec![])], Some(P_)),
        // So does the head of a loop the root is written in (a `let` of it here, decision 3).
        (vec![le(E_), ife(tag_is(el(E_), 1), vec![wh(vec![ife(tag_is(el(E_), 0), vec![], c())])], vec![])], Some(E_)),
    ];
    for (stmts, refused) in cases {
        let text = format!("{stmts:?}");
        match refused {
            None => assert_eq!(verify(&ge(stmts)), Ok(()), "{text}"),
            Some(l) => rejected(&ge(stmts), &live(l)),
        }
    }
}

/// W8-06 U7b/f: on the arm a condition holds, of a `||` the facts of
/// both sides joined (the places of both, of the tags of either; the arm
/// of a choice, `tag(e) == 1 || tag(e) == 2`), of a place twice in a side
/// those of both; a place of one side alone, or a tag of a leaf in the
/// join, leaves the local live (`E` holds a leaf in its tags 0 and 3). An
/// atom is of either order (B-3).
#[test]
fn v11_joins_the_facts_of_the_sides_of_an_or() {
    let live = |l: u32| format!("the local `{}` defined by a `let` while it is live", ["e", "p"][l as usize]);
    let e = |t| tag_is(el(E_), t);
    let cases: Vec<(Expr, u32, bool)> = vec![
        (either(e(1), e(2)), E_, true),
        (either(e(1), e(1)), E_, true),
        (either(e(1), e(3)), E_, false),
        (either(e(3), e(1)), E_, false),
        (either(e(1), k_is(0)), E_, false),
        (either(and(e(1), k_is(0)), e(2)), E_, true),
        (either(and(e(0), e(1)), e(2)), E_, true),
        (either(either(e(1), e(2)), either(e(2), e(1))), E_, true),
        (and(k_is(0), either(tag_is(p0(), 1), tag_is(p0(), 2))), P_, true),
        (and(either(tag_is(p0(), 1), tag_is(p0(), 2)), either(tag_is(p0(), 2), tag_is(p0(), 0))), P_, true),
        (either(tag_is(p0(), 1), tag_is(p0(), 0)), P_, false),
        // A side of a place twice, the tags of both (none here).
        (either(e(2), and(e(0), e(1))), E_, true),
        // An atom of the other order, `k == tag(e)` (`Expr::tag_atom`).
        (flip(e(1)), E_, true),
        (either(e(1), flip(e(2))), E_, true),
    ];
    for (c, l, ok) in cases {
        let text = format!("{c:?}");
        let stmts = vec![le(K_), le(l), ife(c, vec![le(l)], vec![])];
        match ok {
            true => assert_eq!(verify(&ge(stmts)), Ok(()), "{text}"),
            false => rejected(&ge(stmts), &live(l)),
        }
    }
    // Else, of a `||` of atoms of two roots, each opaque (`p` its right).
    let c = either(e(1), tag_is(p0(), 2));
    assert_eq!(verify(&ge(vec![le(E_), le(P_), ife(c, vec![], vec![le(P_)])])), Ok(()));
}

/// The enums of [`go`]: `O` an option of `E` by hand, `O2` one of `O`,
/// `OW` one of `W`, whose variant of a payload is its first (B-1).
const SRC_O: &str = "pub enum E {\n  A(Buf[F32]),\n  B(U32),\n  C,\n  D(Buf[F32]),\n}\n\
pub enum O {\n  N,\n  S(E),\n}\n\
pub enum O2 {\n  N,\n  S(O),\n}\n\
pub enum W {\n  L(E),\n  M,\n}\n\
pub enum OW {\n  N,\n  S(W),\n}\n\
pub fn kinds(move o: O, move oo: O2, move w: (O, U32), move e: E, move ow: OW) -> U32 uses {Alloc} {\n  0\n}\n";

fn module_o() -> &'static Module {
    use std::sync::OnceLock;
    static M: OnceLock<Module> = OnceLock::new();
    M.get_or_init(|| {
        let mut m = super::core(SRC_O);
        for k in m.tys.kinds().to_vec() {
            let t = m.tys.intern(k);
            m.leaf(t, sp());
        }
        m
    })
}

/// The locals of [`go`]: `o: O`, `oo: O2`, `w: (O, U32)`, `e: E`, `k: U32`,
/// `ow: OW`.
const O_: u32 = 0;
const OO_: u32 = 1;
const W_: u32 = 2;
const EO: u32 = 3;
const KO: u32 = 4;
const OW_: u32 = 5;
const NAMES_O: [&str; 6] = ["o", "oo", "w", "e", "k", "ow"];

fn ty_o(l: u32) -> CTy {
    let m = module_o();
    let params = &m.fn_(fn_id(m, "t.kinds")).params;
    match l {
        KO => Types::U32,
        OW_ => params[4].ty,
        l => params[l as usize].ty,
    }
}

fn lo(l: u32) -> Expr {
    Expr::new(ty_o(l), sp(), ExprKind::Local(LocalId(l)))
}

/// `payload(x, 1, 0)` (of `S`), of the type `ty`.
fn some_of(x: Expr, ty: CTy) -> Expr {
    Expr::new(ty, sp(), ExprKind::Payload { base: Box::new(x), tag: 1, index: 0 })
}

/// The module with `go`: `let k; let l; if c { let l }`, `l` then dropped
/// if live by the `__drop` of its type.
fn go(c: Expr, l: u32) -> Module {
    let mut m = module_o().clone();
    let let_ = |x: u32| {
        let leaf = m.consts.iter().position(|c| c.ty == ty_o(x) && c.name.starts_with("__leaf")).expect("a leaf");
        st(StmtKind::Let(LocalId(x), Expr::new(ty_o(x), sp(), ExprKind::Const(ConstId(leaf as u32)))))
    };
    let via =
        m.fns.iter().position(|f| f.name.starts_with("__drop") && f.params.first().map(|p| p.ty) == Some(ty_o(l)));
    let end = StmtKind::Drop { place: whole(l), when: DropWhen::IfLive, via: via.map(|f| FnId(f as u32)) };
    let stmts = vec![let_(KO), let_(l), ife(c, vec![let_(l)], vec![]), st(end)];
    let locals = NAMES_O.iter().zip(0..);
    let locals = locals.map(|(name, x)| Local { name: (*name).into(), ty: ty_o(x), kind: LocalKind::Value });
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "go".into(),
        params: vec![],
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals: locals.collect(),
        body: Some(blk(stmts)),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: vec![],
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    m
}

/// W8-06 R-588: of a `||`, a place of one side alone is kept, of its tags,
/// where the other side leaves it out (a payload on its path of a tag a
/// fact of the other above it excludes: there the place is not), at any
/// depth, through a field, of either side, in either grouping; else it is
/// not (`E` holds a leaf in its tags 0 and 3, `O` and `O2` are `N` and `S`).
/// The fact is of the place the payload is of, not of one further up (B-1).
#[test]
fn v11_keeps_of_an_or_a_place_of_one_side_the_other_leaves_out() {
    let t = tag_is;
    let (o, oo) = (|| lo(O_), || lo(OO_));
    let w0 = || Expr::new(ty_o(O_), sp(), ExprKind::Field { base: Box::new(lo(W_)), index: 0 });
    let (ty_e, ty_o_) = (ty_o(EO), ty_o(O_));
    let p = || some_of(o(), ty_e);
    let k_is =
        |v| Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(lo(KO)), rhs: Box::new(n(v)) });
    // `Some(x) | None` and the other order.
    let s_n = |x| either(and(t(o(), 1), t(p(), x)), t(o(), 0));
    let cases: Vec<(&str, Expr, u32, bool)> = vec![
        ("Some(C) | None", s_n(2), O_, true),
        ("None | Some(B)", either(t(o(), 0), and(t(o(), 1), t(p(), 1))), O_, true),
        ("Some(D) | None, of a leaf", s_n(3), O_, false),
        ("Some(C) | Some(_), not left out", either(and(t(o(), 1), t(p(), 2)), t(o(), 1)), O_, false),
        (
            "Some(C) | Some(A), the right of a leaf",
            either(and(t(o(), 1), t(p(), 2)), and(t(o(), 1), t(p(), 0))),
            O_,
            false,
        ),
        ("(Some(C) | None) | Some(B)", either(s_n(2), and(t(o(), 1), t(p(), 1))), O_, true),
        (
            "Some(C) | (None | Some(B))",
            either(and(t(o(), 1), t(p(), 2)), either(t(o(), 0), and(t(o(), 1), t(p(), 1)))),
            O_,
            true,
        ),
        (
            "(Some(C), _) | (None, k)",
            either(and(t(w0(), 1), t(some_of(w0(), ty_e), 2)), and(t(w0(), 0), k_is(1))),
            W_,
            true,
        ),
    ];
    // `Some(Some(C)) | None` and `| Some(None)`: left out two places above, and one.
    let q = || some_of(oo(), ty_o_);
    let r = || some_of(q(), ty_e);
    let ss = || and(and(t(oo(), 1), t(q(), 1)), t(r(), 2));
    let cases = cases.into_iter().chain([
        ("Some(Some(C)) | None", either(ss(), t(oo(), 0)), OO_, true),
        ("Some(Some(C)) | Some(None)", either(ss(), and(t(oo(), 1), t(q(), 0))), OO_, true),
        (
            "Some(Some(D)) | Some(None), of a leaf",
            either(and(and(t(oo(), 1), t(q(), 1)), t(r(), 3)), and(t(oo(), 1), t(q(), 0))),
            OO_,
            false,
        ),
    ]);
    // `Some(W.L(C))` (`L` is 0, `S` is 1): left out by a fact of the place
    // just above, not by one of a place further up (of its own `k`, B-1).
    let m = module_o();
    let TypeDefKind::Enum { variants } = &m.types[m.types.iter().position(|d| d.name == "t.OW").expect("OW")].kind
    else {
        panic!("OW")
    };
    let (ow, ty_w) = (|| lo(OW_), variants[1].1[0]);
    let wo = || some_of(ow(), ty_w);
    let lc = || t(Expr::new(ty_e, sp(), ExprKind::Payload { base: Box::new(wo()), tag: 0, index: 0 }), 2);
    let s_lc = || and(and(t(ow(), 1), t(wo(), 0)), lc());
    let cases = cases.chain([
        ("Some(L(C)) | Some(_), not left out", either(s_lc(), t(ow(), 1)), OW_, false),
        ("Some(L(C)) | None", either(s_lc(), t(ow(), 0)), OW_, true),
        ("Some(L(C)) | Some(M)", either(s_lc(), and(t(ow(), 1), t(wo(), 1))), OW_, true),
    ]);
    for (name, c, l, ok) in cases {
        let live = format!("the local `{}` defined by a `let` while it is live", NAMES_O[l as usize]);
        match ok {
            true => assert_eq!(verify(&go(c, l)), Ok(()), "{name}"),
            false => rejected(&go(c, l), &live),
        }
    }
}

/// W8-04 U6-1, decision 4: the `Drop` of an overwrite leaves its root as it
/// is, live (read and moved whole past it, it is not defined again), of an
/// alias written through too; another `Drop` of a path leaves it opaque.
#[test]
fn v11_leaves_the_root_of_an_overwrite_as_it_is() {
    let pair = || vec![l(A), d(part(A, 0)), s(part(A, 0))];
    for more in [u(A), m(whole(A))] {
        let stmts = [pair(), vec![more]].concat();
        let text = format!("{stmts:?}");
        assert_eq!(verify(&g(stmts, &[])), Ok(()), "{text}");
    }
    rejected(&g([pair(), vec![l(A)]].concat(), &[]), "the local `a` defined by a `let` while it is live");
    let dy = st(StmtKind::Drop { place: whole(Y), when: DropWhen::Sure, via: None });
    let mut m = g(vec![l(A), alias(part(A, 0)), dy, s(whole(Y)), l(A)], &[]);
    m.fns.last_mut().expect("g").locals[Y as usize].kind = LocalKind::Alias { write: true };
    rejected(&m, "the local `a` defined by a `let` while it is live");
    assert_eq!(verify(&g(vec![l(A), d(part(A, 0)), l(A)], &[])), Ok(()));
    // In a loop, past the pair the root keeps the state of the head (opaque
    // here, past a condition of two atoms); were it opaque past the `Drop`,
    // the write would make it live. Of a path gone at its base (U6-4,
    // decision 6), the pair drops it twice.
    let dp0 =
        st(StmtKind::Drop { place: part(P_, 0), when: DropWhen::Sure, via: Some(fn_id(module(), "__drop.N3_t.E")) });
    let sp0 = st(StmtKind::Assign(part(P_, 0), leaf(ty_e(E_))));
    let looped = vec![wt(vec![dp0, sp0, brk(0)]), le(P_)];
    let two = and(tag_is(p0(), 0), tag_is(p0(), 3));
    assert_eq!(verify(&ge(vec![le(P_), ife(two, vec![], looped)])), Ok(()));
    let looped = vec![l(A), d(part(A, 0)), wt([pair().split_off(1), vec![brk(0)]].concat()), l(A)];
    rejected(&g(looped, &[]), "the local `a` dropped after a move or a drop");
}

/// A `panic` (no path goes on past it).
fn pn() -> Stmt {
    st(StmtKind::Expr(Expr::new(
        Types::UNIT,
        sp(),
        ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: Vec::new() },
    )))
}

/// W8-04 U6-2, decision 2: where a scope closes, on a jump out of it and
/// where the function returns, a local of a leaf to drop is not live (R9,
/// R10, the exit; of a `return` in a loop, of the head), nor where a `let`
/// defines it or an assignment of the whole writes it (R7, R8); none of it
/// where no path reaches (past a `panic`, a `return`). A field of a local
/// read where a value is taken leaves it live (U6-2b: the lowering moves a
/// path it takes out, a `Move` of the place).
#[test]
fn v11_requires_no_local_live_where_it_leaks() {
    let (a, ret_if) = (|| whole(A), || if_(vec![ret()], vec![]));
    let live = |what: &str| format!("the local `a` {what} while it is live");
    let may = |what: &str| format!("the local `a` {what} where a path may leave it live");
    let (closed, jump, exit) = ("out of its scope", "left by a jump", "left where the function returns");
    let taken = |x: u32| {
        let field = Expr::new(tys().buf, sp(), ExprKind::Field { base: Box::new(local(x)), index: 0 });
        let ty = TypeId(module().types.iter().position(|d| d.name == "t.H").expect("H") as u32);
        let h = ExprKind::Struct { ty, fields: vec![(0, field), (1, n(1))] };
        st(StmtKind::Let(LocalId(Z), Expr::new(tys().h, sp(), h)))
    };
    let cases: Vec<(Vec<Stmt>, String)> = vec![
        (vec![if_(vec![l(A)], vec![])], live(closed)),
        (vec![if_(vec![l(A), if_(vec![d(a())], vec![])], vec![])], may(closed)),
        (vec![wh(vec![l(A), if_(vec![brk(0)], vec![]), d(a())])], live(jump)),
        (vec![wh(vec![l(A), if_(vec![cont(0)], vec![]), d(a())])], live(jump)),
        (vec![wh(vec![l(A), wh(vec![if_(vec![brk(1)], vec![])]), d(a())])], live(jump)),
        (vec![ex(vec![vec![l(A), st(StmtKind::Leave(None))]])], live(jump)),
        (vec![l(A), ret()], live(exit)),
        (vec![l(A), wh(vec![ret_if()]), d(a())], live(exit)),
        (vec![l(A), wh(vec![wh(vec![ret_if()]), if_(vec![i(a())], vec![])]), i(a())], may(exit)),
        (vec![l(A)], live(exit)),
        (vec![l(A), if_(vec![d(a())], vec![])], may(exit)),
        (vec![l(A), s(a())], live("assigned whole")),
        (vec![l(A), if_(vec![d(a())], vec![]), s(a())], may("assigned whole")),
        (vec![l(A), taken(A), d(whole(Z))], live(exit)),
    ];
    for (stmts, message) in cases {
        rejected(&g_bare(stmts, &[]), &message);
    }
    let accepted: Vec<Vec<Stmt>> = vec![
        vec![if_(vec![l(A), d(a())], vec![])],
        vec![l(A), d(a()), wh(vec![ret_if()])],
        vec![l(A), wh(vec![if_(vec![d(a()), ret()], vec![])]), d(a())],
        vec![wh(vec![l(A), if_(vec![d(a()), brk(0)], vec![]), d(a())])],
        // No path reaches past a `panic`; a `hoisted` local is left to its `drop if_live`.
        vec![if_(vec![l(A), pn()], vec![])],
        vec![l(A), pn()],
        vec![wh(vec![l(A), if_(vec![pn()], vec![]), d(a())])],
        // An `inout` parameter is live where it returns (R11); one of no leaf is not required.
        vec![m(whole(X)), s(whole(X))],
        vec![l(ST), s(whole(ST))],
        // R7, R8 of one not live.
        vec![l(A), d(a()), l(A), m(a()), s(a()), d(a())],
    ];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&g_bare(stmts, &[])), Ok(()), "{text}");
    }
    let hoisted = vec![if_(vec![l(Z)], vec![]), i(whole(Z))];
    assert_eq!(verify(&g_bare(hoisted, &[Z])), Ok(()));
    let mut m = g_bare(vec![if_(vec![l(Z)], vec![]), ret()], &[Z]);
    rejected(&m, "the local `z` left where the function returns where a path may leave it live");
    m.fns.last_mut().expect("g").hoisted.clear();
    rejected(&m, "the local `z` out of its scope while it is live");
}

/// The locals of `gx`, none a parameter: `xs` of `[Buf[F32]; 2]`, `i`, `j`
/// and `k` of `U32` (`i` and `j` the variables of `for`s), `x` of `Buf[F32]`.
const XS: u32 = 0;
const I_: u32 = 1;
const J_: u32 = 2;
const KX: u32 = 3;
const X_: u32 = 4;

fn ty_x(l: u32) -> CTy {
    match l {
        XS => module().fn_(fn_id(module(), "t.kinds3")).params[0].ty,
        X_ => tys().buf,
        _ => Types::U32,
    }
}

/// The module with `gx` of the body `stmts`.
fn gx(stmts: Vec<Stmt>) -> Module {
    let mut m = g_bare(vec![], &[]);
    let f = m.fns.last_mut().expect("g");
    let names = ["xs", "i", "j", "k", "x"].iter().zip(0..);
    f.locals = names.map(|(name, l)| Local { name: (*name).into(), ty: ty_x(l), kind: LocalKind::Value }).collect();
    (f.params, f.body) = (Vec::new(), Some(blk(stmts)));
    m
}

fn ex_(l: u32) -> Expr {
    Expr::new(ty_x(l), sp(), ExprKind::Local(LocalId(l)))
}

/// `xs[v]`.
fn xi(v: u32) -> Place {
    Place::Index(Box::new(whole(XS)), Box::new(ex_(v)), sp(), Bounds::Checked)
}

/// `for v in 0..2 { body }`.
fn fr(v: u32, body: Vec<Stmt>) -> Stmt {
    st(StmtKind::for_excluded(LocalId(v), n(0), n(2), blk(body)))
}

fn lx(l: u32) -> Stmt {
    st(StmtKind::Let(LocalId(l), leaf(ty_x(l))))
}

/// `let x = move xs[v]`, `drop x`, `drop xs[v]`, a read of `xs[v]`.
fn mx(v: u32) -> Stmt {
    st(StmtKind::Let(LocalId(X_), Expr::new(tys().buf, sp(), ExprKind::Move(xi(v)))))
}

fn dx(p: Place) -> Stmt {
    let via = matches!(p, Place::Local(l) if l.0 == XS).then(|| fn_id(module(), "__drop.A2_Buf_F32"));
    st(StmtKind::Drop { place: p, when: DropWhen::Sure, via })
}

fn rx(v: u32) -> Stmt {
    let e = ExprKind::Index { base: Box::new(ex_(XS)), index: Box::new(ex_(v)), bounds: Bounds::Checked };
    st(StmtKind::Expr(Expr::new(tys().buf, sp(), e)))
}

/// W8-04 U6-2, decision 1: an element of the variable of a `for` around
/// moved or dropped (and the rest of a loop left by a `break`) leaves the
/// root `EACH` on the paths that leave the loop by its condition (of no turn
/// too), which a scope, an exit, a `let` and an assignment of the whole
/// take as not live and a read of an element of it as live; another use of
/// it (whole, of another index) is refused.
#[test]
fn v11_reads_the_elements_of_a_for() {
    let x = || dx(whole(X_));
    let accepted: Vec<Vec<Stmt>> = vec![
        vec![lx(XS), fr(I_, vec![mx(I_), x()])],
        vec![lx(XS), fr(I_, vec![dx(xi(I_))])],
        vec![lx(XS), fr(I_, vec![mx(I_), if_(vec![x(), fr(J_, vec![dx(xi(J_))]), brk(0)], vec![]), x()])],
        vec![lx(XS), fr(I_, vec![rx(I_), mx(I_), x()])],
        vec![lx(XS), fr(I_, vec![fr(J_, vec![rx(J_)]), dx(xi(I_))])],
        vec![lx(XS), fr(I_, vec![dx(xi(I_))]), lx(XS), dx(whole(XS))],
        vec![lx(XS), fr(I_, vec![dx(xi(I_))]), st(StmtKind::Assign(whole(XS), leaf(ty_x(XS)))), dx(whole(XS))],
    ];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&gx(stmts)), Ok(()), "{text}");
    }
    let gone = |what: &str| format!("the local `xs` {what} after a move or a drop");
    let cases: Vec<(Vec<Stmt>, String)> = vec![
        (vec![lx(XS), fr(I_, vec![dx(xi(I_))]), dx(whole(XS))], gone("dropped")),
        (vec![lx(XS), lx(KX), fr(I_, vec![dx(xi(I_))]), dx(xi(KX))], gone("dropped")),
        (vec![lx(XS), lx(KX), fr(I_, vec![dx(xi(I_)), dx(xi(KX))])], gone("dropped")),
        (vec![lx(XS), lx(KX), fr(I_, vec![dx(xi(I_))]), fr(J_, vec![rx(KX)])], gone("read")),
        (vec![lx(XS), fr(I_, vec![mx(I_), x(), st(StmtKind::Expr(ex_(XS)))])], gone("read")),
        (vec![lx(XS), fr(I_, vec![])], "the local `xs` left where the function returns while it is live".into()),
    ];
    for (stmts, message) in cases {
        rejected(&gx(stmts), &message);
    }
}

/// A read of the field `i` of `l` (of `H`: `.0` the `Buf`, `.1` the `U32`).
fn rf(l: u32, i: u32) -> Stmt {
    let ty = ty_at(&part(l, i));
    st(StmtKind::Expr(Expr::new(ty, sp(), ExprKind::Field { base: Box::new(local(l)), index: i })))
}

/// `payload(e, t, 0)`, the `Buf` of `A` (`t` 0) or of `D` (3).
fn pe(t: u32) -> Place {
    Place::Payload(Box::new(whole(E_)), t, 0)
}

/// `move payload(p.0, A, 0)`, and a read of `p.1`.
fn mpp() -> Stmt {
    let place = Place::Payload(Box::new(part(P_, 0)), 0, 0);
    st(StmtKind::Expr(Expr::new(tys().buf, sp(), ExprKind::Move(place))))
}

fn p1() -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Field { base: Box::new(el(P_)), index: 1 })
}

fn mpe(t: u32) -> Stmt {
    st(StmtKind::Expr(Expr::new(tys().buf, sp(), ExprKind::Move(pe(t)))))
}

fn dpe(t: u32) -> Stmt {
    st(StmtKind::Drop { place: pe(t), when: DropWhen::Sure, via: None })
}

/// W8-04 U6-3, decision 1, 2 and 5: a root a path of which is moved or
/// dropped is of a tree of its parts, joined part by part: a use of a path
/// of it is of no part gone above or under it, a use of the whole is
/// refused; where it leaks, of a scope that closes, an exit, a `let`, a
/// leaf to drop of it is not live, a variant its facts leave out of none;
/// a `drop if_live` leaves the tree. In a loop, its whole and a leak are
/// read on the tree of the head (a path: U6-4, the test after this).
#[test]
fn v11_reads_the_parts_of_a_tree() {
    let accepted: Vec<Vec<Stmt>> = vec![
        vec![l(A), m(part(A, 0)), rf(A, 1), s(part(A, 1))],
        vec![l(A), if_(vec![m(part(A, 0))], vec![d(part(A, 0))]), rf(A, 1)],
        vec![l(A), if_(vec![m(part(A, 0))], vec![])],
        vec![l(A), m(part(A, 0)), l(A), d(whole(A))],
        vec![l(A), m(part(A, 0)), wh(vec![rf(A, 1)])],
        vec![l(A), m(part(A, 0)), wh(vec![s(whole(A)), m(part(A, 0))])],
    ];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&g(stmts, &[])), Ok(()), "{text}");
    }
    let gone = |what: &str| format!("the local `a` {what} after a move or a drop");
    let cases: Vec<(Vec<Stmt>, String)> = vec![
        (vec![l(A), d(part(A, 0)), d(part(A, 0))], gone("dropped")),
        (vec![l(A), m(part(A, 0)), rf(A, 0)], gone("read")),
        (vec![l(A), d(part(A, 0)), d(whole(A))], gone("dropped")),
        (vec![l(A), m(part(A, 0)), u(A)], gone("read")),
        (vec![l(A), m(part(A, 0)), m(whole(A))], gone("moved")),
        (vec![l(A), m(part(A, 0)), s(part(A, 0))], gone("the root of a write")),
        (
            vec![l(A), if_(vec![m(part(A, 0))], vec![]), rf(A, 0)],
            "the local `a` read where a path may have moved or dropped it".into(),
        ),
        (vec![l(A), m(part(A, 0)), wh(vec![u(A)])], gone("read")),
    ];
    for (stmts, message) in cases {
        rejected(&g(stmts, &[]), &message);
    }
    // Of the facts of its tags (a payload moved says its tag), a variant left out.
    let accepted: Vec<Vec<Stmt>> = vec![
        vec![le(E_), mpe(0)],
        vec![if_(vec![le(E_), dpe(3)], vec![])],
        vec![le(E_), sw(vec![(0, vec![mpe(0)]), (3, vec![dpe(3)])], Some(vec![]))],
        vec![le(E_), ife(tag_is(el(E_), 3), vec![dpe(3)], vec![])],
        vec![le(E_), ife(tag_is(el(E_), 0), vec![mpe(0)], vec![dpe(3)])],
        vec![le(P_), mpp(), st(StmtKind::Expr(p1()))],
    ];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&ge(stmts)), Ok(()), "{text}");
    }
    // A path read of a part gone under it.
    rejected(&ge(vec![le(P_), mpp(), st(StmtKind::Expr(p0()))]), "the local `p` read after a move or a drop");
    // Of `w`, a pair of `Buf`s, a leaf left live.
    let lw = || st(StmtKind::Let(LocalId(0), leaf(ty_w())));
    let pw = |i: u32| Place::Field(Box::new(whole(0)), i);
    let mw = |i: u32| st(StmtKind::Expr(Expr::new(tys().buf, sp(), ExprKind::Move(pw(i)))));
    let dw = |i: u32| st(StmtKind::Drop { place: pw(i), when: DropWhen::Sure, via: None });
    let iw = || st(StmtKind::Drop { place: whole(0), when: DropWhen::IfLive, via: Some(drop_w()) });
    let sw_ = || st(StmtKind::Assign(whole(0), leaf(ty_w())));
    let accepted: Vec<Vec<Stmt>> = vec![
        vec![if_(vec![lw(), mw(0), dw(1)], vec![])],
        vec![lw(), dw(0), dw(1), lw(), mw(1), dw(0), sw_(), mw(0), mw(1)],
        vec![lw(), if_(vec![mw(0)], vec![dw(0)]), dw(1)],
        vec![lw(), if_(vec![mw(0), dw(1)], vec![]), iw()],
    ];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&gw(stmts)), Ok(()), "{text}");
    }
    let live = |what: &str| format!("the local `w` {what} while it is live");
    let cases: Vec<(Vec<Stmt>, String)> = vec![
        (vec![if_(vec![lw(), mw(0)], vec![])], live("out of its scope")),
        (vec![lw(), dw(0)], live("left where the function returns")),
        (vec![lw(), dw(0), iw()], live("left where the function returns")),
        (vec![lw(), dw(0), lw()], live("defined by a `let`")),
        (vec![lw(), dw(1), sw_()], live("assigned whole")),
        (vec![lw(), if_(vec![mw(0)], vec![dw(1)])], live("left where the function returns")),
        (vec![lw(), mw(0), wh(vec![if_(vec![ret()], vec![])]), dw(1)], live("left where the function returns")),
        (vec![wh(vec![lw(), mw(0), if_(vec![brk(0)], vec![]), dw(1)])], live("left by a jump")),
        (
            vec![lw(), if_(vec![mw(0)], vec![]), iw()],
            "the local `w` left where the function returns where a path may leave it live".into(),
        ),
    ];
    for (stmts, message) in cases {
        rejected(&gw(stmts), &message);
    }
}

/// W8-04 U6-4, decision 6: a path of a root that keeps the head of a loop
/// is used on its base, the entry of the first loop around that keeps none
/// (its tree, the facts here written to it). Of a base whole, the head is
/// required live, the path used of a tree of the whole live; of a base of a
/// tree, the loops to it leave the root as it was; gone or undefined there,
/// it is refused. A `drop if_live` of it requires of the head no tree of a
/// leaf live (and passes of one undefined, gone: of a `hoisted` local).
#[test]
fn v11_reads_a_path_in_a_loop_on_its_base() {
    let lw = || st(StmtKind::Let(LocalId(0), leaf(ty_w())));
    let pw = |i: u32| Place::Field(Box::new(whole(0)), i);
    let mw = |i: u32| st(StmtKind::Expr(Expr::new(tys().buf, sp(), ExprKind::Move(pw(i)))));
    let dw = |i: u32| st(StmtKind::Drop { place: pw(i), when: DropWhen::Sure, via: None });
    let iw = || st(StmtKind::Drop { place: whole(0), when: DropWhen::IfLive, via: Some(drop_w()) });
    let rw = |i: u32| {
        let w = Box::new(Expr::new(ty_w(), sp(), ExprKind::Local(LocalId(0))));
        st(StmtKind::Expr(Expr::new(tys().buf, sp(), ExprKind::Field { base: w, index: i })))
    };
    let ret_if = |stmts: Vec<Stmt>| if_([stmts, vec![ret()]].concat(), vec![]);
    let accepted: Vec<Vec<Stmt>> = vec![
        // Of a base of a tree, past the loop too, of loops nested (`arm_loop_ret`).
        vec![lw(), mw(0), wh(vec![rw(1)]), dw(1)],
        vec![lw(), mw(0), wh(vec![ret_if(vec![dw(1)])]), dw(1)],
        vec![lw(), mw(0), wh(vec![wh(vec![ret_if(vec![rw(1), dw(1)])])]), dw(1)],
        // Of a base whole, of the head live (assigned again: `loop_part`).
        vec![lw(), wh(vec![mw(0), rw(1), dw(1), lw()]), iw()],
        // A `drop if_live` of a head of a tree of no leaf live, or undefined.
        vec![lw(), mw(0), dw(1), wh(vec![iw(), lw()]), iw()],
    ];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&gw(stmts)), Ok(()), "{text}");
    }
    let mut hoisted = gw(vec![wh(vec![if_(vec![lw()], vec![]), iw()])]);
    hoisted.fns.last_mut().expect("gw").hoisted = vec![LocalId(0)];
    assert_eq!(verify(&hoisted), Ok(()));
    let (gone, may) = (
        |what: &str| format!("the local `w` {what} after a move or a drop"),
        |what: &str| format!("the local `w` {what} where a path may have moved or dropped it"),
    );
    let turned = |what: &str| format!("the local `w` {what} on the parts of the entry of a loop, which a turn changes");
    let cases: Vec<(Vec<Stmt>, String)> = vec![
        // Of a base whole: a head of a tree; the path used of a tree past it.
        (vec![lw(), wh(vec![mw(0)]), iw()], may("moved")),
        (vec![lw(), wh(vec![mw(0), dw(0), lw()]), iw()], gone("dropped")),
        // Of a base of a tree: a path gone there, in loops nested too.
        (vec![lw(), dw(0), wh(vec![dw(0)])], gone("dropped")),
        (vec![lw(), dw(0), wh(vec![wh(vec![rw(0)])]), dw(1)], gone("read")),
        // A turn that leaves the root otherwise (a second drops `w.1` twice).
        (vec![lw(), mw(0), wh(vec![dw(1), lw(), mw(1)]), dw(0)], turned("dropped")),
        // Of a base gone (undefined, V-04 refuses first).
        (vec![lw(), if_(vec![iw()], vec![]), wh(vec![rw(1)]), iw()], may("read")),
        (vec![lw(), iw(), wh(vec![wh(vec![rw(1)])])], gone("read")),
        // A `drop if_live` of a head of a tree of a leaf live.
        (vec![lw(), mw(0), wh(vec![iw(), lw()]), iw()], may("dropped if live")),
    ];
    for (stmts, message) in cases {
        rejected(&gw(stmts), &message);
    }
    // Of the facts here, a variant left out (`loop_borrow_after`: the head
    // live or opaque past the borrowed `match`).
    let arms = || sw(vec![(0, vec![mpe(0)]), (3, vec![dpe(3)])], Some(vec![]));
    let borrowed = ife(tag_is(el(E_), 1), vec![read_b()], vec![]);
    assert_eq!(verify(&ge(vec![le(K_), le(E_), wh(vec![arms(), se(E_), borrowed])])), Ok(()));
    rejected(&ge(vec![le(E_), wh(vec![arms()])]), "the local `e` read where a path may have moved or dropped it");
}

fn ty_w() -> CTy {
    module().fn_(fn_id(module(), "t.kinds4")).params[0].ty
}

fn drop_w() -> FnId {
    fn_id(module(), "__drop.T2_Buf_F32_Buf_F32")
}

/// The module with `gw` of the body `stmts`, of the local `w` of a pair of `Buf`s.
fn gw(stmts: Vec<Stmt>) -> Module {
    let mut m = g_bare(vec![], &[]);
    let f = m.fns.last_mut().expect("g");
    f.locals = vec![Local { name: "w".into(), ty: ty_w(), kind: LocalKind::Value }];
    (f.params, f.body) = (Vec::new(), Some(blk(stmts)));
    m
}

/// W8-04 U6-3, decision 4 and the index of decision 1: a `Move` or a `Drop`
/// through an alias written through but of an overwrite is refused (the
/// interpreter parts no root through an alias), and of a path of an index
/// not of the variable of a `for` (none is lowered, U8).
#[test]
fn v11_refuses_a_path_parted_through_an_alias_or_an_index() {
    let g_ = |stmts: Vec<Stmt>| {
        let mut m = g(stmts, &[]);
        m.fns.last_mut().expect("g").locals[Y as usize].kind = LocalKind::Alias { write: true };
        m
    };
    let dy = st(StmtKind::Drop { place: whole(Y), when: DropWhen::Sure, via: None });
    rejected(&g_(vec![l(A), alias(part(A, 0)), dy]), "the alias `y` dropped through, not of an overwrite");
    rejected(&g_(vec![l(A), alias(part(A, 0)), m(whole(Y))]), "the alias `y` moved through, not of an overwrite");
    rejected(
        &gx(vec![lx(XS), lx(KX), dx(xi(KX))]),
        "the local `xs` dropped on an index not of the variable of a `for`",
    );
    let moved = st(StmtKind::Let(LocalId(X_), Expr::new(tys().buf, sp(), ExprKind::Move(xi(KX)))));
    rejected(&gx(vec![lx(XS), lx(KX), moved]), "the local `xs` moved on an index not of the variable of a `for`");
}

/// V-21 of a `Move` and a `Drop` (W8-04 U6-5, decision 8): each writes its
/// place, so an alias of a place that may overlap it is not used after it;
/// one of a place apart, a use before it, and one through the alias itself
/// (the pair of an overwrite) pass.
#[test]
fn v21_a_move_or_a_drop_writes_its_place() {
    let g_ = |stmts: Vec<Stmt>, write: bool| {
        let mut m = g(stmts, &[]);
        m.fns.last_mut().expect("g").locals[Y as usize].kind = LocalKind::Alias { write };
        m
    };
    let lost = "the alias 5 used after a place it names was written not through it";
    let named = || vec![l(A), l(Z), alias(part(A, 0))];
    for end in [d(part(A, 0)), m(part(A, 0)), d(whole(A)), m(whole(A))] {
        let text = format!("{end:?}");
        let err = verify(&g_([named(), vec![end, u(Y)]].concat(), false)).expect_err(&text);
        assert!(err.rule == Rule::V21 && err.message.contains(lost), "{text}: {err}");
    }
    let err = verify(&g_([named(), vec![if_(vec![d(part(A, 0))], vec![]), u(Y)]].concat(), false)).expect_err("arm");
    assert!(err.rule == Rule::V21 && err.message.contains(lost), "{err}");
    let dy = || st(StmtKind::Drop { place: whole(Y), when: DropWhen::Sure, via: None });
    for (stmts, write) in [
        ([named(), vec![d(part(Z, 0)), u(Y)]].concat(), false),
        ([named(), vec![m(whole(Z)), u(Y)]].concat(), false),
        ([named(), vec![u(Y), d(part(A, 0))]].concat(), false),
        ([named(), vec![dy(), s(whole(Y)), u(Y)]].concat(), true),
    ] {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&g_(stmts, write)), Ok(()), "{text}");
    }
}

/// V-29 of a `Move` and a `Drop` (W8-04 U6-5, decision 8): each writes its
/// place, so the table made of a body holds the path of an `inout`
/// parameter it ends, and a table without it is broken.
#[test]
fn v29_a_move_or_a_drop_writes_its_place() {
    for end in [d(part(X, 0)), m(part(X, 0))] {
        let text = format!("{end:?}");
        let mut m = g(vec![end], &[]);
        let at = FnId(m.fns.len() as u32 - 1);
        m.writes = crate::writes::module(&m);
        assert_eq!(m.writes.of(at, 1), [vec![crate::paths::Step::Field(0)]], "{text}");
        let t = crate::alias::table(m.fn_(at), &m.tys);
        assert_eq!(crate::writes::check(&m, at, &t), Ok(()), "{text}");
        m.writes.0[at.0 as usize][1] = Vec::new();
        let err = crate::writes::check(&m, at, &t).expect_err(&text);
        assert!(err.contains("the parameter 1 written at [Field(0)]"), "{text}: {err}");
    }
}

/// W8-04 U6-3 (of the break of U6-1 and U6-2, M1): a fact of one path alone
/// is gone past a join, so a later fact of another tag leaves the root
/// live, not opaque (of a fact kept, of no tag, of no leaf).
#[test]
fn v11_keeps_no_fact_of_one_path_past_a_join() {
    let stmts = vec![le(K_), le(E_), if_(vec![read_b()], vec![]), ife(tag_is(el(E_), 0), vec![le(E_)], vec![])];
    rejected(&ge(stmts), "the local `e` defined by a `let` while it is live");
    let both = vec![le(K_), le(E_), if_(vec![read_b()], vec![read_b()]), ife(tag_is(el(E_), 0), vec![le(E_)], vec![])];
    assert_eq!(verify(&ge(both)), Ok(()));
}

/// W8-04 U6-3 (the mend, of the break of U6-2b, U6-3 and U6-4, M1): the
/// trees of the paths are joined part by part, at the arms of a node and at
/// the head of a loop: of one path a leaf gone and of the other live (an
/// arm of a part alone, a turn back that parts the root), a leaf is left
/// live, which the exit and a `let` see; a root defined again whole is of
/// no tree, so the join is of the other path's.
#[test]
fn v11_joins_the_trees_part_by_part() {
    let lw = || st(StmtKind::Let(LocalId(0), leaf(ty_w())));
    let pw = |i: u32| Place::Field(Box::new(whole(0)), i);
    let mw = |i: u32| st(StmtKind::Expr(Expr::new(tys().buf, sp(), ExprKind::Move(pw(i)))));
    let dw = |i: u32| st(StmtKind::Drop { place: pw(i), when: DropWhen::Sure, via: None });
    let iw = || st(StmtKind::Drop { place: whole(0), when: DropWhen::IfLive, via: Some(drop_w()) });
    let sw_ = || st(StmtKind::Assign(whole(0), leaf(ty_w())));
    let may = |what: &str| format!("the local `w` {what} where a path may leave it live");
    let exit = "the local `w` left where the function returns while it is live".to_string();
    let cases: Vec<(Vec<Stmt>, String)> = vec![
        // A part of both trees, gone of the first, live of the second; one of the second alone.
        (vec![lw(), if_(vec![mw(0), dw(1)], vec![dw(1)])], exit.clone()),
        (vec![lw(), if_(vec![dw(1)], vec![mw(0), dw(1)])], exit.clone()),
        (vec![lw(), if_(vec![dw(0), dw(1)], vec![])], may("left where the function returns")),
        // Defined again whole on the first path: its tree of before is gone, `w.0` live.
        (vec![lw(), if_(vec![dw(0), dw(1), sw_()], vec![dw(1)]), dw(0)], exit),
        // The head of a loop whose turn parts the root, gone at its entry.
        (vec![lw(), iw(), wh(vec![lw(), dw(0)])], may("defined by a `let`")),
    ];
    for (stmts, message) in cases {
        rejected(&gw(stmts), &message);
    }
    let accepted: Vec<Vec<Stmt>> =
        vec![vec![lw(), if_(vec![mw(0), dw(1)], vec![dw(1), dw(0)])], vec![lw(), iw(), wh(vec![lw(), dw(0), dw(1)])]];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&gw(stmts)), Ok(()), "{text}");
    }
}

/// The module with `gq` of the body `stmts`, of the local `q` of `(E, Buf[F32])`.
fn gq(stmts: Vec<Stmt>) -> Module {
    let mut m = g_bare(vec![], &[]);
    let ty = m.fn_(fn_id(&m, "t.kinds5")).params[0].ty;
    let f = m.fns.last_mut().expect("g");
    f.locals = vec![
        Local { name: "q".into(), ty, kind: LocalKind::Value },
        Local { name: "k".into(), ty: Types::U32, kind: LocalKind::Value },
    ];
    (f.params, f.body) = (Vec::new(), Some(blk(stmts)));
    m
}

/// `q.0`, of `E`.
fn q0() -> Expr {
    let q = Expr::new(module().fn_(fn_id(module(), "t.kinds5")).params[0].ty, sp(), ExprKind::Local(LocalId(0)));
    Expr::new(ty_e(E_), sp(), ExprKind::Field { base: Box::new(q), index: 0 })
}

/// W8-04 U6-3 (the mend, decision 3): the head of a loop keeps the facts of
/// its entry of a root written nowhere in it, so of `q` known `C` at `q.0`,
/// `q.0` holds no leaf live where `q.1` is dropped in the loop and past it;
/// of a root written in it (assigned on a path, an `inout` argument, in the
/// condition, in a loop in it), it keeps none (a `let`: the test of the
/// leaves above).
#[test]
fn v11_keeps_at_the_head_of_a_loop_the_facts_of_a_root_written_nowhere_in_it() {
    let lq = || st(StmtKind::Let(LocalId(0), leaf(module().fn_(fn_id(module(), "t.kinds5")).params[0].ty)));
    let dq1 = || st(StmtKind::Drop { place: Place::Field(Box::new(whole(0)), 1), when: DropWhen::Sure, via: None });
    let dq = || {
        st(StmtKind::Drop {
            place: whole(0),
            when: DropWhen::Sure,
            via: Some(fn_id(module(), "__drop.T2_N3_t.E_Buf_F32")),
        })
    };
    let in_c = |body: Vec<Stmt>| vec![lq(), ife(tag_is(q0(), 2), [body, vec![dq1()]].concat(), vec![dq()])];
    let sq0 = || st(StmtKind::Assign(Place::Field(Box::new(whole(0)), 0), leaf(ty_e(E_))));
    let poke = || {
        let call = ExprKind::Call {
            callee: Callee::Fn(fn_id(module(), "t.poke")),
            args: vec![Arg { mode: Mode::Inout, expr: q0() }],
        };
        st(StmtKind::Expr(Expr::new(Types::UNIT, sp(), call)))
    };
    let fr_k = |body: Vec<Stmt>| st(StmtKind::for_excluded(LocalId(1), n(0), n(2), blk(body)));
    let ret_in = || if_(vec![dq1(), ret()], vec![]);
    let accepted: Vec<Vec<Stmt>> = vec![
        in_c(vec![]),
        in_c(vec![wh(vec![])]),
        in_c(vec![wt(vec![brk(0)])]),
        in_c(vec![fr_k(vec![])]),
        in_c(vec![wh(vec![wh(vec![])])]),
        in_c(vec![wh(vec![ret_in()])]),
        in_c(vec![wh(vec![wh(vec![ret_in()])])]),
    ];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&gq(stmts)), Ok(()), "{text}");
    }
    let past = "the local `q` left where the function returns where a path may leave it live";
    let cases: Vec<(Vec<Stmt>, &str)> = vec![
        (in_c(vec![wh(vec![sq0()])]), past),
        (in_c(vec![wh(vec![poke()])]), past),
        (in_c(vec![st(StmtKind::While(wc_cond(vec![poke()]), blk(vec![])))]), past),
        (in_c(vec![wh(vec![wh(vec![poke()])])]), past),
        (in_c(vec![fr_k(vec![poke()])]), past),
        (in_c(vec![wh(vec![ret_in(), poke()])]), "the local `q` left where the function returns while it is live"),
        (
            in_c(vec![st(StmtKind::While(wc_cond(vec![ret_in(), poke()]), blk(vec![])))]),
            "the local `q` left where the function returns while it is live",
        ),
    ];
    for (stmts, message) in cases {
        rejected(&gq(stmts), message);
    }
}

/// W8-07 U2 (V-36, the decision's 3): the body of a `Build` is a loop of
/// expressions, met by the scan of the writes as one of statements: of `q`
/// known `C`, a `Build` that writes it nowhere keeps the fact, one whose
/// body writes it keeps none, and one in a `for` puts its writes in those
/// of the `for` (`verify/owned/written.rs`).
#[test]
fn v11_scans_the_body_of_a_build_as_a_loop() {
    let gb = |stmts: Vec<Stmt>| {
        let mut m = gq(stmts);
        m.tys.intern(TyKind::Array(Types::U32, 2));
        m.fns.last_mut().expect("g").locals.extend([Local::value("v", Types::U32), Local::value("w", Types::U32)]);
        m.fill_all_facts();
        m
    };
    let arr = gb(vec![]).tys.intern(TyKind::Array(Types::U32, 2));
    let build_of = |var: u32, stmts: Vec<Stmt>| {
        let body = Block { stmts, value: Some(Box::new(n(0))) };
        st(StmtKind::Expr(Expr::new(arr, sp(), ExprKind::Build { var: LocalId(var), n: 2, body, call: false })))
    };
    let build = |stmts| build_of(2, stmts);
    let lq = || st(StmtKind::Let(LocalId(0), leaf(module().fn_(fn_id(module(), "t.kinds5")).params[0].ty)));
    let dq1 = || st(StmtKind::Drop { place: Place::Field(Box::new(whole(0)), 1), when: DropWhen::Sure, via: None });
    let dq = || {
        st(StmtKind::Drop {
            place: whole(0),
            when: DropWhen::Sure,
            via: Some(fn_id(module(), "__drop.T2_N3_t.E_Buf_F32")),
        })
    };
    let in_c = |body: Vec<Stmt>| vec![lq(), ife(tag_is(q0(), 2), [body, vec![dq1()]].concat(), vec![dq()])];
    let poke = || {
        let call = ExprKind::Call {
            callee: Callee::Fn(fn_id(module(), "t.poke")),
            args: vec![Arg { mode: Mode::Inout, expr: q0() }],
        };
        st(StmtKind::Expr(Expr::new(Types::UNIT, sp(), call)))
    };
    let fr_k = |body: Vec<Stmt>| st(StmtKind::for_excluded(LocalId(1), n(0), n(2), blk(body)));
    for stmts in [in_c(vec![build(vec![])]), in_c(vec![fr_k(vec![build(vec![])])])] {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&gb(stmts)), Ok(()), "{text}");
    }
    let past = "the local `q` left where the function returns where a path may leave it live";
    rejected(&gb(in_c(vec![build(vec![poke()])])), past);
    // Each `Build` is found by its own address.
    rejected(&gb(in_c(vec![build(vec![]), build_of(3, vec![poke()])])), past);
    rejected(&gb(in_c(vec![build(vec![poke()]), build_of(3, vec![])])), past);
    rejected(&gb(in_c(vec![fr_k(vec![build(vec![poke()])])])), past);
}

/// The module with `gn` of the body `stmts`, of `count` locals `q0`, `q1`,
/// … of `(E, Buf[F32])`, all owned, then `y`, an alias written through of `E`.
fn gn(count: u32, stmts: Vec<Stmt>) -> Module {
    let mut m = g_bare(vec![], &[]);
    let ty = m.fn_(fn_id(&m, "t.kinds5")).params[0].ty;
    let f = m.fns.last_mut().expect("g");
    f.locals = (0..count).map(|i| Local { name: format!("q{i}"), ty, kind: LocalKind::Value }).collect();
    f.locals.push(Local { name: "y".into(), ty: ty_e(E_), kind: LocalKind::Alias { write: true } });
    (f.params, f.body) = (Vec::new(), Some(blk(stmts)));
    m
}

/// Of `gn`: the `Let` of `q<l>`, its field `i` (`.0` the `E`, `.1` the `Buf`),
/// read and as a place, its drop whole and of `.1`, `poke(inout x)`, and the
/// `if` of `q<l>.0` known `C` of `body`, past which `.1` is dropped (else the whole).
fn lq_(l: u32) -> Stmt {
    st(StmtKind::Let(LocalId(l), leaf(module().fn_(fn_id(module(), "t.kinds5")).params[0].ty)))
}

fn qf(l: u32, i: u32) -> Expr {
    let q = Expr::new(module().fn_(fn_id(module(), "t.kinds5")).params[0].ty, sp(), ExprKind::Local(LocalId(l)));
    let ty = if i == 0 { ty_e(E_) } else { tys().buf };
    Expr::new(ty, sp(), ExprKind::Field { base: Box::new(q), index: i })
}

fn dq_(l: u32) -> Stmt {
    st(StmtKind::Drop { place: whole(l), when: DropWhen::Sure, via: Some(fn_id(module(), "__drop.T2_N3_t.E_Buf_F32")) })
}

fn poke_(x: Expr) -> Stmt {
    let call = ExprKind::Call {
        callee: Callee::Fn(fn_id(module(), "t.poke")),
        args: vec![Arg { mode: Mode::Inout, expr: x }],
    };
    st(StmtKind::Expr(Expr::new(Types::UNIT, sp(), call)))
}

fn in_c_(l: u32, body: Vec<Stmt>) -> Stmt {
    let d1 = st(StmtKind::Drop { place: Place::Field(Box::new(whole(l)), 1), when: DropWhen::Sure, via: None });
    ife(tag_is(qf(l, 0), 2), [body, vec![d1]].concat(), vec![dq_(l)])
}

/// W8-04 U6-3 (the mend, of the break of its mend, M1): of more than 64
/// owned locals, a root of a number past 64 is of the word of its number,
/// at the head of a loop and in the scan of the writes: the facts of `q70`
/// are kept past a loop that writes `q6` (70 % 64 is 6), and none past one
/// that writes `q70` itself.
#[test]
fn v11_reads_the_writes_of_a_loop_of_a_root_past_64() {
    let ok = gn(71, vec![lq_(6), lq_(70), in_c_(70, vec![wh(vec![poke_(qf(6, 0))])]), dq_(6)]);
    assert_eq!(verify(&ok), Ok(()));
    let ok = gn(71, vec![lq_(6), lq_(70), in_c_(6, vec![wh(vec![poke_(qf(70, 0))])]), dq_(70)]);
    assert_eq!(verify(&ok), Ok(()));
    let leaked = |l: u32| format!("the local `q{l}` left where the function returns where a path may leave it live");
    rejected(&gn(71, vec![lq_(70), in_c_(70, vec![wh(vec![poke_(qf(70, 0))])])]), &leaked(70));
    rejected(&gn(71, vec![lq_(6), lq_(70), in_c_(70, vec![wh(vec![poke_(qf(70, 0))])]), dq_(6)]), &leaked(70));
}

/// W8-04 U6-3 (the mend, of the break of its mend, M2): a write through an
/// alias written through, of a place of no `Index` (`y` of `q0.0`), an
/// assignment or an `inout` argument, is of the root it names: it clears
/// its facts, in a loop (of its head) and out of one.
#[test]
fn v11_clears_the_facts_of_the_root_an_alias_written_through_names() {
    let y = || Expr::new(ty_e(E_), sp(), ExprKind::Local(LocalId(1)));
    let named = || st(StmtKind::Alias(LocalId(1), Place::Field(Box::new(whole(0)), 0)));
    let sy = || st(StmtKind::Assign(whole(1), leaf(ty_e(E_))));
    let body = |w: Vec<Stmt>| vec![lq_(0), named(), in_c_(0, w)];
    assert_eq!(verify(&gn(1, body(vec![]))), Ok(()));
    assert_eq!(verify(&gn(1, body(vec![wh(vec![])]))), Ok(()));
    let leaked = "the local `q0` left where the function returns where a path may leave it live";
    for w in [vec![sy()], vec![poke_(y())], vec![wh(vec![sy()])], vec![wh(vec![poke_(y())])]] {
        let text = format!("{w:?}");
        let err = verify(&gn(1, body(w))).expect_err(&text);
        assert!(err.rule == Rule::V11 && err.message == leaked, "{text}: {err}");
    }
}

/// The Core lowered from sources of each kind of owned local (the probes
/// of the design of U3a and of its advisor) passes V-11 in both forms.
#[test]
fn v11_accepts_the_core_lowered_of_every_kind_of_owned_local() {
    for src in [PROBE_K, PROBE_B, PROBE_C, PROBE_E] {
        for m in [super::core(src), super::core_unnormalized(src)] {
            let form = m.form;
            assert_eq!(crate::verify::verify_form(&m, form), Ok(()), "{form:?}");
        }
    }
}

/// W8-04 U6-1: the Core lowered of the general `match` (its tests of tags
/// under `&&`s, a literal compared too, the arms that fall to the next),
/// of `?`, of the parts of a `let` and of the overwrites, of the owned `for`
/// and of the loops (the values of the net of U6/t), and of the arms of
/// W8-06 R-588 and R-590, passes V-11 in both forms.
#[test]
fn v11_accepts_the_core_lowered_of_the_general_match_and_try() {
    for src in [
        include_str!("../../../../tests/spec/values/owned_match_arms_run.onsa"),
        include_str!("../../../../tests/spec/values/owned_exits_parts_run.onsa"),
        include_str!("../../../../tests/spec/values/owned_for_paths_run.onsa"),
        include_str!("../../../../tests/spec/values/owned_loops_run.onsa"),
        // W8-06 R-588 and R-590: choices of different outer variants, the arms of a `FixedStr`.
        include_str!("../../../../tests/spec/control/pattern_choice_outer_variants_values.onsa"),
        include_str!("../../../../tests/spec/control/pattern_fixedstr_owned_values.onsa"),
    ] {
        for m in [super::core(src), super::core_unnormalized(src)] {
            let form = m.form;
            assert_eq!(crate::verify::verify_form(&m, form), Ok(()), "{form:?}");
        }
    }
}

/// The probe of the design: each kind of owned local (memo 1.1).
const PROBE_K: &str = r#"pub struct H {
  b: Buf[F32],
  n: U32,
}

fn take(move b: Buf[F32]) -> U32 uses {Alloc} {
  b.len()
}

fn mk(n: U32) -> Buf[F32] uses {Alloc} {
  Buf.zeroed(n)
}

fn mkh(n: U32) -> H uses {Alloc} {
  H { b: mk(n), n: n }
}

fn eat_ref(h: H) -> U32 {
  h.n
}

fn param_move(move b: Buf[F32]) -> U32 uses {Alloc} {
  take(move b)
}

fn owned_let(n: U32) -> U32 uses {Alloc} {
  let a = mk(n)
  let b = move a
  b.len()
}

fn arm_temp(c: Bool, n: U32, xs: Span[F32]) -> U32 uses {Alloc} {
  len_of(if c { mk(n) } else { xs })
}

fn len_of(s: Span[F32]) -> U32 {
  s.len()
}

fn mixed(c: Bool, n: U32, h2: H) -> U32 uses {Alloc} {
  eat_ref(if c { mkh(n) } else { h2 })
}

fn two_tails(c: Bool, h1: H, h2: H) -> U32 {
  let t = if c { h1.b } else { h2.b }
  t.len()
}

fn borrow_bind(h: H) -> U32 {
  let y = h.b
  y.len()
}

fn hoist(c: Bool, n: U32) -> U32 uses {Alloc} {
  (if c { mkh(n).b } else { Buf.zeroed(2) }).len()
}

fn cond_move(c: Bool, n: U32) -> U32 uses {Alloc} {
  let b = mk(n)
  var r: U32 = 0
  if c {
    r = take(move b)
  }
  r
}

fn loop_remake(n: U32) -> U32 uses {Alloc} {
  var b = mk(n)
  var i = take(move b)
  while i < n {
    b = mk(i)
    i = i + take(move b)
  }
  i
}

fn lit_true(n: U32) -> U32 uses {Alloc} {
  let b = mk(n)
  var r: U32 = 0
  while true {
    r = take(move b)
    break
  }
  r
}

fn temp_arg(n: U32) -> U32 uses {Alloc} {
  mk(n).len()
}

fn norm_temp(n: U32) -> U32 uses {Alloc} {
  take(mk(n)) + take(mk(n + 1))
}

test "t" {
  assert owned_let(3) == 3
}

fn hoist_loop(n: U32, xs: Span[F32]) -> U32 uses {Alloc} {
  var t: U32 = 0
  for i in 0..<n {
    t = t + len_of(if i > 2 { mk(n) } else { xs })
  }
  t
}
"#;

/// The advisor's probe: `hoisted` and owned arms, a guard, jumps of a condition, a reassignment.
const PROBE_B: &str = r#"pub struct H { b: Buf[F32], n: U32 }
fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
fn take(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }
fn mkh(n: U32) -> H uses {Alloc} { H { b: Buf.zeroed(n), n: n } }
fn eat(move h: H) -> Bool uses {Alloc} { h.n > 0 }
fn eat_ref(h: H) -> U32 { h.n }
fn eatn(move h: H) -> U32 uses {Alloc} { h.n }
fn len_of(xs: Span[F32]) -> U32 { xs.len() }
fn keep[T: ?Dup](move a: T, c: Bool) -> U32 uses {Alloc} { if c { 1 } else { 0 } }

pub fn hoist_loop(c: Bool, n: U32, xs: [F32; 4]) -> U32 uses {Alloc} {
  var s: U32 = 0
  for _ in 0..<3 {
    s = s + len_of(if c { mk(n) } else { xs })
  }
  s
}

pub fn hoist_buf(c: Bool, n: U32) -> U32 uses {Alloc} {
  var s: U32 = 0
  for _ in 0..<3 {
    s = s + (if c { mkh(n).b } else { Buf.zeroed(2) }).len()
  }
  s
}

pub fn owned_arm(c: Bool, n: U32, h2: H) -> U32 uses {Alloc} {
  var s: U32 = 0
  while s < n {
    s = s + eat_ref(if c { mkh(n) } else { h2 }) + 1
  }
  s
}

pub fn shown(n: U32) uses {Alloc} {
  let h = mkh(n)
  assert h.n == eatn(move h)
}

pub fn shown2(n: U32) uses {Alloc} {
  let h = mkh(n)
  let k = mk(n)
  assert h.b.len() == take(move k)
  assert eat(move h)
}

pub fn andmove(c: Bool, n: U32) -> Bool uses {Alloc} {
  let h = mkh(n)
  c && eat(move h)
}

pub fn guard(n: U32) -> U32 uses {Alloc} {
  let o = Some(mk(n))
  var r: U32 = 0
  match move o {
    Some(b) if n > 2 => { r = take(move b) },
    Some(b) => { r = take(move b) + 1 },
    None => { r = 0 },
  }
  r
}

pub fn while_cond(c: Bool, n: U32, xs: [F32; 4]) -> U32 uses {Alloc} {
  var i: U32 = 0
  while len_of(if c { mk(n) } else { xs }) > i {
    i = i + 1
    if i > 7 { continue }
    let t = mk(i)
    if t.len() > 5 { break }
  }
  i
}

pub fn reassign(n: U32) -> U32 uses {Alloc} {
  var b = mk(n)
  var i = take(move b)
  while i < n {
    b = mk(i)
    i = i + take(move b)
    b = mk(i)
  }
  i
}

pub fn generic(n: U32) -> U32 uses {Alloc} {
  keep(mk(n), true) + keep(n, false)
}

pub fn two_tails(c: Bool, h1: H, h2: H) -> U32 {
  let t = if c { h1.b } else { h2.b }
  t.len()
}
"#;

/// The advisor's probe: a read before a move in one expression, a return, a `let` of a move, `inout`.
const PROBE_C: &str = r#"pub struct H { b: Buf[F32], n: U32 }
pub struct G { h: H, k: U32 }
fn mkh(n: U32) -> H uses {Alloc} { H { b: Buf.zeroed(n), n: n } }
fn eatn(move h: H) -> U32 uses {Alloc} { h.n }
fn two(a: U32, b: U32) -> U32 { a + b }
fn three(h: H, b: U32) -> U32 { h.n + b }
fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
fn take(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }

pub fn bin(n: U32) -> U32 uses {Alloc} {
  let h = mkh(n)
  h.n + eatn(move h)
}

pub fn lit(n: U32) -> (U32, U32) uses {Alloc} {
  let h = mkh(n)
  (h.n, eatn(move h))
}

pub fn idx(n: U32, xs: [U32; 4]) -> U32 uses {Alloc} {
  let h = mkh(n)
  xs[h.n] + eatn(move h)
}

pub fn cmp(n: U32) -> Bool uses {Alloc} {
  let h = mkh(n)
  h.b.len() == eatn(move h)
}

pub fn ret_local(n: U32) -> H uses {Alloc} {
  let h = mkh(n)
  if n > 3 { return h }
  let g = mkh(n + 1)
  g
}

pub fn letmove(n: U32) -> U32 uses {Alloc} {
  let a = mk(n)
  let b = move a
  let c = if n > 2 { move b } else { mk(1) }
  take(move c)
}

pub fn arr(n: U32) -> U32 uses {Alloc} {
  var hs = [mkh(n), mkh(n)]
  hs[0] = mkh(3)
  hs[1].b = mk(2)
  hs[0].n + hs[1].b.len()
}

pub fn inout_field(inout h: H, n: U32) uses {Alloc} {
  h.b = mk(n)
  h = mkh(n)
}

pub fn labeled(n: U32) -> U32 uses {Alloc} {
  let b = mk(n)
  var r: U32 = 0
  var i: U32 = 0
  while i < n {
    var j: U32 = 0
    while j < n {
      if j == 2 {
        r = take(move b)
        return r
      }
      j = j + 1
    }
    i = i + 1
  }
  r
}
"#;

/// The advisor's probe: the state of a flow and a value moved by a `match` or a `for`, assigned again.
const PROBE_E: &str = r#"flow cnt() -> F32 at sample {
  let n = prev~(^n) + 1.0
  n
}
fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
fn take(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }

fn ticks(st: cnt.State) -> U32 { 1 }

pub fn state_reassign(n: U32) -> U32 {
  var st = cnt.init(8.0)
  var i: U32 = 0
  while i < n {
    st = cnt.init(16.0)
    i = i + 1
  }
  st = cnt.init(4.0)
  i + ticks(st)
}

pub fn match_reassign(n: U32) -> U32 uses {Alloc} {
  var o = Some(mk(n))
  var r: U32 = 0
  match move o {
    Some(b) => { r = take(move b) },
    None => { r = 0 },
  }
  o = Some(mk(2))
  match move o {
    Some(b) => { r = r + take(move b) },
    None => {},
  }
  r
}

pub fn for_reassign(n: U32) -> U32 uses {Alloc} {
  var xs = [mk(n), mk(n)]
  var r: U32 = 0
  for b in move xs {
    r = r + take(move b)
  }
  xs = [mk(1), mk(2)]
  for b in move xs {
    r = r + take(move b)
  }
  r
}
"#;

fn cont(n: u32) -> Stmt {
    st(StmtKind::Continue(n))
}

fn brk(n: u32) -> Stmt {
    st(StmtKind::Break(n))
}

/// A `while` whose condition runs `stmts` first.
fn wc(stmts: Vec<Stmt>, b: Vec<Stmt>) -> Stmt {
    st(StmtKind::While(wc_cond(stmts), blk(b)))
}

/// A condition that runs `stmts` first.
fn wc_cond(stmts: Vec<Stmt>) -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Block(Block { stmts, value: Some(Box::new(some())) }))
}

/// The turns of a loop (memo 6.1, 14 to 20, and the head required by a `let`
/// and a `return`, and a `while` not `true` that leaves by its condition).
#[test]
fn v11_rejects_what_a_later_turn_of_a_loop_breaks() {
    let a = || whole(A);
    let may = "the local `a` read where a path may have moved or dropped it";
    let cases: Vec<(Vec<Stmt>, &str)> = vec![
        // 14: a move of a local defined before, in its second turn.
        (vec![l(A), wh(vec![m(a())])], "the local `a` moved where a path may have moved or dropped it"),
        // 15: moved in the body, read by the condition.
        (vec![l(A), wc(vec![u(A)], vec![i(a())])], may),
        // 16: read past a loop that may move it.
        (vec![l(A), wh(vec![if_(vec![i(a())], vec![i(a()), s(a())])]), u(A)], may),
        // 17: dropped before a `continue`, read at the top of the body.
        (vec![l(A), wh(vec![u(A), if_(vec![d(a()), cont(0)], vec![])])], may),
        // 18: moved before a `break 1` of an inner loop, read past the outer one.
        (vec![l(A), wh(vec![wh(vec![if_(vec![m(a()), brk(1)], vec![])])]), u(A)], may),
        // 19: a `continue 1` takes a move to the head of the outer loop.
        (vec![l(A), wh(vec![u(A), wh(vec![if_(vec![m(a()), cont(1)], vec![])])])], may),
        // 20: moved in an inner loop, read in the next turn of the outer one.
        (vec![l(A), wh(vec![u(A), wh(vec![if_(vec![m(a()), brk(0)], vec![])])])], may),
        // A `let` of a local defined before the loop, live in the head.
        (vec![l(A), wh(vec![l(A)])], "the local `a` defined by a `let` while it is live"),
        // An `inout` parameter dropped in a turn before one that returns.
        (
            vec![wh(vec![if_(vec![ret()], vec![]), i(whole(X))])],
            "the local `x` given back `inout` where a path may have moved or dropped it",
        ),
        // A `while` not `true` leaves by its condition too, at the head of a later turn.
        (vec![l(A), m(a()), wh(vec![s(a()), if_(vec![brk(0)], vec![]), m(a())]), u(A)], may),
    ];
    for (stmts, message) in cases {
        rejected(&g(stmts, &[]), message);
    }
    // At the node of the requirement, not of the loop.
    let at = Span::new(FileId(0), 7, 9);
    let read = st(StmtKind::Expr(Expr::new(tys().h, at, ExprKind::Local(LocalId(A)))));
    let err = verify(&g(vec![l(A), wh(vec![wh(vec![read]), d(a())])], &[])).expect_err("read");
    assert_eq!((err.rule, err.span, err.message.as_str()), (Rule::V11, Some(at), may));
}

/// The turns of a loop that leave a local live where it is used (memo 6.2).
#[test]
fn v11_accepts_the_turns_of_a_loop_that_keep_a_local_live() {
    let a = || whole(A);
    let accepted: Vec<Vec<Stmt>> = vec![
        // Moved before the loop, made again and moved in it; moved on a path before it.
        vec![l(A), m(a()), wh(vec![s(a()), m(a())])],
        vec![l(A), if_(vec![m(a())], vec![]), wh(vec![i(a()), s(a()), m(a())])],
        // Made again before a `continue`.
        vec![l(A), wh(vec![m(a()), if_(vec![s(a()), cont(0)], vec![]), s(a())]), u(A)],
        // A `while true` leaves by its `break`s alone, past a later turn too (decision 1, 8).
        vec![l(A), m(a()), wt(vec![s(a()), if_(vec![brk(0)], vec![]), m(a())]), u(A)],
        // Three deep: made again in the inner loops, moved in the outer one.
        vec![l(A), wh(vec![m(a()), wt(vec![wt(vec![s(a()), brk(0)]), brk(0)])]), u(A)],
        // No path goes on past a `return` in the loop.
        vec![l(A), wh(vec![u(A), if_(vec![m(a()), ret()], vec![])]), u(A)],
        // Defined in the body: each turn, a `continue` and a `break` leave it undefined (R9, R10).
        vec![wh(vec![l(A), if_(vec![d(a()), cont(0)], vec![]), m(a())])],
        vec![wh(vec![l(A), wh(vec![if_(vec![d(a()), cont(1)], vec![]), brk(0)]), d(a())])],
        // A requirement of the head of an inner loop is of the head of the outer one.
        vec![l(A), wh(vec![wh(vec![wh(vec![u(A)])]), m(a()), s(a())]), d(a())],
    ];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&g(stmts, &[])), Ok(()), "{text}");
    }
}

/// 200 loops in one another, each moving and making again a local of the
/// outermost, the innermost reading it: each requirement sent is checked
/// once by loop it is sent past (memo 4.3).
#[test]
fn v11_checks_a_requirement_of_200_loops_deep_once_each() {
    let deep = |remade: bool| {
        let mut body = vec![u(A)];
        for _ in 0..200 {
            let mut outer = vec![wh(body), m(whole(A))];
            outer.extend(remade.then(|| s(whole(A))));
            body = outer;
        }
        g(vec![l(A), wh(body)], &[])
    };
    let (ok, bad) = onsa_diag::stack::spawn("v11", move || (verify(&deep(true)), verify(&deep(false))))
        .expect("thread")
        .join()
        .expect("joined");
    assert_eq!(ok, Ok(()));
    assert!(bad.is_err_and(|e| e.rule == Rule::V11 && e.message.starts_with("the local `a` read where a path")));
}

use super::alias_flow_tests::{Gen, N, parse};

const LIVE: u8 = 1;
const GONE: u8 = 2;
const UNDEF: u8 = 4;

/// The numbers of `b` and `e` among the locals of `g`, and how many: of one
/// word of bits, and of `b` and `e` in other words than the first.
const LAYOUTS: [([u32; 2], usize); 3] = [([0, 1], 2), ([63, 64], 130), ([64, 129], 130)];

/// The Core of a text (`alias_flow_tests.rs`): `b`, local 0 of the text,
/// a `move` parameter of `H`; `e`, local 1 (`u2`, `l2`, …), one of `H`;
/// at the numbers `ids`, the others of `H` unused; the variables of the
/// `for`s past them.
struct Text {
    ids: [u32; 2],
    h: CTy,
    locals: Vec<Local>,
}

impl Text {
    fn stmts(&mut self, ns: &[N]) -> Vec<Stmt> {
        ns.iter().map(|x| self.stmt(x)).collect()
    }

    fn stmt(&mut self, x: &N) -> Stmt {
        let cond = |t: &mut Text, c: &[N]| {
            let stmts = t.stmts(c);
            Expr::new(Types::BOOL, sp(), ExprKind::Block(Block { stmts, value: Some(Box::new(some())) }))
        };
        let read = |t: &Text, k: usize| Expr::new(t.h, sp(), ExprKind::Local(LocalId(t.ids[k])));
        let panic = |shown: Vec<Expr>| {
            let origin = if shown.is_empty() { PanicOrigin::Panic } else { PanicOrigin::Assert };
            st(StmtKind::Expr(Expr::new(Types::UNIT, sp(), ExprKind::Panic { msg: MsgId(0), origin, shown })))
        };
        match x {
            N::U => st(StmtKind::Expr(read(self, 0))),
            N::O(op, k) => {
                let (k, id) = (usize::from(*k), self.ids[usize::from(*k)]);
                let at = || leaf(tys().h);
                match op {
                    'm' => st(StmtKind::Expr(Expr::new(self.h, sp(), ExprKind::Move(whole(id))))),
                    'd' => d(whole(id)),
                    'i' => i(whole(id)),
                    's' => st(StmtKind::Assign(whole(id), at())),
                    'l' => st(StmtKind::Let(LocalId(id), at())),
                    'p' => panic(vec![read(self, k), read(self, k)]),
                    _ => st(StmtKind::Expr(read(self, k))),
                }
            }
            N::B => brk(0),
            N::C => cont(0),
            N::B1 => brk(1),
            N::C1 => cont(1),
            N::J(b, n) => st(if *b { StmtKind::Break(u32::from(*n)) } else { StmtKind::Continue(u32::from(*n)) }),
            N::R => ret(),
            N::P => panic(Vec::new()),
            N::Lv => st(StmtKind::Leave(None)),
            N::If(a, b) => if_(self.stmts(a), self.stmts(b)),
            N::IfC(c, a, b) => st(StmtKind::If(cond(self, c), blk(self.stmts(a)), blk(self.stmts(b)))),
            N::Wh(b) => wh(self.stmts(b)),
            N::Wt(b) => wt(self.stmts(b)),
            N::Wc(c, b) => st(StmtKind::While(cond(self, c), blk(self.stmts(b)))),
            N::Fo(b) => {
                let local = LocalId(self.locals.len() as u32);
                self.locals.push(Local::value("i", Types::U32));
                st(StmtKind::for_excluded(local, n(0), n(2), blk(self.stmts(b))))
            }
            N::Ex(arms) => ex(arms.iter().map(|a| self.stmts(a)).collect()),
            N::Lg(a) => lg(self.stmts(a)),
            N::W | N::X | N::A => panic!("no form of V-11 `{x:?}`"),
        }
    }
}

/// Whether V-11 accepts the body `ns` of `g(move b: H)`, of the locals
/// `layout` (`LAYOUTS`), in `m` (the module, `g` added and taken out);
/// another rule broken is the text's error.
fn takes(m: &mut Module, ns: &[N], (ids, count): ([u32; 2], usize)) -> bool {
    let h = tys().h;
    let mut t = Text { ids, h, locals: (0..count).map(|_| Local::value("_", h)).collect() };
    (t.locals[ids[0] as usize].name, t.locals[ids[1] as usize].name) = ("b".into(), "e".into());
    let body = t.stmts(ns);
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "g".into(),
        params: vec![Param { local: LocalId(ids[0]), mode: Mode::Move, ty: h }],
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals: t.locals,
        body: Some(blk(body)),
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
    let r = verify(m);
    m.fns.pop();
    match r {
        Ok(()) => true,
        Err(e) if e.rule == Rule::V11 => false,
        Err(e) => panic!("{ns:?}: {e}"),
    }
}

/// The states of `b` and `e` of the paths at a point (`LIVE`, `GONE`,
/// `UNDEF`); of no path, `[0, 0]`.
type S = [u8; 2];

const NONE: S = [0, 0];

fn or(a: S, b: S) -> S {
    [a[0] | b[0], a[1] | b[1]]
}

/// Of the jumps, by the bodies of loops they are past (up to 3).
type Js = [S; 4];

fn ors(a: Js, b: Js) -> Js {
    std::array::from_fn(|i| or(a[i], b[i]))
}

/// The states of the paths that go on, that break and that continue, and that leave.
#[derive(Default)]
struct Out {
    on: S,
    brk: Js,
    cont: Js,
    lv: S,
}

/// The run of the paths: `bad` if one breaks a requirement; each loop run
/// up to `turns` times each time it is entered.
struct Paths {
    bad: bool,
    turns: u32,
}

impl Paths {
    /// The paths of the block `ns` from `s`, `e` seen (defined before it)
    /// when `seen`: of a block that defines it, it is undefined past it.
    fn run(&mut self, ns: &[N], s: S, seen: bool) -> Out {
        let (mut o, mut defined) = (Out { on: s, ..Out::default() }, seen);
        for x in ns {
            let r = self.step(x, o.on, defined);
            defined |= matches!(x, N::O('l', 1));
            (o.on, o.brk, o.cont, o.lv) = (r.on, ors(o.brk, r.brk), ors(o.cont, r.cont), or(o.lv, r.lv));
        }
        if defined && !seen {
            // The local of the block is not live where its scope closes, nor on a jump out of it.
            let outs = o.brk.iter().chain(&o.cont).chain([&o.on, &o.lv]);
            self.bad |= outs.fold(0, |b, s| b | s[1]) & LIVE != 0;
            let undef = |s: S| if s == NONE { s } else { [s[0], UNDEF] };
            (o.on, o.lv) = (undef(o.on), undef(o.lv));
            for s in o.brk.iter_mut().chain(&mut o.cont) {
                *s = undef(*s);
            }
        }
        o
    }

    fn step(&mut self, x: &N, mut s: S, seen: bool) -> Out {
        let on = |on| Out { on, ..Out::default() };
        let jump = |brk: bool, n: usize| {
            let mut js = [NONE; 4];
            js[n] = s;
            if brk { Out { brk: js, ..Out::default() } } else { Out { cont: js, ..Out::default() } }
        };
        let op = match x {
            N::U => Some(('u', 0)),
            N::O(op, k) => Some((*op, usize::from(*k))),
            _ => None,
        };
        if let Some((op, k)) = op {
            if s != NONE {
                let (need, next) = match op {
                    'm' | 'd' => (LIVE, GONE),
                    'i' => (!0, GONE),
                    's' => (GONE | UNDEF, LIVE),
                    'l' => (GONE | UNDEF, LIVE),
                    _ => (LIVE, s[k]),
                };
                self.bad |= s[k] & !need != 0;
                s[k] = next;
            }
            return on(if op == 'p' { NONE } else { s });
        }
        match x {
            N::B => jump(true, 0),
            N::C => jump(false, 0),
            N::B1 => jump(true, 1),
            N::C1 => jump(false, 1),
            N::J(b, n) => jump(*b, usize::from(*n)),
            // Nor any where the function returns.
            N::R => {
                self.bad |= (s[0] | s[1]) & LIVE != 0;
                on(NONE)
            }
            N::P => on(NONE),
            N::Lv => Out { lv: s, ..Out::default() },
            N::If(a, b) => {
                let (a, b) = (self.run(a, s, seen), self.run(b, s, seen));
                Out { on: or(a.on, b.on), brk: ors(a.brk, b.brk), cont: ors(a.cont, b.cont), lv: or(a.lv, b.lv) }
            }
            N::IfC(c, a, b) => {
                let rc = self.run(c, s, seen);
                let (a, b) = (self.run(a, rc.on, seen), self.run(b, rc.on, seen));
                Out {
                    on: or(a.on, b.on),
                    brk: ors(rc.brk, ors(a.brk, b.brk)),
                    cont: ors(rc.cont, ors(a.cont, b.cont)),
                    lv: or(rc.lv, or(a.lv, b.lv)),
                }
            }
            N::Lg(a) => {
                let r = self.run(a, s, seen);
                Out { on: or(s, r.on), ..r }
            }
            N::Ex(arms) => {
                let (mut o, mut rest) = (Out::default(), s);
                for a in arms {
                    let r = self.run(a, rest, seen);
                    (o.brk, o.cont, o.lv, rest) = (ors(o.brk, r.brk), ors(o.cont, r.cont), or(o.lv, r.lv), r.on);
                }
                Out { on: or(o.lv, rest), brk: o.brk, cont: o.cont, lv: NONE }
            }
            N::Wh(b) | N::Wt(b) | N::Fo(b) => self.looped(x, &[], b, s, seen),
            N::Wc(c, b) => self.looped(x, c, b, s, seen),
            _ => panic!("no form of V-11 `{x:?}`"),
        }
    }

    /// A loop `x` of the condition statements `c` and the body `b`.
    fn looped(&mut self, x: &N, c: &[N], b: &[N], s: S, seen: bool) -> Out {
        let mut o = Out::default();
        let mut head = s;
        for turn in 0..=self.turns {
            let r = self.run(c, head, seen);
            (o.brk, o.cont) = (ors(o.brk, r.brk), ors(o.cont, r.cont));
            if !matches!(x, N::Wt(_)) {
                o.on = or(o.on, r.on);
            }
            if turn == self.turns {
                break;
            }
            let r = self.run(b, r.on, seen);
            o.on = or(o.on, r.brk[0]);
            // Past this body: of the loops around.
            for i in 0..3 {
                (o.brk[i], o.cont[i]) = (or(o.brk[i], r.brk[i + 1]), or(o.cont[i], r.cont[i + 1]));
            }
            head = or(r.on, r.cont[0]);
        }
        o
    }
}

/// Whether a path of `ns` breaks a requirement, each loop run up to `turns` times.
fn breaks(ns: &[N], turns: u32) -> bool {
    let mut p = Paths { bad: false, turns };
    let end = p.run(ns, [LIVE, UNDEF], false).on;
    p.bad || (end[0] | end[1]) & LIVE != 0
}

/// Of `ns`, with the drops the lowering places (decision 2 of W8-04 U6),
/// each where `keep()`: `i` of `b` before a `return` and at the end of the
/// body, of `e` before a `return` and a jump out of the block of its `let`
/// and at its end, and of each before an assignment of it.
fn seal(ns: &[N], keep: &mut dyn FnMut() -> bool) -> Vec<N> {
    let mut out = sealed(ns, None, keep);
    out.extend(keep().then_some(N::O('i', 0)));
    out
}

/// A block of `ns`, `e` defined around it when `e` is given: the loops and
/// the `Exits` entered since the block of its `let`.
fn sealed(ns: &[N], mut e: Option<(u8, u8)>, keep: &mut dyn FnMut() -> bool) -> Vec<N> {
    let (mut out, mut own) = (Vec::new(), false);
    for x in ns {
        let inner = |k: &mut dyn FnMut() -> bool, ns: &[N], loops: u8, exits: u8| {
            sealed(ns, e.map(|(l, x)| (l + loops, x + exits)), k)
        };
        let leaves = match *x {
            N::R => [e.is_some(), true],
            N::O('s', k) => [k == 1, k == 0],
            N::B | N::C => [e.is_some_and(|(l, _)| l == 0), false],
            N::B1 | N::C1 => [e.is_some_and(|(l, _)| l <= 1), false],
            N::J(_, n) => [e.is_some_and(|(l, _)| l <= n), false],
            N::Lv => [e.is_some_and(|(_, x)| x == 0), false],
            _ => [false, false],
        };
        for (k, at) in [(1, leaves[0]), (0, leaves[1])] {
            out.extend((at && keep()).then_some(N::O('i', k)));
        }
        out.push(match x {
            N::If(a, b) => N::If(inner(keep, a, 0, 0), inner(keep, b, 0, 0)),
            N::IfC(c, a, b) => N::IfC(inner(keep, c, 0, 0), inner(keep, a, 0, 0), inner(keep, b, 0, 0)),
            N::Wh(b) => N::Wh(inner(keep, b, 1, 0)),
            N::Wt(b) => N::Wt(inner(keep, b, 1, 0)),
            N::Fo(b) => N::Fo(inner(keep, b, 1, 0)),
            N::Wc(c, b) => N::Wc(inner(keep, c, 0, 0), inner(keep, b, 1, 0)),
            N::Ex(arms) => N::Ex(arms.iter().map(|a| inner(keep, a, 0, 1)).collect()),
            N::Lg(a) => N::Lg(inner(keep, a, 0, 0)),
            N::O('l', 1) if e.is_none() => {
                (e, own) = (Some((0, 0)), true);
                N::O('l', 1)
            }
            _ => x.clone(),
        });
    }
    // A `Leave` ends its arm: no path goes on past a jump.
    let ends = matches!(ns.last(), Some(N::R | N::P | N::Lv | N::B | N::C | N::B1 | N::C1 | N::J(..)));
    if own && !ends && keep() {
        out.push(N::O('i', 1));
    }
    out
}

/// Bodies of `b` and `e` made from a fixed seed, `e` used where its `let`
/// is seen; `loops`, the bodies of loops around. The arms made that fall through.
struct Make(Gen, u32);

impl Make {
    fn below(&mut self, n: u64) -> u64 {
        self.0.below(n)
    }

    /// An operation of `b`, or of `e` when `seen`.
    fn op(&mut self, seen: bool) -> N {
        let k = self.below(if seen { 16 } else { 8 }) as usize;
        match ['u', 'u', 'm', 'd', 'i', 's', 's', 'l'][k % 8] {
            'u' if k < 8 => N::U,
            op => N::O(op, u8::from(k >= 8)),
        }
    }

    /// A `break` or a `continue` past `min` bodies or more (up to 3), of the `loops` around.
    fn jump(&mut self, loops: u32, min: u32) -> Option<N> {
        let far = self.below(2) == 0;
        let n = if far {
            loops.saturating_sub(1)
        } else {
            min + self.below(u64::from(loops.saturating_sub(min)).max(1)) as u32
        };
        let n = n.clamp(min, 3);
        (n < loops).then(|| match (self.below(2) == 0, n) {
            (true, 0) => N::B,
            (false, 0) => N::C,
            (true, 1) => N::B1,
            (false, 1) => N::C1,
            (b, n) => N::J(b, n as u8),
        })
    }

    /// Up to 3 statements of depth up to `depth` (as `alias_flow_tests.rs`
    /// makes them), the `let` of `e` among them.
    fn stmts(&mut self, depth: u32, loops: u32, mut seen: bool) -> Vec<N> {
        (0..self.below(4)).map(|_| self.stmt(depth, loops, &mut seen)).collect()
    }

    fn stmt(&mut self, depth: u32, loops: u32, seen: &mut bool) -> N {
        let k = self.below(if depth == 0 { 14 } else { 26 });
        let sn = *seen;
        match k {
            0..8 => self.op(sn),
            8 | 9 => {
                *seen = true;
                if sn { self.op(true) } else { N::O('l', 1) }
            }
            10 => N::R,
            11 if self.below(2) == 0 => N::P,
            11 => N::O('p', u8::from(sn && self.below(2) == 0)),
            12 | 13 => self.jump(loops, 0).unwrap_or_else(|| self.op(sn)),
            14 => N::If(self.stmts(depth - 1, loops, sn), self.stmts(depth - 1, loops, sn)),
            15 => N::IfC(self.cond(loops, 0, sn), self.stmts(depth - 1, loops, sn), self.stmts(depth - 1, loops, sn)),
            16 | 17 => N::Wh(self.stmts(depth - 1, loops + 1, sn)),
            18 => N::Wt(self.stmts(depth - 1, loops + 1, sn)),
            19 => N::Fo(self.stmts(depth - 1, loops + 1, sn)),
            20 => N::Wc(self.cond(loops, 0, sn), self.stmts(depth - 1, loops + 1, sn)),
            21 | 22 => N::Ex((0..1 + self.below(3)).map(|_| self.arm(depth - 1, loops, sn)).collect()),
            // `while true { head; if !c { break }; body }`, its jumps past it (`order/cond.rs`).
            23 | 24 if loops > 0 => {
                let head = [self.cond(loops + 1, 1, sn), vec![N::If(vec![N::B], Vec::new())]];
                N::Wt([head.concat(), self.stmts(depth - 1, loops + 1, sn)].concat())
            }
            _ => N::Lg(self.lg(sn)),
        }
    }

    fn lg(&mut self, seen: bool) -> Vec<N> {
        (0..self.below(3)).map(|_| if self.below(4) == 0 { N::P } else { self.op(seen) }).collect()
    }

    /// An arm as the lowering makes it (`alias_flow_tests.rs`), or one that falls through.
    fn arm(&mut self, depth: u32, loops: u32, seen: bool) -> Vec<N> {
        let mut body = self.stmts(depth, loops, seen);
        let ends = matches!(body.last(), Some(N::R | N::P | N::B | N::C | N::B1 | N::C1 | N::J(..) | N::O('p', _)));
        if !ends && self.below(4) != 0 {
            body.push(N::Lv);
        } else if !ends {
            self.1 += 1;
        }
        match self.below(3) {
            0 => body,
            1 => vec![N::If(body, Vec::new())],
            _ => vec![N::IfC(self.cond(loops, 0, seen), body, Vec::new())],
        }
    }

    /// The statements of a condition: its jumps past `min` bodies or more
    /// of the `loops` around, an `Exits`, a `Logic`.
    fn cond(&mut self, loops: u32, min: u32, seen: bool) -> Vec<N> {
        (0..self.below(3))
            .map(|_| match self.below(8) {
                0 | 1 => self.jump(loops, min).map_or_else(|| self.op(seen), |j| N::If(vec![j], Vec::new())),
                2 => N::Ex((0..1 + self.below(2)).map(|_| self.arm(0, loops, seen)).collect()),
                3 => N::Lg(self.lg(seen)),
                _ => self.op(seen),
            })
            .collect()
    }
}

/// The forms of the text, and the reference of the paths agrees on them.
#[test]
fn v11_reads_the_turns_of_the_text() {
    let rows: &[(&str, bool)] = &[
        ("wh { m s }", true),
        ("wh { m }", false),
        ("m wh { s m }", true),
        ("m wh { s m } u", false),
        ("m wt { s if { b } { } m } u", true),
        ("wh { u if { d c } { } }", false),
        ("wh { u if { d s c } { } }", true),
        ("wh { wh { if { m b1 } { } } } u", false),
        ("wh { u wh { if { m c1 } { } } }", false),
        ("wh { u wh { if { m b } { } } }", false),
        // A jump out of a loop carries the head of a later turn of it.
        ("wt { wh { if { b1 } { } i } s } u", false),
        ("wt { wh { if { b1 } { } i s } s } u", true),
        ("wh { l2 if { c } { } m2 }", true),
        ("wh { l2 wh { if { c1 } { } b } d2 }", true),
        ("wh { l2 if { b } { } m2 } l2", true),
        ("l2 wh { l2 }", false),
        ("l2 wh { m2 l2 }", true),
        ("fo { if { m s } { s } }", true),
        ("fo { if { m } { } }", false),
        ("ex [ ? { m } _ { u } ]", true),
        ("ex [ | { if { m } { } } _ { u } ]", false),
        // An `Exits` in an arm of another, left by a path: no path reaches past the outer one.
        ("ex [ | { ex [ | { if { lv } { } } ] } | { i p } ] u", true),
        ("ex [ | { if { m lv } { } } | { ex [ | { } ] p } ] u", false),
        ("wh { ex [ ? { m c } _ { } ] u }", false),
        ("wh { ex [ ? { m s c } _ { } ] u }", true),
        ("wc { u } { i }", false),
        ("wh { wc { if { b } { } } { m } } u", false),
    ];
    let mut m = g(vec![], &[]);
    m.fns.pop();
    for &(text, want) in rows {
        let ns = seal(&parse(text), &mut || true);
        assert_eq!((takes(&mut m, &ns, LAYOUTS[0]), !breaks(&ns, 2)), (want, want), "`{text}`");
    }
}

/// V-11 against the reference of the paths ([`Paths`]), on 3000 bodies of
/// a fixed seed in each of `LAYOUTS`: each accepted exactly when no path
/// breaks a requirement, each loop run up to twice each time it is entered
/// (memo 4.1, its last paragraph). Of them, some are so by a later turn
/// alone, some jump past two bodies or more, some have an arm that falls
/// through, a `panic` that shows a local.
#[test]
fn v11_is_the_reference_of_the_paths() {
    let mut g_ = Make(Gen(0x5eed_0011), 0);
    let mut m = g(vec![], &[]);
    m.fns.pop();
    let (mut rejected, mut later, mut of_e, mut forms) = (0, 0, [0, 0], [0; 3]);
    for layout in LAYOUTS {
        for _ in 0..3000 {
            let mut seen = false;
            let ns: Vec<N> = (0..1 + g_.below(4)).map(|_| g_.stmt(4, 0, &mut seen)).collect();
            let ns = seal(&ns, &mut || g_.below(8) != 0);
            let bad = breaks(&ns, 2);
            assert_eq!(takes(&mut m, &ns, layout), !bad, "{layout:?} {ns:?}");
            rejected += u32::from(bad);
            later += u32::from(bad != breaks(&ns, 1));
            if seen {
                of_e[usize::from(bad)] += 1;
            }
            let text = format!("{ns:?}");
            let falls = std::mem::take(&mut g_.1);
            for (n, f) in forms.iter_mut().zip([text.contains("J("), falls > 0, text.contains("O('p'")]) {
                *n += u32::from(f);
            }
        }
    }
    assert!((1800..7200).contains(&rejected), "{rejected} rejected");
    assert!(later >= 120, "{later} of a later turn");
    assert!(of_e.iter().all(|&n| n >= 300), "of `e`, {of_e:?} accepted and rejected");
    assert!(forms.iter().all(|&n| n >= 200), "of jumps past bodies, arms, panics: {forms:?}");
}

/// R13 (W8-04 U3-1) in a Core made by hand: a bare read of an owned local
/// or of an `Unowned` where a value is taken (a `move` argument, a value
/// assigned, the tail of an arm of one); none where no path reaches.
#[test]
fn v11_rejects_a_bare_read_where_a_value_is_taken_by_hand() {
    let kinds = |x: Expr| {
        let zero = |t: CTy| Arg { mode: Mode::Borrow, expr: leaf(t) };
        let args = vec![Arg { mode: Mode::Move, expr: x }, zero(tys().st), zero(tys().two)];
        st(StmtKind::Expr(Expr::new(
            Types::U32,
            sp(),
            ExprKind::Call { callee: Callee::Fn(fn_id(module(), "t.kinds")), args },
        )))
    };
    let tail = |p: u32| Block { stmts: vec![], value: Some(Box::new(local(p))) };
    let arms = Expr::new(tys().h, sp(), ExprKind::IfExpr { cond: Box::new(some()), then: tail(Z), else_: tail(H_) });
    let cases: Vec<(Vec<Stmt>, &str)> = vec![
        (vec![l(A), kinds(local(A))], "the local `a` read bare where its value is taken"),
        (vec![lt(local(H_)), kinds(local(T))], "the local `t` read bare where its value is taken"),
        (
            vec![l(A), l(Z), st(StmtKind::Assign(whole(A), local(Z)))],
            "the local `z` read bare where its value is taken",
        ),
        (
            vec![l(A), l(Z), st(StmtKind::Assign(whole(A), arms.clone()))],
            "the local `z` read bare where its value is taken",
        ),
        // The value of a `Let` of an owned local (U3-2), and its tails.
        (vec![l(A), st(StmtKind::Let(LocalId(Z), local(A)))], "the local `a` read bare where its value is taken"),
        (vec![l(Z), st(StmtKind::Let(LocalId(A), arms.clone()))], "the local `z` read bare where its value is taken"),
    ];
    for (stmts, message) in cases {
        rejected(&g(stmts, &[]), message);
    }
    // That of a `Let` of an `Unowned` is the bits of places, its tails too.
    assert_eq!(verify(&g(vec![lt(local(H_))], &[])), Ok(()));
    assert_eq!(verify(&g(vec![l(Z), lt(arms)], &[])), Ok(()));
    // Where no path reaches; a read, a base.
    let take = Expr::new(tys().h, sp(), ExprKind::Move(whole(A)));
    assert_eq!(verify(&g(vec![l(A), d(whole(A)), ret(), kinds(local(A))], &[])), Ok(()));
    assert_eq!(verify(&g(vec![l(A), u(A), s(part(A, 1)), kinds(take)], &[])), Ok(()));
}

/// R13 of a `Leave` (W8-06 U5): its value goes where that of its `Exits`
/// does, of the innermost: taken of a `Let` of an owned local, the bits of
/// places of one of an `Unowned`, and of an `Exits` there, as it is.
#[test]
fn v11_a_leave_is_taken_where_its_exits_is() {
    let leave = |x: Expr| st(StmtKind::Leave(Some(x)));
    let exits = |a: Expr, b: Expr| {
        let arms =
            vec![blk(vec![st(StmtKind::If(some(), blk(vec![leave(a)]), Block::default()))]), blk(vec![leave(b)])];
        Expr::new(tys().h, sp(), ExprKind::Exits { arms })
    };
    let bare = "the local `z` read bare where its value is taken";
    let a = |e: Expr| st(StmtKind::Let(LocalId(A), e));
    rejected(&g(vec![l(Z), a(exits(local(Z), local(H_)))], &[]), bare);
    assert_eq!(verify(&g(vec![l(Z), lt(exits(local(Z), local(H_)))], &[])), Ok(()));
    // Of the innermost: of an `Unowned` in one taken, and of one taken in one of an `Unowned`.
    let inner = || exits(local(Z), local(H_));
    let unowned_in = blk(vec![lt(inner()), leave(local(H_))]);
    let taken = Expr::new(tys().h, sp(), ExprKind::Exits { arms: vec![unowned_in] });
    assert_eq!(verify(&g(vec![l(Z), a(taken)], &[])), Ok(()));
    let taken_in = blk(vec![a(inner()), leave(local(H_))]);
    let unowned = Expr::new(tys().h, sp(), ExprKind::Exits { arms: vec![taken_in] });
    rejected(&g(vec![l(Z), lt(unowned)], &[]), bare);
}

/// R13 of the Core lowered of each function of [`PROBE_R`], in both forms,
/// its `Move`s of locals made bare reads again: rejected at each position
/// where a value is taken, the value of a `Let` of an owned local too.
#[test]
fn v11_rejects_a_bare_read_where_a_value_is_taken() {
    let cases = [
        ("t.arg", true),
        ("t.assign", true),
        ("t.ret", true),
        ("t.body", true),
        ("t.lit", true),
        ("t.arm", true),
        ("t.let_value", true),
    ];
    for m in [super::core(PROBE_R), super::core_unnormalized(PROBE_R)] {
        assert_eq!(crate::verify::verify_form(&m, m.form), Ok(()));
        for (name, rejects) in cases {
            let mut m = m.clone();
            let f = m.fns.iter_mut().find(|f| f.name == name).expect(name);
            bare_block(f.body.as_mut().expect("a body"));
            match crate::verify::verify_form(&m, m.form) {
                Err(e) if rejects => {
                    assert!(e.rule == Rule::V11 && e.message.ends_with("read bare where its value is taken"), "{e}")
                }
                r => assert_eq!(r.is_err(), rejects, "{name} {:?}: {r:?}", m.form),
            }
        }
    }
}

/// Each position of R13, a `Move` of a local in each.
const PROBE_R: &str = r#"pub struct H { b: Buf[F32], n: U32 }
fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
fn mkh(n: U32) -> H uses {Alloc} { H { b: Buf.zeroed(n), n: n } }
fn take(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }
pub fn arg(n: U32) -> U32 uses {Alloc} {
  let b = mk(n)
  take(move b)
}
pub fn assign(n: U32) -> U32 uses {Alloc} {
  var b = mk(n)
  let c = mk(1)
  b = move c
  b.len()
}
pub fn ret(c: Bool, n: U32) -> H uses {Alloc} {
  let h = mkh(n)
  if c {
    return move h
  }
  mkh(1)
}
pub fn body(n: U32) -> H uses {Alloc} {
  let h = mkh(n)
  h
}
pub fn lit(n: U32) -> U32 uses {Alloc} {
  let b = mk(n)
  let h = H { b: move b, n: 1 }
  h.n
}
pub fn arm(c: Bool, n: U32) -> U32 uses {Alloc} {
  var b = mk(n)
  let a = mk(1)
  b = if c { move a } else { mk(2) }
  b.len()
}
pub fn let_value(n: U32) -> U32 uses {Alloc} {
  let a = mk(n)
  let b = move a
  b.len()
}
"#;

/// Each `Move` of a local in `b` made a bare read of it.
fn bare_block(b: &mut Block) {
    b.stmts.iter_mut().for_each(|s| crate::walk::stmt_children_mut(s, &mut bare_child));
    if let Some(v) = b.value.as_deref_mut() {
        bare_expr(v);
    }
}

fn bare_child(c: crate::walk::ChildMut<'_>) {
    match c {
        crate::walk::ChildMut::Expr(x, ..) => bare_expr(x),
        crate::walk::ChildMut::Block(b, ..) => bare_block(b),
        crate::walk::ChildMut::Place(p, role) => crate::walk::place_children_mut(p, role, &mut bare_child),
    }
}

fn bare_expr(x: &mut Expr) {
    match x.kind {
        ExprKind::Move(Place::Local(l)) => x.kind = ExprKind::Local(l),
        _ => crate::walk::expr_children_mut(x, &mut bare_child),
    }
}

/// W8-06 R-590: the lowering wraps the arm of a test of a part of no atom
/// (the `==` of a `FixedStr`) in an `If` of its tags alone (not of a
/// literal compared), of both branches of a choice, where the subject holds
/// a leaf to drop; not where a branch tests no tag (no tag holds in it), nor
/// where the subject holds none (a Copy subject: its code stays as it was),
/// nor where its test is of atoms alone, of a literal compared or a `true`
/// of an alternative of no test (B-2).
#[test]
fn the_arm_of_a_test_of_no_atom_is_wrapped_in_its_tags_on_a_subject_of_a_leaf() {
    let src = "use std.text.FixedStr\n\npub enum Q {\n  A(U32),\n  C(Buf[F32]),\n  D,\n}\n\n\
pub enum K {\n  A(U32),\n  D,\n}\n\n\
fn f(move v: (Q, FixedStr[4], U32)) -> U32 uses {Alloc} {\n  match move v {\n    (Q.D, \"abc\", 1) | (Q.A(_), \"abd\", _) => 100,\n    _ => 400,\n  }\n}\n\n\
fn h(move v: (Q, FixedStr[4])) -> U32 uses {Alloc} {\n  match move v {\n    (Q.D, \"abc\") | (_, \"abd\") => 100,\n    _ => 400,\n  }\n}\n\n\
fn g(v: (K, FixedStr[4])) -> U32 {\n  match v {\n    (K.D, \"abc\") | (K.A(_), \"abd\") => 100,\n    _ => 400,\n  }\n}\n\n\
fn w(move v: (Q, U32)) -> U32 uses {Alloc} {\n  match move v {\n    (Q.D, 1) | (Q.A(_), 2) => 100,\n    _ => 400,\n  }\n}\n\n\
fn w2(move v: (Q, U32)) -> U32 uses {Alloc} {\n  match move v {\n    (Q.D, 1 | _) => 100,\n    _ => 400,\n  }\n}\n";
    let m = super::core_unnormalized(src);
    // The condition of the `If` of the first arm, and of the one in it if it is all its block.
    let first = |name: &str| -> (Expr, Option<Expr>) {
        let body = m.fn_(fn_id(&m, name)).body.as_ref().expect("a body");
        let exits = body.value.iter().map(|v| &**v).chain(body.stmts.iter().filter_map(|s| match &s.kind {
            StmtKind::Expr(e) => Some(e),
            _ => None,
        }));
        let Some(ExprKind::Exits { arms }) = exits.map(|e| &e.kind).find(|k| matches!(k, ExprKind::Exits { .. }))
        else {
            panic!("no exits in {name}")
        };
        let [Stmt { kind: StmtKind::If(c, then, _), .. }] = &arms[0].stmts[..] else { panic!("{name}: {:?}", arms[0]) };
        let inner = match &then.stmts[..] {
            [Stmt { kind: StmtKind::If(d, ..), .. }] => Some(d.clone()),
            _ => None,
        };
        (c.clone(), inner)
    };
    let (tags, test) = first("t.f");
    let ExprKind::Logic { op: LogicOp::Or, lhs, rhs } = &tags.kind else { panic!("{tags:?}") };
    assert!(lhs.tag_atom().is_some_and(|a| a.1 == 2) && rhs.tag_atom().is_some_and(|a| a.1 == 0), "{tags:?}");
    assert!(test.is_some_and(|t| matches!(t.kind, ExprKind::Logic { op: LogicOp::Or, .. })));
    for name in ["t.g", "t.h"] {
        let (test, inner) = first(name);
        assert!(inner.is_none() && matches!(test.kind, ExprKind::Logic { op: LogicOp::Or, .. }), "{name}: {test:?}");
    }
    for (name, op) in [("t.w", LogicOp::Or), ("t.w2", LogicOp::And)] {
        let (test, inner) = first(name);
        assert!(inner.is_none() && matches!(test.kind, ExprKind::Logic { op: o, .. } if o == op), "{name}: {test:?}");
    }
}

/// A checked target needs its root before the value and again at the
/// write. A field alone can use the root the value restores.
#[test]
fn v11_checks_an_indexed_target_at_both_ends() {
    let assign = |target, action, value: Expr| {
        let ty = value.ty;
        let b = Block { stmts: vec![action], value: Some(Box::new(value)) };
        st(StmtKind::Assign(target, Expr::new(ty, sp(), ExprKind::Block(b))))
    };
    let indexed = || Place::Index(Box::new(part(A, 0)), Box::new(n(0)), sp(), Bounds::Checked);
    let elem = || leaf(Types::float(FloatKind::F32));
    let why = "the local `a` the root of a write after a move or a drop";
    rejected(&g(vec![l(A), m(whole(A)), assign(indexed(), s(whole(A)), elem())], &[]), why);
    rejected(&g(vec![l(A), assign(indexed(), m(whole(A)), elem())], &[]), why);
    verify(&g(vec![l(A), m(whole(A)), assign(part(A, 1), s(whole(A)), n(1))], &[])).unwrap();
}
