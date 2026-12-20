//! W8-06 U3: an `Exits` of a value on hand-built Core (no lowering makes
//! one yet): the arms in order until one leaves, its value that of the
//! `Leave`, of an arm, of the `If` of a guard in it, and of an `Exits` in an
//! arm, which leaves that one alone; of an aggregate, whole; of arms that
//! all return, none (U5). Each module passes the verifier (V-34).

use onsa_core::*;

use super::sp;
use crate::{Interp, Value};

/// The locals of `f`: `c: Bool`, its parameter, and `x: U32`.
const C: LocalId = LocalId(0);
const X: LocalId = LocalId(1);

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn u32_(n: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(n)))
}

fn yes() -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true)))
}

fn c() -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Local(C))
}

fn x() -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Local(X))
}

/// `leave v`.
fn lv(v: Expr) -> Stmt {
    st(StmtKind::Leave(Some(v)))
}

/// `if cond { stmts }`.
fn if_(cond: Expr, stmts: Vec<Stmt>) -> Stmt {
    st(StmtKind::If(cond, Block { stmts, value: None }, Block::default()))
}

/// `exits arms` of `U32`.
fn exits(arms: Vec<Vec<Stmt>>) -> Expr {
    let arms = arms.into_iter().map(|stmts| Block { stmts, value: None }).collect();
    Expr::new(Types::U32, sp(), ExprKind::Exits { arms })
}

/// `f(c: Bool) -> U32 { value }`, verified, called with `c`.
fn run(value: Expr, c: bool) -> u32 {
    run_exits(|_| (Vec::new(), Block { stmts: Vec::new(), value: Some(Box::new(value)) }), c)
}

/// [`run`] of the body `make` makes of the types of the module, its locals
/// past `c` and `x` with it.
fn run_exits(make: impl FnOnce(&mut Types) -> (Vec<Local>, Block), c: bool) -> u32 {
    let mut m = Module::default();
    let (more, body) = make(&mut m.tys);
    let f = FnDef {
        env: 0,
        wrapper: false,
        name: "f".into(),
        params: vec![Param { local: C, mode: Mode::Borrow, ty: Types::BOOL }],
        ret: Types::U32,
        sret: false,
        rt: false,
        locals: [Local::value("c", Types::BOOL), Local::value("x", Types::U32)].into_iter().chain(more).collect(),
        body: Some(body),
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
    m.fns.push(f);
    m.fill_all_facts();
    verify::verify(&m).expect("verified");
    match Interp::new(&m).call(FnId(0), vec![Value::Bool(c)]) {
        Ok(Value::U32(n)) => n,
        r => panic!("not a `U32`: {r:?}"),
    }
}

/// Each arm in order: the first whose `Leave` is reached gives the value,
/// the arms after it are not run; one that does not leave falls through.
#[test]
fn the_value_of_an_exits_is_that_of_the_leave_it_is_left_by() {
    let e = || exits(vec![vec![if_(c(), vec![lv(u32_(1))])], vec![lv(u32_(2))], vec![lv(u32_(3))]]);
    assert_eq!((run(e(), true), run(e(), false)), (1, 2));
}

/// A guard: the `If` in the arm whose test holds, false, falls through to
/// the next arm; true, its `Leave` gives the value.
#[test]
fn a_guard_that_fails_falls_through_to_the_next_arm() {
    let guarded = vec![if_(yes(), vec![st(StmtKind::Let(X, u32_(5))), if_(c(), vec![lv(x())])])];
    let e = || exits(vec![guarded.clone(), vec![lv(u32_(7))]]);
    assert_eq!((run(e(), true), run(e(), false)), (5, 7));
}

/// An `Exits` in an arm of another: its `Leave` leaves it alone, and the
/// outer one goes on with its value.
#[test]
fn a_leave_of_an_exits_in_an_arm_leaves_that_one() {
    let inner = exits(vec![vec![if_(c(), vec![lv(u32_(10))])], vec![lv(u32_(20))]]);
    let add = |a, b| {
        let (lhs, rhs) = (Box::new(a), Box::new(b));
        Expr::new(Types::U32, sp(), ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Checked, lhs, rhs })
    };
    let e = || exits(vec![vec![st(StmtKind::Let(X, inner.clone())), lv(add(x(), u32_(1)))]]);
    assert_eq!((run(e(), true), run(e(), false)), (11, 21));
}

/// An `Exits` of a pair in a `let`: the pair of the `Leave` it is left by, whole.
#[test]
fn the_value_of_an_exits_of_an_aggregate_is_the_whole_of_a_leave() {
    let body = |tys: &mut Types| {
        let pair = tys.intern(TyKind::Tuple(vec![Types::U32, Types::U32].into()));
        let two = |a, b| Expr::new(pair, sp(), ExprKind::Tuple(vec![u32_(a), u32_(b)]));
        let arms = vec![vec![if_(c(), vec![lv(two(1, 2))])], vec![lv(two(10, 20))]];
        let arms = arms.into_iter().map(|stmts| Block { stmts, value: None }).collect();
        let p = LocalId(2);
        let at = |i| {
            let base = Box::new(Expr::new(pair, sp(), ExprKind::Local(p)));
            Box::new(Expr::new(Types::U32, sp(), ExprKind::Field { base, index: i }))
        };
        let sum = ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Checked, lhs: at(0), rhs: at(1) };
        let stmts = vec![st(StmtKind::Let(p, Expr::new(pair, sp(), ExprKind::Exits { arms })))];
        (vec![Local::value("p", pair)], Block { stmts, value: Some(Box::new(Expr::new(Types::U32, sp(), sum))) })
    };
    assert_eq!((run_exits(body, true), run_exits(body, false)), (3, 30));
}

/// An `Exits` of a value whose arms all return: it has no `Leave`, and the
/// function returns from the arm taken.
#[test]
fn an_exits_of_a_value_whose_arms_all_return_has_no_leave() {
    let ret = |n| st(StmtKind::Return(Some(u32_(n))));
    let e = || exits(vec![vec![if_(c(), vec![ret(1)])], vec![ret(2)]]);
    assert_eq!((run(e(), true), run(e(), false)), (1, 2));
}
