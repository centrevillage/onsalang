//! W8-06 U3: an `Exits` of a value (R-554's form, the decision J1), in a
//! Core made by hand (no lowering makes one yet): its values are those of
//! its `Leave`s, collected by `walk::leaving` (none of an `Exits` in it);
//! V-34, each rule broken alone; a view of its value, which `paths::tails`
//! records and V-21 reads.

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::verify::{Form, verify_form};
use crate::walk::{leaving, left};
use crate::{Rule, VerifyError};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

/// The position of the node that breaks a rule.
fn at() -> Span {
    Span::new(FileId(0), 7, 9)
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn u32_(n: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(n)))
}

fn local(l: LocalId, ty: CTy) -> Expr {
    Expr::new(ty, sp(), ExprKind::Local(l))
}

/// The parameter `c: Bool`.
fn c() -> Expr {
    local(C, Types::BOOL)
}

fn leave(v: Option<Expr>) -> Stmt {
    st(StmtKind::Leave(v))
}

/// `leave n` of `U32`.
fn lv(n: i128) -> Stmt {
    leave(Some(u32_(n)))
}

/// `if cond { stmts }`.
fn if_(cond: Expr, stmts: Vec<Stmt>) -> Stmt {
    st(StmtKind::If(cond, arm(stmts), Block::default()))
}

fn arm(stmts: Vec<Stmt>) -> Block {
    Block { stmts, value: None }
}

/// `exits arms` of `ty`, at [`at`].
fn exits(ty: CTy, arms: Vec<Vec<Stmt>>) -> Expr {
    Expr::new(ty, at(), ExprKind::Exits { arms: arms.into_iter().map(arm).collect() })
}

/// The locals of `f`: `c: Bool` (its parameter), `x: U32`, `a` and `b`
/// of `[U32; 3]` and `v: Span[U32]`.
const C: LocalId = LocalId(0);
const X: LocalId = LocalId(1);
const A: LocalId = LocalId(2);
const B: LocalId = LocalId(3);
const V: LocalId = LocalId(4);

/// The types `[U32; 3]` and `Span[U32]` of [`module`].
fn tys() -> (Types, CTy, CTy) {
    let mut t = Types::default();
    let (a, v) = (t.intern(TyKind::Array(Types::U32, 3)), t.intern(TyKind::Span(Types::U32)));
    (t, a, v)
}

/// The module of `f(c: Bool) -> U32 { stmts; 0 }`.
fn module(stmts: Vec<Stmt>) -> Module {
    let (tys, a, v) = tys();
    let locals = [("c", Types::BOOL), ("x", Types::U32), ("a", a), ("b", a), ("v", v)].map(|(n, t)| Local::value(n, t));
    let f = FnDef {
        env: 0,
        wrapper: false,
        name: "f".into(),
        params: vec![Param { local: C, mode: Mode::Borrow, ty: Types::BOOL }],
        ret: Types::U32,
        sret: false,
        rt: false,
        locals: locals.to_vec(),
        body: Some(Block { stmts, value: Some(Box::new(u32_(0))) }),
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
    let mut m = Module { tys, fns: vec![f], ..Module::default() };
    m.fill_all_facts();
    m
}

/// `let x = e`.
fn let_x(e: Expr) -> Stmt {
    st(StmtKind::Let(X, e))
}

fn rejected(m: &Module, rule: Rule, message: &str) -> VerifyError {
    let err = verify_form(m, Form::Lowered).expect_err(message);
    assert!(err.message.contains(message) && err.rule == rule && err.span == Some(at()), "{rule}: {err}");
    err
}

/// The values of an `Exits` are those of the `Leave`s at the end of its
/// arms and of the blocks of an `If` there, both blocks, in order: not of
/// an `Exits` in it, nor of a `Leave` not at an end or in a block of a value.
#[test]
fn the_values_of_an_exits_are_its_leaves_not_those_of_one_in_it() {
    let inner = exits(Types::U32, vec![vec![lv(9)]]);
    let e = exits(
        Types::U32,
        vec![
            vec![let_x(inner), if_(c(), vec![lv(1)]), st(StmtKind::If(c(), arm(vec![lv(2)]), arm(vec![lv(3)])))],
            vec![st(StmtKind::Expr(local(X, Types::U32))), lv(4)],
            vec![if_(c(), vec![lv(5)]), st(StmtKind::Expr(u32_(6)))],
            vec![lv(7)],
        ],
    );
    let ExprKind::Exits { mut arms } = e.kind else { unreachable!() };
    // Nor of a block of a value (V-07).
    arms.push(Block { stmts: vec![lv(8)], value: Some(Box::new(u32_(0))) });
    let mut seen = Vec::new();
    leaving(&arms, &mut |b| {
        seen.push(left(b).and_then(|v| match v.kind {
            ExprKind::Lit(Lit::Int(n)) => Some(n),
            _ => None,
        }))
    });
    assert_eq!(seen, [Some(2), Some(3), Some(4), Some(7)]);
    // Of a `Leave` of no value, its block, with none.
    let unit = exits(Types::UNIT, vec![vec![if_(c(), vec![leave(None)])], vec![leave(None)]]);
    let ExprKind::Exits { arms } = &unit.kind else { unreachable!() };
    let mut seen = Vec::new();
    leaving(arms, &mut |b| seen.push(left(b).is_some()));
    assert_eq!(seen, [false, false]);
}

/// V-34 accepts an `Exits` of a value whose last arm leaves on every path,
/// an `Exits` of `()` that falls through, and one of a value in an arm of
/// another (its `Leave` is of the inner one).
#[test]
fn v34_accepts_an_exits_of_a_value_left_on_every_path() {
    let two = exits(Types::U32, vec![vec![if_(c(), vec![lv(1)])], vec![lv(2)]]);
    verify_form(&module(vec![let_x(two)]), Form::Lowered).expect("an `Exits` of a value");
    let unit = exits(Types::UNIT, vec![vec![if_(c(), vec![leave(None)])]]);
    verify_form(&module(vec![st(StmtKind::Expr(unit))]), Form::Lowered).expect("an `Exits` of `()`");
    // The last arm leaves in both blocks of its `if`, and an `Exits` in an arm.
    let inner = exits(Types::U32, vec![vec![lv(3)]]);
    let both = st(StmtKind::If(c(), arm(vec![lv(1)]), arm(vec![leave(Some(local(X, Types::U32)))])));
    let nested = exits(Types::U32, vec![vec![let_x(inner), both]]);
    verify_form(&module(vec![let_x(nested)]), Form::Lowered).expect("nested");
}

/// V-34, each rule broken alone: a path falls through the last arm of an
/// `Exits` of a value, a `Leave` of a value of another type or of none, a
/// `Leave` of a value of an `Exits` of `()`, an `Exits` of no arm.
#[test]
fn v34_rejects_each_rule_broken_alone() {
    let bad = |e: Expr| module(vec![let_x(e)]);
    let through = exits(Types::U32, vec![vec![if_(c(), vec![lv(1)])], vec![if_(c(), vec![lv(2)])]]);
    rejected(&bad(through), Rule::V34, "a path falls through the last arm of an `Exits` of a value");
    let flag = Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true)));
    let other = exits(Types::U32, vec![vec![if_(c(), vec![lv(1)])], vec![leave(Some(flag))]]);
    rejected(&bad(other), Rule::V34, "a `Leave` of a value of another type than its `Exits`");
    let none = exits(Types::U32, vec![vec![if_(c(), vec![leave(None)])], vec![lv(2)]]);
    rejected(&bad(none), Rule::V34, "a `Leave` of no value, of an `Exits` of a value");
    let unit = |arms| module(vec![st(StmtKind::Expr(exits(Types::UNIT, arms)))]);
    rejected(&unit(vec![vec![lv(1)]]), Rule::V34, "a `Leave` of a value, of an `Exits` of `()`");
    rejected(&unit(vec![]), Rule::V34, "an `Exits` of no arm");
    // V-07 still: a `Leave` not at the end of its arm.
    let mid = exits(Types::U32, vec![vec![lv(1), st(StmtKind::Expr(u32_(0)))], vec![lv(2)]]);
    let err = verify_form(&bad(mid), Form::Lowered).expect_err("V-07");
    assert_eq!(err.rule, Rule::V07, "{err}");
}

/// A view of the value of an `Exits` (`let v = exits { leave span(a) }`)
/// views what its `Leave`s view (`paths::tails`): the record of the table
/// (`alias::Table::record`), and V-13 of a value made in place that reads
/// it, `a = g(v)`, rejected, and `b = g(v)`, accepted (a view of no known
/// place would meet `b` too).
#[test]
fn a_view_of_the_value_of_an_exits_views_what_its_leaves_view() {
    let (_, a, v) = tys();
    let span_of = |l| Expr::new(v, sp(), ExprKind::SpanOf(Box::new(local(l, a))));
    let view = || exits(v, vec![vec![if_(c(), vec![leave(Some(span_of(A)))])], vec![leave(Some(span_of(A)))]]);
    let mut t = crate::alias::Table::default();
    t.record(&st(StmtKind::Let(V, view())), &tys().0, &|ty| ty == v);
    assert_eq!(t.views(V), Some(&[Some(crate::paths::Path { root: A, steps: Vec::new() })][..]));
    let zeros = || Expr::new(a, sp(), ExprKind::Array(vec![u32_(0), u32_(0), u32_(0)]));
    let body = |written: LocalId| {
        let call =
            ExprKind::Call { callee: Callee::Fn(FnId(1)), args: vec![Arg { mode: Mode::Borrow, expr: local(V, v) }] };
        let made = Stmt { span: at(), kind: StmtKind::Assign(Place::Local(written), Expr::new(a, sp(), call)) };
        let lets = [(A, zeros()), (B, zeros()), (V, view())].map(|(l, e)| st(StmtKind::Let(l, e)));
        let mut m = module([lets.to_vec(), vec![made]].concat());
        let s = Local::value("s", v);
        let g = FnDef {
            name: "g".into(),
            params: vec![Param { local: LocalId(0), mode: Mode::Borrow, ty: v }],
            ret: a,
            sret: true,
            locals: vec![s],
            body: Some(Block { stmts: Vec::new(), value: Some(Box::new(zeros())) }),
            ..m.fns[0].clone()
        };
        m.fns.push(g);
        crate::lower::result::place(&mut m);
        m
    };
    verify_form(&body(B), Form::Normal).expect("a value made apart from what the view views");
    let err = verify_form(&body(A), Form::Normal).expect_err("a value made in what the view views");
    assert!(err.rule == Rule::V13 && err.span == Some(at()), "{err}");
}

/// `owns::let_kind` of an `Exits` (U5): its tails are the values of its
/// `Leave`s; of some read of places, an `Unowned`, each other named first in
/// its arm, before its `Leave`, by a local that owns it. Of none read of a
/// place, a `Value`, as it is.
#[test]
fn a_let_of_an_exits_of_places_owns_nothing_and_names_the_other_tails() {
    let (h, ty) = (LocalId(1), Types::U32);
    let call = Expr::new(ty, sp(), ExprKind::Call { callee: Callee::Fn(FnId(0)), args: Vec::new() });
    let mut e = exits(ty, vec![vec![if_(c(), vec![leave(Some(local(h, ty)))])], vec![leave(Some(call.clone()))]]);
    let mut made = Vec::new();
    let kind = crate::owns::let_kind(&mut e, false, &mut |_| {
        made.push(LocalId(9));
        LocalId(9)
    });
    assert_eq!((kind, made.len()), (LocalKind::Unowned, 1));
    let ExprKind::Exits { arms } = &e.kind else { panic!("{e:?}") };
    let last = &arms[1].stmts;
    assert!(
        matches!(&last[0].kind, StmtKind::Let(LocalId(9), v) if matches!(v.kind, ExprKind::Call { .. })),
        "{last:?}"
    );
    assert!(
        matches!(&last[1].kind, StmtKind::Leave(Some(v)) if matches!(v.kind, ExprKind::Local(LocalId(9)))),
        "{last:?}"
    );
    assert!(crate::owns::reads_places(&e));
    let mut all_made = exits(ty, vec![vec![leave(Some(call.clone()))], vec![leave(Some(call))]]);
    assert_eq!(crate::owns::let_kind(&mut all_made, false, &mut |_| LocalId(9)), LocalKind::Value);
}

/// `owns::tails` of an `Exits` as the value of a block (the lowering's
/// `{ let __match = …; exits … }`): the values of its `Leave`s, each of its
/// own, the copies counted, the NRVO and the reads of a value made read them.
#[test]
fn the_tails_of_a_block_of_an_exits_are_its_leaves() {
    let (h, ty) = (LocalId(1), Types::U32);
    let e = exits(ty, vec![vec![if_(c(), vec![leave(Some(local(h, ty)))])], vec![lv(7)]]);
    let b = Expr::new(ty, sp(), ExprKind::Block(Block { stmts: Vec::new(), value: Some(Box::new(e)) }));
    let mut seen = Vec::new();
    crate::owns::tails(&b, &mut |v| seen.push(matches!(v.kind, ExprKind::Local(_))));
    assert_eq!(seen, [true, false]);
}
