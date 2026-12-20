//! The local of the result (§12.7, W8-05 U4, `lower::result`): the tails
//! of the values returned in each part of a body, each node once (R-439),
//! and the NRVO, the local every tail is a whole read of (S-1293 (1)).

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::lower::result::{nrvo, place, returned};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn n(n: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(n)))
}

fn e(kind: ExprKind) -> Expr {
    Expr::new(Types::U32, sp(), kind)
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn blk(v: Expr) -> Block {
    Block { stmts: Vec::new(), value: Some(Box::new(v)) }
}

fn local(l: u32) -> Expr {
    e(ExprKind::Local(LocalId(l)))
}

/// `f(p) -> U32` of locals `p` (the parameter), `b`, `c`, of `stmts` and `value`.
fn def(stmts: Vec<Stmt>, value: Option<Expr>) -> FnDef {
    FnDef {
        env: 0,
        wrapper: false,
        name: "f".into(),
        params: vec![Param { local: LocalId(0), mode: Mode::Borrow, ty: Types::U32 }],
        ret: Types::U32,
        sret: true,
        rt: false,
        locals: vec![Local::value("p", Types::U32), Local::value("b", Types::U32), Local::value("c", Types::U32)],
        body: Some(Block { stmts, value: value.map(Box::new) }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    }
}

fn ret(v: Expr) -> Stmt {
    st(StmtKind::Return(Some(v)))
}

/// A `return` in each part a list gives: a block of a statement, a block
/// expression, an arm, the index of an assigned place; of a form, its
/// tails, and none of a panic.
#[test]
fn the_values_returned_are_found_in_each_part() {
    let tails = |s: Stmt| {
        let f = def(vec![s], None);
        returned(f.body.as_ref().unwrap(), None).tails.len()
    };
    let back = || Block { stmts: vec![ret(n(0))], value: None };
    assert_eq!(tails(st(StmtKind::While(n(1), blk(n(2))))), 0);
    assert_eq!(tails(st(StmtKind::While(n(1), back()))), 1);
    assert_eq!(tails(st(StmtKind::Expr(e(ExprKind::Block(back()))))), 1);
    let arm = ExprKind::IfExpr { cond: Box::new(n(1)), then: blk(n(2)), else_: back() };
    assert_eq!(tails(st(StmtKind::Let(LocalId(1), e(arm)))), 1);
    let index =
        Place::Index(Box::new(Place::Local(LocalId(1))), Box::new(e(ExprKind::Block(back()))), sp(), Bounds::Checked);
    assert_eq!(tails(st(StmtKind::Assign(index, n(1)))), 1);
    let two = ExprKind::IfExpr { cond: Box::new(n(1)), then: blk(n(2)), else_: blk(n(3)) };
    assert_eq!(tails(ret(e(two))), 2, "the tails of a form");
    let panic = ExprKind::IfExpr {
        cond: Box::new(n(1)),
        then: blk(n(2)),
        else_: blk(e(ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: Vec::new() })),
    };
    assert_eq!(tails(ret(e(panic))), 1, "a panic gives none");
}

/// Each node once (R-439): a value block nested 64 deep, each in the `let`
/// of the one around it, with a `return` at the bottom.
#[test]
fn the_values_returned_are_found_in_a_deep_nesting_at_once() {
    let mut x = e(ExprKind::Block(Block { stmts: vec![ret(n(0))], value: Some(Box::new(n(0))) }));
    for _ in 0..64 {
        x = e(ExprKind::Block(Block {
            stmts: vec![st(StmtKind::Let(LocalId(1), x))],
            value: Some(Box::new(local(1))),
        }));
    }
    let f = def(Vec::new(), Some(x));
    let found = returned(f.body.as_ref().unwrap(), Some(LocalId(1)));
    assert_eq!((found.tails.len(), found.let_, found.named), (2, true, true));
}

/// The NRVO: the local every tail reads whole (`Local`, `Move`), wherever
/// its `let`, a `return` of it too (R-80); none when a tail is another
/// value (S-1293 (1)), a `Dup`, a part, a parameter, of another type, an
/// alias, or when no value is returned.
#[test]
fn the_nrvo_is_the_local_every_tail_reads_whole() {
    let b = || local(1);
    let moved = || e(ExprKind::Move(Place::Local(LocalId(1))));
    let let_b = || st(StmtKind::Let(LocalId(1), n(1)));
    let early =
        |r: Expr| vec![let_b(), st(StmtKind::If(n(2), Block { stmts: vec![ret(r)], value: None }, Block::default()))];
    assert_eq!(nrvo(&def(vec![let_b()], Some(b()))), Some(LocalId(1)));
    assert_eq!(nrvo(&def(vec![let_b()], Some(moved()))), Some(LocalId(1)), "a `Move` is read alike");
    assert_eq!(nrvo(&def(early(moved()), Some(b()))), Some(LocalId(1)), "a `return` of it (R-80)");
    let nested = e(ExprKind::Block(Block { stmts: vec![let_b()], value: Some(Box::new(b())) }));
    assert_eq!(nrvo(&def(Vec::new(), Some(nested))), Some(LocalId(1)), "its `let` in a block");
    let two = ExprKind::IfExpr { cond: Box::new(n(1)), then: blk(b()), else_: blk(moved()) };
    assert_eq!(nrvo(&def(vec![let_b()], Some(e(two)))), Some(LocalId(1)), "the tails of a form");
    assert_eq!(nrvo(&def(early(n(3)), Some(b()))), None, "a `return` of another value (S-1293)");
    assert_eq!(nrvo(&def(early(local(2)), Some(b()))), None, "a `return` of another local");
    assert_eq!(nrvo(&def(vec![let_b()], Some(e(ExprKind::Dup(Place::Local(LocalId(1))))))), None, "a `Dup`");
    let field = ExprKind::Move(Place::Field(Box::new(Place::Local(LocalId(1))), 0));
    assert_eq!(nrvo(&def(vec![let_b()], Some(e(field)))), None, "a part");
    assert_eq!(nrvo(&def(Vec::new(), Some(local(0)))), None, "a parameter");
    let mut f = def(vec![let_b()], Some(b()));
    f.locals[1].ty = Types::BOOL;
    assert_eq!(nrvo(&f), None, "of another type");
    f.locals[1] = Local { name: "b".into(), ty: Types::U32, kind: LocalKind::Unowned };
    assert_eq!(nrvo(&f), None, "an `Unowned`");
    f.locals[1].kind = LocalKind::Alias { write: false };
    assert_eq!(nrvo(&f), None, "an alias");
    assert_eq!(nrvo(&def(vec![let_b()], None)), None, "no value returned");
}

/// Of an `sret` function with a body, the NRVO's local, else a new local
/// the body does not name; none of another function.
#[test]
fn each_sret_function_with_a_body_has_a_local_of_its_result() {
    let mut m = Module::default();
    m.fns.push(def(vec![st(StmtKind::Let(LocalId(1), n(1)))], Some(local(1))));
    m.fns.push(def(Vec::new(), Some(n(1))));
    m.fns.push(FnDef { sret: false, ..def(Vec::new(), Some(n(1))) });
    m.fns.push(FnDef { body: None, ..def(Vec::new(), None) });
    place(&mut m);
    let got: Vec<_> = m.fns.iter().map(|f| f.ret_local.map(|r| (r.local, r.by))).collect();
    assert_eq!(got, [Some((LocalId(1), ResultBy::Let)), Some((LocalId(3), ResultBy::Unnamed)), None, None]);
    assert_eq!((m.fns[1].locals[3].name.as_str(), m.fns[1].locals[3].kind), ("__ret", LocalKind::Value));
}
