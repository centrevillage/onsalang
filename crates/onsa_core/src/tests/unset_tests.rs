//! W8-07 U5: a value not yet written (`ExprKind::Unset`), in a Core made by
//! hand: V-27, each rule broken alone, and the `Let`s it allows.

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::verify::{Form, verify_form};
use crate::{Rule, VerifyError};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

/// The position of the node that breaks a rule.
fn at() -> Span {
    Span::new(FileId(0), 7, 9)
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: at(), kind }
}

fn u32_(n: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(n)))
}

fn unset(ty: CTy) -> Expr {
    Expr::new(ty, at(), ExprKind::Unset)
}

/// The locals of `g`: `n: U32`, `a: [U32; 3]`, `b: Buf[U32]`.
const N: LocalId = LocalId(0);
const A: LocalId = LocalId(1);
const B: LocalId = LocalId(2);

/// `[U32; 3]` and `Buf[U32]`, of the types of [`module`].
fn types() -> (CTy, CTy) {
    let mut m = Module::default();
    (m.tys.intern(TyKind::Array(Types::U32, 3)), m.tys.intern(TyKind::Buf(Types::U32)))
}

/// The module of `g() -> U32` of `stmts` and the value `n` (of `decl`, an
/// instance of a declaration), and `h(x: U32)`.
fn module(stmts: Vec<Stmt>, decl: bool) -> Module {
    let mut m = Module::default();
    let (a, b) = types();
    assert_eq!((m.tys.intern(TyKind::Array(Types::U32, 3)), m.tys.intern(TyKind::Buf(Types::U32))), (a, b));
    let f = |name: &str, params: Vec<Param>, ret, locals, body| FnDef {
        env: 0,
        wrapper: false,
        name: name.into(),
        params,
        ret,
        sret: false,
        rt: false,
        locals,
        body,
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
    let locals = vec![Local::value("n", Types::U32), Local::value("a", a), Local::value("b", b)];
    let n = Expr::new(Types::U32, sp(), ExprKind::Local(N));
    let mut g = f("g", vec![], Types::U32, locals, Some(Block { stmts, value: Some(Box::new(n)) }));
    g.decl = decl.then_some(onsa_sema::DefId(0));
    let x = Param { local: LocalId(0), mode: Mode::Move, ty: Types::U32 };
    let unit = Expr::new(Types::UNIT, sp(), ExprKind::Lit(Lit::Unit));
    let h = f(
        "h",
        vec![x],
        Types::UNIT,
        vec![Local::value("x", Types::U32)],
        Some(Block { stmts: vec![], value: Some(Box::new(unit)) }),
    );
    m.fns = vec![g, h];
    m.fill_all_facts();
    m
}

fn rejected(m: &Module, message: &str) -> VerifyError {
    let err = verify_form(m, Form::Lowered).expect_err(message);
    assert!(err.message.contains(message) && err.rule == Rule::V27 && err.span == Some(at()), "{err}");
    err
}

/// `n = 1; a[0] = n`, which write what a read of them reads.
fn writes() -> Vec<Stmt> {
    let a0 = Place::Index(Box::new(Place::Local(A)), Box::new(u32_(0)), sp(), Bounds::Checked);
    let n = Expr::new(Types::U32, sp(), ExprKind::Local(N));
    vec![st(StmtKind::Assign(Place::Local(N), u32_(1))), st(StmtKind::Assign(a0, n))]
}

/// V-27: an `Unset` of a scalar and of an array is the initializer of a
/// `Let` of a function lowering makes; in either form.
#[test]
fn v27_allows_the_let_of_a_value_of_a_copy_type() {
    let lets = vec![st(StmtKind::Let(N, unset(Types::U32))), st(StmtKind::Let(A, unset(types().0)))];
    let m = module([lets, writes()].concat(), false);
    for form in [Form::Lowered, Form::Normal] {
        verify_form(&m, form).unwrap_or_else(|e| panic!("{form:?}: {e}"));
    }
}

/// V-27: each rule broken alone: in a function of a declaration, of a type
/// not Copy, of a local not of a value of its own, the value of an `Assign`, an argument, an element of a
/// literal, the value of a `Return`.
#[test]
fn v27_rejects_each_rule_broken_alone() {
    let let_n = || st(StmtKind::Let(N, unset(Types::U32)));
    let of_lowering = ", not of a value of a Copy type of a function lowering makes";
    rejected(&module(vec![let_n()], true), of_lowering);
    rejected(&module(vec![st(StmtKind::Let(B, unset(types().1))), let_n()], false), of_lowering);
    let mut unowned = module(vec![let_n()], false);
    unowned.fns[0].locals[N.0 as usize].kind = LocalKind::Alias { write: true };
    rejected(&unowned, of_lowering);
    let not_let = "an `Unset` not the initializer of a `Let`";
    let assigned = st(StmtKind::Assign(Place::Local(N), unset(Types::U32)));
    rejected(&module(vec![st(StmtKind::Let(N, u32_(0))), assigned], false), not_let);
    let arg = Arg { mode: Mode::Move, expr: unset(Types::U32) };
    let call = Expr::new(Types::UNIT, sp(), ExprKind::Call { callee: Callee::Fn(FnId(1)), args: vec![arg] });
    rejected(&module(vec![let_n(), st(StmtKind::Expr(call))], false), not_let);
    let literal = Expr::new(types().0, sp(), ExprKind::Array(vec![u32_(0), unset(Types::U32), u32_(2)]));
    rejected(&module(vec![let_n(), st(StmtKind::Let(A, literal))], false), not_let);
    rejected(&module(vec![st(StmtKind::Return(Some(unset(Types::U32))))], false), not_let);
}

/// V-27: a member of a flow, whose body the flow generates, is made by
/// lowering though it has a declaration: the `init` of a `match~` of a
/// value at `init` keeps its binding in an `Unset` local.
#[test]
fn v27_allows_the_members_a_flow_generates() {
    let acc = "flow acc(x: F32 at sample) -> F32 at sample {\n  let y = x + prev~(^y)\n  y\n}\n";
    let fa = "pub flow fa(x: F32 at sample, n: U32 at init) -> F32 at sample {\n  match~ n { _ if n == 0 => x, b0 => acc~(x) + F32.from(b0) }\n}\n";
    let src = format!("{acc}{fa}");
    let m = crate::tests::core(&src);
    let init = m.fns.iter().find(|f| f.name == "t.fa.init").expect("the `init` of `fa`");
    assert!(
        init.decl.is_some() && crate::dump_item(&m, "t.fa.init").contains("= unset:U32"),
        "{}",
        crate::dump_item(&m, "t.fa.init")
    );
}
