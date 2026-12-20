//! W8-09 U1b-2: V-32, the forms of the function values, and the call of a
//! value of a `Closure` type (V-01), in a Core made by hand: each clause
//! broken alone is rejected with its rule, the right forms pass.

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::{Rule, verify};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn x(ty: CTy, kind: ExprKind) -> Expr {
    Expr::new(ty, sp(), kind)
}

fn local(ty: CTy, l: u32) -> Expr {
    x(ty, ExprKind::Local(LocalId(l)))
}

fn lit(n: i128) -> Expr {
    x(Types::U32, ExprKind::Lit(Lit::Int(n)))
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn let_(l: u32, e: Expr) -> Stmt {
    st(StmtKind::Let(LocalId(l), e))
}

fn borrow(expr: Expr) -> Arg {
    Arg { mode: Mode::Borrow, expr }
}

/// `inc(i: U32) -> U32 { i }`.
fn inc() -> FnDef {
    def("inc", &[U], Vec::new(), Types::U32, block(Vec::new(), local(Types::U32, 0)))
}

fn block(stmts: Vec<Stmt>, value: Expr) -> Block {
    Block { stmts, value: Some(Box::new(value)) }
}

/// A function of the parameters `params` (locals `0..`, named `a0`, …),
/// then the locals `locals`.
fn def(name: &str, params: &[(Mode, CTy)], locals: Vec<Local>, ret: CTy, body: Block) -> FnDef {
    let ps = params.iter().enumerate().map(|(i, &(mode, ty))| Param { local: LocalId(i as u32), mode, ty });
    let mut all: Vec<Local> = params.iter().enumerate().map(|(i, p)| Local::value(format!("a{i}"), p.1)).collect();
    all.extend(locals);
    FnDef {
        env: 0,
        wrapper: false,
        name: name.into(),
        params: ps.collect(),
        ret,
        sret: false,
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
        rt: false,
        locals: all,
        body: Some(body),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
    }
}

/// The types of the module: `[U32; 4]`, `fn(U32) -> U32`, `fn!(U32) ->
/// U32` and `fn!(U32) -> Bool`.
#[derive(Clone, Copy)]
struct Tys {
    arr: CTy,
    ptr: CTy,
    clo: CTy,
    clo_bool: CTy,
}

const G: FnId = FnId(0);
const INC: FnId = FnId(1);
const TWO: FnId = FnId(2);
const F: usize = 3;
/// The locals of `f`.
const YS: u32 = 0;
const K: u32 = 1;
const P: u32 = 2;
const C: u32 = 3;
const D: u32 = 4;
const Q: u32 = 5;
const ZS: u32 = 6;
const E: u32 = 7;
const AL: u32 = 8;

const U: (Mode, CTy) = (Mode::Borrow, Types::U32);

/// `g(i: U32, xs: [U32; 4], k: U32) -> U32 env 2 { i }`, `inc(i: U32) ->
/// U32 { i }`, `two(i: U32, j: U32) -> U32 { i }` and `f(ys: [U32; 4], k:
/// U32, p: fn(U32) -> U32) -> U32` of the statements and the value `body`
/// gives (its locals `c`, `d`, `e` of `fn!(U32) -> U32`, `q` of `fn(U32) ->
/// U32`, `zs: [U32; 4]` and `al`, an alias of a closure).
fn module(body: impl FnOnce(Tys) -> (Vec<Stmt>, Expr)) -> Module {
    let mut m = Module::default();
    let arr = m.tys.intern(TyKind::Array(Types::U32, 4));
    let sig = |ret| Box::new(FnSig { params: vec![U], ret });
    let (ptr, clo) = (m.tys.intern(TyKind::FnPtr(sig(Types::U32))), m.tys.intern(TyKind::Closure(sig(Types::U32))));
    let clo_bool = m.tys.intern(TyKind::Closure(sig(Types::BOOL)));
    let t = Tys { arr, ptr, clo, clo_bool };
    let i = || block(Vec::new(), local(Types::U32, 0));
    m.fns.push(FnDef { env: 2, wrapper: false, ..def("g", &[U, (Mode::Borrow, arr), U], Vec::new(), Types::U32, i()) });
    m.fns.push(inc());
    m.fns.push(def("two", &[U, U], Vec::new(), Types::U32, i()));
    let locals = vec![
        Local::value("c", clo),
        Local::value("d", clo),
        Local::value("q", ptr),
        Local::value("zs", arr),
        Local::value("e", clo),
        Local { kind: LocalKind::Alias { write: false }, ..Local::value("al", clo) },
    ];
    let (stmts, value) = body(t);
    m.fns.push(def("f", &[(Mode::Borrow, arr), U, (Mode::Borrow, ptr)], locals, Types::U32, block(stmts, value)));
    m
}

/// `closure g [caps]`.
fn closure(t: Tys, caps: Vec<Expr>) -> Expr {
    x(t.clo, ExprKind::Closure { fn_: G, caps })
}

fn ys(t: Tys) -> Expr {
    local(t.arr, YS)
}

fn k() -> Expr {
    local(Types::U32, K)
}

/// `(callee).(arg)`.
fn call_value(callee: Expr, arg: Expr) -> Expr {
    x(Types::U32, ExprKind::Call { callee: Callee::Value(Box::new(callee)), args: vec![borrow(arg)] })
}

/// `let c = closure g [ys, k]; let d = as_closure(p); let q = fn inc`.
fn lets(t: Tys) -> Vec<Stmt> {
    vec![
        let_(C, closure(t, vec![ys(t), k()])),
        let_(D, x(t.clo, ExprKind::AsClosure(Box::new(local(t.ptr, P))))),
        let_(Q, x(t.ptr, ExprKind::FnRef(INC))),
    ]
}

/// [`lets`] and the statement `s`, of the value `c.(1)`.
fn then(s: impl FnOnce(Tys) -> Stmt) -> Module {
    module(|t| {
        let mut stmts = lets(t);
        stmts.push(s(t));
        (stmts, call_value(local(t.clo, C), lit(1)))
    })
}

/// [`lets`] of the value `value`.
fn of_value(value: impl FnOnce(Tys) -> Expr) -> Module {
    module(|t| (lets(t), value(t)))
}

/// [`lets`] with `let c = closure g [caps]` first.
fn closure_of(caps: impl FnOnce(Tys) -> Vec<Expr>) -> Module {
    module(|t| {
        let mut stmts = lets(t);
        stmts[0] = let_(C, closure(t, caps(t)));
        (stmts, lit(0))
    })
}

/// `if true { let zs = ys; let e = closure g [zs, k] } else {}`.
fn scoped(t: Tys) -> Stmt {
    let arm = Block { stmts: vec![let_(ZS, ys(t)), let_(E, closure(t, vec![local(t.arr, ZS), k()]))], value: None };
    let cond = x(Types::BOOL, ExprKind::Lit(Lit::Bool(true)));
    st(StmtKind::If(cond, arm, Block { stmts: Vec::new(), value: None }))
}

fn passes(mut m: Module) {
    m.fill_all_facts();
    assert_eq!(verify(&m), Ok(()));
}

fn rejected(mut m: Module, rule: Rule, message: &str) {
    m.fill_all_facts();
    let err = verify(&m).expect_err(message);
    assert!(err.rule == rule && err.message.contains(message), "{rule} {message}: {err}");
}

/// The calls of a value of each type, a closure that captures a local of
/// the top of the body (in a block expression too, which opens no scope),
/// one of a scope that is hoisted.
#[test]
fn the_right_forms_pass() {
    for value in [C, D] {
        passes(of_value(|t| call_value(local(t.clo, value), lit(1))));
    }
    passes(of_value(|t| call_value(local(t.ptr, Q), lit(1))));
    passes(then(|t| let_(E, closure(t, vec![ys(t), k()]))));
    passes(then(|t| {
        let inner = block(vec![let_(ZS, ys(t))], closure(t, vec![local(t.arr, ZS), k()]));
        let_(E, x(t.clo, ExprKind::Block(inner)))
    }));
    let mut hoisted = then(scoped);
    hoisted.fns[F].hoisted = vec![LocalId(ZS)];
    passes(hoisted);
}

#[test]
fn a_function_value_of_a_wrong_form_is_rejected() {
    let fn_ref = |g| module(|t| (vec![let_(Q, x(t.ptr, ExprKind::FnRef(g)))], lit(0)));
    rejected(fn_ref(TWO), Rule::V32, "the signature of `two` is not the one of its value");
    rejected(fn_ref(G), Rule::V32, "the value of `g`, of an environment, as a pointer");
    // `inc` of another result as the function 4; an `rt` one is of the
    // signature of a plain one (no `rt` in Core's, W8-09 U2a).
    let other = |f: FnDef| {
        let mut m = fn_ref(FnId(4));
        m.fns.push(FnDef { name: "other".into(), body: Some(block(Vec::new(), lit(0))), ..f });
        m
    };
    rejected(
        other(FnDef { ret: Types::BOOL, ..inc() }),
        Rule::V32,
        "the signature of `other` is not the one of its value",
    );
    passes(other(FnDef { rt: true, ..inc() }));
    let none = module(|t| (vec![let_(C, x(t.clo, ExprKind::Closure { fn_: INC, caps: Vec::new() }))], lit(0)));
    rejected(none, Rule::V32, "a closure of `inc` of 0 capture(s), of an environment of 0");
    rejected(closure_of(|t| vec![ys(t)]), Rule::V32, "a closure of `g` of 1 capture(s), of an environment of 2");
    rejected(closure_of(|t| vec![ys(t), ys(t)]), Rule::V32, "a capture of `g` not of the type of its parameter");
    let unstored = "a capture by address of no place stored as long as the function";
    let array = |t: Tys| vec![x(t.arr, ExprKind::Array(Vec::from([1, 2, 3, 4].map(lit)))), k()];
    rejected(closure_of(array), Rule::V32, unstored);
    rejected(then(scoped), Rule::V32, unstored);
    let wrong = "a value as a closure not from a pointer to the closure of its signature";
    let as_closure = |ty: fn(Tys) -> CTy, e: fn(Tys) -> Expr| {
        then(move |t| st(StmtKind::Expr(x(ty(t), ExprKind::AsClosure(Box::new(e(t)))))))
    };
    rejected(as_closure(|t| t.clo, |t| local(t.clo, C)), Rule::V32, wrong);
    rejected(as_closure(|t| t.clo_bool, |t| local(t.ptr, P)), Rule::V32, wrong);
}

/// A local of a `Closure` type is defined by one `let`, and neither written
/// nor named by an alias.
#[test]
fn a_local_of_a_closure_is_defined_once() {
    rejected(
        then(|t| let_(C, closure(t, vec![ys(t), k()]))),
        Rule::V32,
        "the local 3 of a `Closure` type defined again",
    );
    rejected(then(|t| st(StmtKind::Assign(Place::Local(LocalId(C)), local(t.clo, D)))), Rule::V32, "type written");
    let alias = then(|_| st(StmtKind::Alias(LocalId(AL), Place::Local(LocalId(C)))));
    rejected(alias, Rule::V32, "the local 3 of a `Closure` type named by an alias");
}

/// A call of a closure is of its signature (V-01); a call by name is of a
/// function of no environment.
#[test]
fn a_call_of_a_closure_or_of_a_function_of_an_environment_is_checked() {
    let bool_arg = x(Types::BOOL, ExprKind::Lit(Lit::Bool(true)));
    rejected(of_value(|t| call_value(local(t.clo, C), bool_arg)), Rule::V01, "argument: type mismatch");
    let by_name = |t: Tys| {
        let args = vec![borrow(lit(1)), borrow(ys(t)), borrow(k())];
        x(Types::U32, ExprKind::Call { callee: Callee::Fn(G), args })
    };
    rejected(of_value(by_name), Rule::V32, "a call by name of `g`, of an environment");
}

/// No `Closure` type is a part of another type, a value returned, a
/// parameter taken `move` or `inout` or the type of a `const`, and the
/// parameters of an environment are borrowed.
#[test]
fn a_closure_type_where_it_may_not_be_is_rejected() {
    let base = || of_value(|_| lit(0));
    let clo = |m: &Module| m.fns[F].locals[C as usize].ty;
    let part = "has a part of a `Closure` type";
    let mut tuple = base();
    let c = clo(&tuple);
    tuple.tys.intern(TyKind::Tuple(Box::new([c])));
    rejected(tuple, Rule::V32, part);
    let mut array = base();
    array.tys.intern(TyKind::Array(c, 2));
    rejected(array, Rule::V32, part);
    let mut sig = base();
    sig.tys.intern(TyKind::FnPtr(Box::new(FnSig { params: vec![(Mode::Inout, c)], ret: Types::U32 })));
    rejected(sig, Rule::V32, part);
    let mut returned = base();
    returned.tys.intern(TyKind::FnPtr(Box::new(FnSig { params: Vec::new(), ret: c })));
    rejected(returned, Rule::V32, part);
    let mut field = base();
    field.types.push(TypeDef { name: "S".into(), kind: TypeDefKind::Struct { fields: vec![("c".into(), c)] } });
    rejected(field, Rule::V32, "a field of a `Closure` type");
    let mut konst = base();
    let ptr = konst.fns[F].locals[Q as usize].ty;
    let init = x(c, ExprKind::AsClosure(Box::new(x(ptr, ExprKind::FnRef(INC)))));
    konst.consts.push(ConstDef::new("K".into(), c, init.span, onsa_sema::DefId(0), ConstInit::Expr(init)));
    rejected(konst, Rule::V32, "a `const` of a `Closure` type");
    let mut ret = base();
    ret.fns.push(def("r", &[(Mode::Borrow, c)], Vec::new(), c, block(Vec::new(), local(c, 0))));
    rejected(ret, Rule::V32, "`r`: it returns a `Closure`");
    let mut moved = base();
    moved.fns.push(def("mv", &[(Mode::Move, c)], Vec::new(), Types::U32, block(Vec::new(), lit(0))));
    rejected(moved, Rule::V32, "`mv`: a parameter of a `Closure` type taken `move` or `inout`");
    let mut inout_env = base();
    inout_env.fns[G.0 as usize].params[2].mode = Mode::Inout;
    rejected(inout_env, Rule::V32, "`g`: of an environment of parameters not all borrowed");
    let mut too_many = base();
    too_many.fns[INC.0 as usize].env = 2;
    rejected(too_many, Rule::V32, "`inc`: of an environment of parameters not all borrowed");
}
