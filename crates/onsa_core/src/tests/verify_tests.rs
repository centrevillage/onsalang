//! The verifier (W8-02): each of its checks broken alone, in a Core made by
//! hand, is rejected as a value (never a panic) with the number of its rule
//! (`design/04-core.md`) and the position of the node that breaks it.
//!
//! W8-14: the verifier matches the kinds of the types of a module one level
//! deep without interning: a struct literal, a variant, a field, the view of
//! a `Span` and an argument of a call of another type are rejected, each
//! with the type it has and the one it is in.

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::lower::flow::Given;
use crate::prim::{MathFn, Prim, Shape, sig};
use crate::{Rule, VerifyError, verify};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

/// The position of the node that breaks a rule.
fn at() -> Span {
    Span::new(FileId(0), 7, 9)
}

fn lit(ty: CTy, l: Lit) -> Expr {
    Expr::new(ty, sp(), ExprKind::Lit(l))
}

fn one() -> Expr {
    lit(Types::U32, Lit::Int(1))
}

fn f(name: &str, params: Vec<Param>, ret: CTy, locals: Vec<Local>, stmts: Vec<Stmt>, value: Expr) -> FnDef {
    let body = Some(Block { stmts, value: Some(Box::new(value)) });
    let (span, sret) = (sp(), false);
    FnDef {
        env: 0,
        wrapper: false,
        name: name.into(),
        params,
        ret,
        sret,
        rt: false,
        locals,
        body,
        span,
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

/// A module of the struct `S { a: U32 }` and the enum `E { A(U32) }`.
fn base() -> Module {
    let mut m = Module::default();
    m.types.push(TypeDef { name: "S".into(), kind: TypeDefKind::Struct { fields: vec![("a".into(), Types::U32)] } });
    m.types
        .push(TypeDef { name: "E".into(), kind: TypeDefKind::Enum { variants: vec![("A".into(), vec![Types::U32])] } });
    m
}

/// `m` with the function `g` of `value`, returned (by `sret` when it is an aggregate).
fn with_g(mut m: Module, value: Expr) -> Module {
    let sret = m.tys.is_aggregate(value.ty);
    m.fns.push(f("g", vec![], value.ty, vec![], vec![], value));
    m.fns.last_mut().expect("g").sret = sret;
    crate::lower::result::place(&mut m);
    m
}

/// `m` with the function `g` of the statement `e` and no value.
fn with_stmt(mut m: Module, e: Expr) -> Module {
    let stmts = vec![Stmt { span: sp(), kind: StmtKind::Expr(e) }];
    m.fns.push(f("g", vec![], Types::UNIT, vec![], stmts, lit(Types::UNIT, Lit::Unit)));
    m
}

/// `m`, its facts filled, is rejected by `rule` with `message`.
fn rejected(m: &Module, rule: Rule, message: &str) -> VerifyError {
    let mut m = m.clone();
    m.fill_all_facts();
    rejected_as_is(&m, rule, message)
}

/// `m`, as it is (a table whose facts cannot be filled), is rejected by `rule` with `message`.
fn rejected_as_is(m: &Module, rule: Rule, message: &str) -> VerifyError {
    let err = verify(m).expect_err(message);
    assert!(err.message.contains(message) && err.rule == rule, "{rule}: {err}");
    err
}

/// A type at the index `i` of another table (only a table makes one).
fn foreign(i: usize) -> CTy {
    let mut other = Types::default();
    (0..).map(|n| other.intern(TyKind::Array(Types::U32, n))).find(|t| t.index() == i).expect("a type")
}

#[test]
fn a_struct_literal_or_a_variant_of_another_type_is_rejected() {
    let one = || vec![(0, lit(Types::U32, Lit::Int(1)))];
    let m = base();
    rejected(
        &with_g(m, Expr::new(Types::BOOL, sp(), ExprKind::Struct { ty: TypeId(0), fields: one() })),
        Rule::V01,
        "struct literal: type mismatch `S` vs `Bool`",
    );
    let mut m = base();
    m.types.push(TypeDef { name: "T".into(), kind: TypeDefKind::Struct { fields: vec![("a".into(), Types::U32)] } });
    let t = m.tys.intern(TyKind::Struct(TypeId(2)));
    rejected(
        &with_g(m, Expr::new(t, sp(), ExprKind::Struct { ty: TypeId(0), fields: one() })),
        Rule::V01,
        "struct literal: type mismatch `S` vs `T`",
    );
    let variant = ExprKind::Variant { ty: TypeId(1), tag: 0, fields: vec![lit(Types::U32, Lit::Int(1))] };
    rejected(&with_g(base(), Expr::new(Types::BOOL, sp(), variant)), Rule::V01, "variant: type mismatch `E` vs `Bool`");
}

/// V-01 (W8-03): a struct literal gives each field once, in the order of
/// evaluation (written `b` then `a` is one): a field given twice or left out
/// is rejected, and a number past the declaration is V-20.
#[test]
fn a_struct_literal_gives_each_field_exactly_once() {
    let mut m = base();
    let fields = vec![("a".into(), Types::U32), ("b".into(), Types::U32)];
    m.types.push(TypeDef { name: "P".into(), kind: TypeDefKind::Struct { fields } });
    let p = m.tys.intern(TyKind::Struct(TypeId(2)));
    let of = |fields: &[u32]| {
        let fields = fields.iter().map(|&k| (k, lit(Types::U32, Lit::Int(1)))).collect();
        let mut m = with_g(m.clone(), Expr::new(p, sp(), ExprKind::Struct { ty: TypeId(2), fields }));
        m.fill_all_facts();
        m
    };
    assert!(verify(&of(&[1, 0])).is_ok(), "{:?}", verify(&of(&[1, 0])));
    rejected(&of(&[0, 0]), Rule::V01, "struct literal field 0 given twice");
    rejected(&of(&[1, 1]), Rule::V01, "struct literal field 1 given twice");
    rejected(&of(&[1]), Rule::V01, "struct literal field count");
    rejected(&of(&[0, 1, 1]), Rule::V01, "struct literal field count");
    rejected(&of(&[0, 2]), Rule::V20, "struct literal field 2 out of range");
}

#[test]
fn a_field_a_view_or_an_argument_of_another_type_is_rejected() {
    let mut m = base();
    let s = m.tys.intern(TyKind::Struct(TypeId(0)));
    let fields = vec![(0, lit(Types::BOOL, Lit::Bool(true)))];
    rejected(
        &with_g(m, Expr::new(s, sp(), ExprKind::Struct { ty: TypeId(0), fields })),
        Rule::V01,
        "struct field: type mismatch `Bool` vs `U32`",
    );
    // `Span[U8]` of a `[U32; 2]`.
    let mut m = base();
    let arr = m.tys.intern(TyKind::Array(Types::U32, 2));
    let view8 = m.tys.intern(TyKind::Span(Types::int(IntKind::U8)));
    let two = Expr::new(arr, sp(), ExprKind::Array(vec![lit(Types::U32, Lit::Int(1)), lit(Types::U32, Lit::Int(2))]));
    let a = Expr::new(arr, sp(), ExprKind::Local(LocalId(0)));
    let view = Expr::new(view8, sp(), ExprKind::SpanOf(Box::new(a)));
    let let_ = Stmt { span: sp(), kind: StmtKind::Let(LocalId(0), two) };
    m.fns.push(f("g", vec![], view8, vec![Local::value("a", arr)], vec![let_], view));
    rejected(&m, Rule::V01, "span: type mismatch `Span[U32]` vs `Span[U8]`");
    // A `Bool` for the `U32` of `callee`.
    let mut m = base();
    let x = Param { local: LocalId(0), mode: Mode::Borrow, ty: Types::U32 };
    let read = Expr::new(Types::U32, sp(), ExprKind::Local(LocalId(0)));
    m.fns.push(f("callee", vec![x], Types::U32, vec![Local::value("x", Types::U32)], vec![], read));
    let args = vec![Arg { mode: Mode::Borrow, expr: lit(Types::BOOL, Lit::Bool(true)) }];
    rejected(
        &with_g(m, Expr::new(Types::U32, sp(), ExprKind::Call { callee: Callee::Fn(FnId(0)), args })),
        Rule::V01,
        "argument: type mismatch `Bool` vs `U32`",
    );
}

/// An error is at the node that breaks the rule: a part's own, or past its
/// parts the parent's.
#[test]
fn an_error_has_the_position_of_its_node() {
    let big = Expr::new(Types::int(IntKind::U8), at(), ExprKind::Lit(Lit::Int(999)));
    let neg = ExprKind::Unary(UnOp::Neg, Box::new(big));
    let err =
        rejected(&with_g(base(), Expr::new(Types::int(IntKind::U8), sp(), neg)), Rule::V01, "out of range for U8");
    assert_eq!(err.span, Some(at()), "{err}");
    let t = lit(Types::BOOL, Lit::Bool(true));
    let add =
        ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Checked, lhs: Box::new(t.clone()), rhs: Box::new(t) };
    let err = rejected(&with_g(base(), Expr::new(Types::BOOL, at(), add)), Rule::V01, "arithmetic on a non-numeric");
    assert_eq!(err.span, Some(at()), "{err}");
}

/// The checks of the forms that are not types (V-01 for a test, V-03 to
/// V-08, V-14), each with its number.
#[test]
fn each_rule_of_a_form_is_rejected_with_its_number() {
    let x = || Param { local: LocalId(0), mode: Mode::Inout, ty: Types::U32 };
    let xs = || vec![Local::value("x", Types::U32)];
    let unit = || lit(Types::UNIT, Lit::Unit);
    let mut m = base();
    m.fns.push(f("t", vec![x()], Types::UNIT, xs(), vec![], unit()));
    m.fns[0].test = Some(TestMark { module: "m".into(), name: "t".into() });
    rejected(&m, Rule::V01, "a test function with parameters or a value");
    let cast = ExprKind::Cast(Box::new(lit(Types::BOOL, Lit::Bool(true))));
    rejected(&with_g(base(), Expr::new(Types::U32, sp(), cast)), Rule::V03, "`Bool` as `U32` is no widening");
    // `callee(inout x: U32)` given a literal; a primitive too.
    let mut m = base();
    m.fns.push(f("callee", vec![x()], Types::UNIT, xs(), vec![], unit()));
    let args = || vec![Arg { mode: Mode::Inout, expr: one() }];
    let call = ExprKind::Call { callee: Callee::Fn(FnId(0)), args: args() };
    rejected(&with_stmt(m.clone(), Expr::new(Types::UNIT, sp(), call)), Rule::V05, "inout argument is not a place");
    let prim = ExprKind::Prim { prim: Prim::BufZeroed, args: args() };
    rejected(&with_stmt(base(), Expr::new(Types::UNIT, sp(), prim)), Rule::V05, "inout primitive argument");
    // An `rt` function calling a non-`rt` one, and allocating.
    let rt = |mut m: Module| {
        m.fns.last_mut().expect("g").rt = true;
        m
    };
    let mut m = base();
    let b = Param { local: LocalId(0), mode: Mode::Borrow, ty: Types::U32 };
    m.fns.push(f("callee", vec![b], Types::UNIT, xs(), vec![], unit()));
    let call = ExprKind::Call { callee: Callee::Fn(FnId(0)), args: vec![Arg { mode: Mode::Borrow, expr: one() }] };
    rejected(&rt(with_stmt(m, Expr::new(Types::UNIT, sp(), call))), Rule::V06, "rt function calls non-rt `callee`");
    let zeroed = ExprKind::Prim { prim: Prim::BufZeroed, args: vec![Arg { mode: Mode::Borrow, expr: one() }] };
    rejected(&rt(with_stmt(base(), Expr::new(Types::UNIT, sp(), zeroed))), Rule::V06, "non-rt primitive `buf.zeroed`");
    let mut m = base();
    let stmts = vec![Stmt { span: sp(), kind: StmtKind::Break(0) }];
    m.fns.push(f("g", vec![], Types::UNIT, vec![], stmts, unit()));
    rejected(&m, Rule::V07, "break / continue outside a loop");
    // A `Switch` of a tag twice, and of no arm.
    let mut m = base();
    let e = m.tys.intern(TyKind::Enum(TypeId(1)));
    let a = Expr::new(e, sp(), ExprKind::Variant { ty: TypeId(1), tag: 0, fields: vec![one()] });
    let arm = || (0, Block { stmts: vec![], value: Some(Box::new(one())) });
    let switch = |arms| ExprKind::Switch { scrutinee: Box::new(a.clone()), arms, default: None };
    rejected(&with_g(m.clone(), Expr::new(Types::U32, sp(), switch(vec![arm(), arm()]))), Rule::V08, "or duplicated");
    rejected(&with_g(m, Expr::new(Types::U32, sp(), switch(vec![]))), Rule::V08, "does not cover every variant");
    // `sret` on a function of a scalar.
    let mut m = with_g(base(), one());
    m.fns[0].sret = true;
    rejected(&m, Rule::V14, "sret flag does not match the return type");
}

/// V-14 (W8-05 U4): the local of the result of an `sret` function with a
/// body is one, of a value of its own of the type returned, not hoisted;
/// of its `let`, every tail is a whole read of it (NRVO), else the body
/// does not name it. Each broken alone.
#[test]
fn the_local_of_the_result_is_one_of_the_type_returned() {
    let mut m = base();
    let s = m.tys.intern(TyKind::Struct(TypeId(0)));
    let lit_s = || Expr::new(s, sp(), ExprKind::Struct { ty: TypeId(0), fields: vec![(0, one())] });
    let st = |kind| Stmt { span: sp(), kind };
    let c = Param { local: LocalId(0), mode: Mode::Borrow, ty: Types::BOOL };
    let locals = vec![Local::value("c", Types::BOOL), Local::value("b", s)];
    let b = Expr::new(s, sp(), ExprKind::Local(LocalId(1)));
    // g(c) -> S sret b { let b = S { a: 1 }; b }
    m.fns.push(f("g", vec![c], s, locals, vec![st(StmtKind::Let(LocalId(1), lit_s()))], b));
    m.fns[0].sret = true;
    crate::lower::result::place(&mut m);
    assert_eq!(m.fns[0].ret_local, Some(ResultLocal { local: LocalId(1), by: ResultBy::Let }));
    let mut ok = m.clone();
    ok.fill_all_facts();
    verify(&ok).expect("the NRVO");
    let broken = |change: &dyn Fn(&mut FnDef), message: &str| {
        let mut m = m.clone();
        change(&mut m.fns[0]);
        rejected(&m, Rule::V14, message);
    };
    broken(&|f| f.ret_local = None, "an sret function with no local of its result");
    broken(&|f| f.sret = false, "sret flag does not match");
    broken(
        &|f| f.ret_local.as_mut().unwrap().local = LocalId(0),
        "the local 0 of the result is of no value of its own",
    );
    broken(&|f| f.locals[1].kind = LocalKind::Alias { write: false }, "is of no value of its own");
    broken(&|f| f.hoisted = vec![LocalId(1)], "the local 1 of the result is hoisted");
    // `if c { return S { a: 1 } }` before the tail `b`.
    let early = |f: &mut FnDef| {
        let back = Block { stmts: vec![st(StmtKind::Return(Some(lit_s())))], value: None };
        let c = lit(Types::BOOL, Lit::Bool(true));
        f.body.as_mut().unwrap().stmts.push(st(StmtKind::If(c, back, Block::default())));
    };
    broken(&early, "is built (NRVO), and a value returned is another");
    // g(c) -> S sret { S { a: 1 } }: of a new local of another type, or named by the body.
    let mut m = base();
    m.tys.intern(TyKind::Struct(TypeId(0)));
    let mut m = with_g(m, lit_s());
    assert_eq!(m.fns[0].ret_local, Some(ResultLocal { local: LocalId(0), by: ResultBy::Unnamed }));
    m.fns[0].locals[0].ty = Types::U32;
    rejected(&m, Rule::V14, "the local 0 of the result is of another type than the result");
    m.fns[0].locals[0].ty = s;
    let named = Expr::new(s, sp(), ExprKind::Local(LocalId(0)));
    m.fns[0].body.as_mut().unwrap().stmts.push(st(StmtKind::Expr(named)));
    rejected(&m, Rule::V14, "the local 0 of the result is named by the body, and made by none");
    // On a function of a scalar.
    let mut m = with_g(base(), one());
    m.fns[0].locals.push(Local::value("r", Types::U32));
    m.fns[0].ret_local = Some(ResultLocal { local: LocalId(0), by: ResultBy::Let });
    rejected(&m, Rule::V14, "the local 0 of the result is of a function of no sret");
}

/// V-20 in a function: each id out of range, and a struct literal or a
/// field read of an opaque type.
#[test]
fn an_id_out_of_range_in_an_item_is_rejected() {
    let unit = |kind| Expr::new(Types::UNIT, at(), kind);
    let mut m = base();
    let far = m.leaf(foreign(500), at());
    let err = rejected(&with_stmt(m, far), Rule::V20, "ty 500 out of");
    assert_eq!((err.span, err.fn_name.as_str()), (Some(at()), "g"), "{err}");
    let local = Expr::new(Types::U32, at(), ExprKind::Local(LocalId(9)));
    rejected(&with_stmt(base(), local.clone()), Rule::V20, "local out of range");
    let mut m = base();
    m.consts.push(ConstDef::new("K".into(), Types::U32, local.span, onsa_sema::DefId(0), ConstInit::Expr(local)));
    rejected(&m, Rule::V20, "local used outside a function");
    rejected(&with_stmt(base(), unit(ExprKind::Const(ConstId(9)))), Rule::V20, "const 9 out of range");
    let call = ExprKind::Call { callee: Callee::Fn(FnId(9)), args: vec![] };
    rejected(&with_stmt(base(), unit(call)), Rule::V20, "call to an unknown fn");
    let panic = ExprKind::Panic { msg: MsgId(9), origin: PanicOrigin::Panic, shown: vec![] };
    rejected(&with_stmt(base(), unit(panic)), Rule::V20, "panic message out of range");
    let s = unit(ExprKind::Struct { ty: TypeId(9), fields: vec![] });
    rejected(&with_stmt(base(), s), Rule::V20, "type 9 out of range");
    let v = unit(ExprKind::Variant { ty: TypeId(9), tag: 0, fields: vec![] });
    rejected(&with_stmt(base(), v), Rule::V20, "type 9 out of range");
    // The numbers of a field, an element, a variant and a payload.
    let mut m = base();
    let (s, e) = (m.tys.intern(TyKind::Struct(TypeId(0))), m.tys.intern(TyKind::Enum(TypeId(1))));
    let pair = m.tys.intern(TyKind::Tuple(Box::new([Types::U32])));
    let mut of = |ty| Box::new(m.leaf(ty, sp()));
    let (s, pair, e_) = (of(s), of(pair), of(e));
    let field = |base, index| Expr::new(Types::U32, at(), ExprKind::Field { base, index });
    rejected(&with_g(m.clone(), field(s, 3)), Rule::V20, "field index out of range");
    rejected(&with_g(m.clone(), field(pair, 2)), Rule::V20, "tuple index out of range");
    let v = Expr::new(e, at(), ExprKind::Variant { ty: TypeId(1), tag: 5, fields: vec![] });
    rejected(&with_g(m.clone(), v), Rule::V20, "variant tag out of range");
    for (tag, index, message) in [(5, 0, "payload tag out of range"), (0, 3, "payload index out of range")] {
        let p = ExprKind::Payload { base: e_.clone(), tag, index };
        rejected(&with_g(m.clone(), Expr::new(Types::U32, at(), p)), Rule::V20, message);
    }
    // An opaque type: neither a literal nor a field read of it.
    m.types.push(TypeDef { name: "O".into(), kind: TypeDefKind::Opaque });
    let o = m.tys.intern(TyKind::Struct(TypeId(2)));
    let lit_o = Expr::new(o, at(), ExprKind::Struct { ty: TypeId(2), fields: vec![] });
    rejected(&with_stmt(m.clone(), lit_o), Rule::V20, "struct literal of an opaque type");
    let o = Box::new(m.leaf(o, sp()));
    rejected(&with_g(m, field(o, 0)), Rule::V20, "field access on an opaque type");
}

/// V-20 in the tables, before any item: the parts of a type before it, the
/// definitions of struct and enum types, every id of a table, the facts.
#[test]
fn the_tables_of_a_module_are_checked_before_its_items() {
    // A part out of the table, and a part in it but not before its type.
    let mut m = base();
    m.tys.intern(TyKind::Array(foreign(200), 1));
    rejected_as_is(&m, Rule::V20, "has the part 200 not before it");
    let mut m = base();
    let n = m.tys.kinds().len();
    m.tys.intern(TyKind::Tuple(Box::new([Types::U32, foreign(n + 1)])));
    m.tys.intern(TyKind::Array(Types::U32, 7));
    let err = rejected_as_is(&m, Rule::V20, &format!("ty {n} has the part {} not before it", n + 1));
    assert_eq!((err.fn_name.as_str(), err.span), ("the type table", None), "{err}");
    // The dump of it marks the part, so that a table with a cycle dumps too.
    let t = m.tys.ids().nth(n).expect("the tuple");
    assert_eq!(crate::dump::type_name(&m, t), format!("(U32, <bad ty {}>)", n + 1));
    // A type that is its own part: rejected, and its dump ends.
    let mut m = base();
    let own = m.tys.intern(TyKind::Array(foreign(n), 1));
    rejected_as_is(&m, Rule::V20, &format!("ty {n} has the part {n} not before it"));
    assert_eq!(crate::dump::type_name(&m, own), format!("[<bad ty {n}>; 1]"));
    for k in [TyKind::Struct(TypeId(1)), TyKind::Enum(TypeId(0)), TyKind::Struct(TypeId(9))] {
        let mut m = base();
        m.tys.intern(k);
        rejected_as_is(&m, Rule::V20, "is of no definition of its kind");
    }
    let mut m = base();
    m.types.push(TypeDef { name: "T".into(), kind: TypeDefKind::Struct { fields: vec![("a".into(), foreign(300))] } });
    assert_eq!(rejected_as_is(&m, Rule::V20, "ty 300 out of range").fn_name, "T");
    let mut m = base();
    m.consts.push(ConstDef::new("K".into(), foreign(300), sp(), onsa_sema::DefId(0), ConstInit::Expr(one())));
    rejected_as_is(&m, Rule::V20, "ty 300 out of range");
    // A function: the type of a local, the local of a parameter, a hoisted local.
    let mut m = with_g(base(), one());
    m.fns[0].locals.push(Local::value("x", foreign(300)));
    rejected_as_is(&m, Rule::V20, "ty 300 out of range");
    let mut m = with_g(base(), one());
    m.fns[0].params.push(Param { local: LocalId(0), mode: Mode::Borrow, ty: Types::U32 });
    rejected(&m, Rule::V20, "parameter local out of range");
    let mut m = with_g(base(), one());
    m.fns[0].hoisted.push(LocalId(4));
    rejected(&m, Rule::V20, "hoisted local 4 out of range");
    // The copies, the facts.
    let mut m = with_g(base(), one());
    m.moves.push(MoveSite {
        fn_: FnId(9),
        span: sp(),
        ty: Types::U32,
        kind: MoveKind::Copy,
        count: Some(1),
        why: None,
    });
    rejected(&m, Rule::V20, "a copy of fn 9 out of range");
    // The first local out of range.
    let mut m = with_g(base(), one());
    let n = m.fns[0].locals.len() as u32;
    m.copy_why.insert((FnId(0), sp(), LocalId(n)), CopyWhy::Chosen(sp()));
    rejected(&m, Rule::V20, &format!("a reason of local {n} out of range"));
    let err = rejected_as_is(&with_g(base(), one()), Rule::V20, "the facts do not cover the type table");
    assert_eq!(err.fn_name, "the facts");
    // The functions and the types of a flow.
    let m = crate::tests::core("pub flow f(x: F32 at sample) -> F32 at sample {\n  x\n}\n");
    let mut tick = m.clone();
    tick.flows[0].fns.tick = FnId(999);
    rejected_as_is(&tick, Rule::V20, "fn 999 out of range");
    let mut state = m;
    state.flows[0].fns.state = TypeId(999);
    rejected_as_is(&state, Rule::V20, "type 999 out of range");
}

/// Another position than the one of `sp()` and of `at()`.
fn other() -> Span {
    Span::new(FileId(0), 20, 25)
}

#[test]
fn a_rule_is_shown_by_its_number() {
    use Rule::*;
    let all = [
        V01, V02, V03, V04, V05, V06, V07, V08, V09, V10, V11, V12, V13, V14, V15, V16, V17, V18, V20, V21, V22, V23,
        V24, V25, V26, V28, V29, V30, V32, V37,
    ];
    let shown: Vec<String> = all.iter().map(|r| r.to_string()).collect();
    let numbers = (1..=18).chain([20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 37]);
    assert_eq!(shown, numbers.map(|i| format!("V-{i:02}")).collect::<Vec<_>>());
}

/// The position of an error in a statement, past a statement at the node
/// around it, and in the initializer of a `const`.
#[test]
fn an_error_of_a_statement_or_a_const_has_its_position() {
    let let_ = Stmt { span: at(), kind: StmtKind::Let(LocalId(0), lit(Types::BOOL, Lit::Bool(true))) };
    let mut m = base();
    let a = vec![Local::value("a", Types::U32)];
    m.fns.push(f("g", vec![], Types::UNIT, a, vec![let_], lit(Types::UNIT, Lit::Unit)));
    assert_eq!(rejected(&m, Rule::V01, "let: type mismatch").span, Some(at()));
    let stmt = Stmt { span: other(), kind: StmtKind::Expr(lit(Types::UNIT, Lit::Unit)) };
    let b = Block { stmts: vec![stmt], value: Some(Box::new(lit(Types::BOOL, Lit::Bool(true)))) };
    let e = Expr::new(Types::U32, at(), ExprKind::Block(b));
    assert_eq!(rejected(&with_g(base(), e), Rule::V01, "block: type mismatch").span, Some(at()));
    let mut m = base();
    let init = Expr::new(Types::BOOL, at(), ExprKind::Lit(Lit::Bool(true)));
    m.consts.push(ConstDef::new("K".into(), Types::U32, init.span, onsa_sema::DefId(0), ConstInit::Expr(init)));
    assert_eq!(rejected(&m, Rule::V01, "const initializer: type mismatch").span, Some(at()));
}

/// A tag of a non-enum and a field read of an enum are of the types (V-01).
#[test]
fn a_tag_or_a_field_of_the_wrong_kind_is_rejected() {
    let mut m = base();
    let tag = ExprKind::Tag(Box::new(m.leaf(Types::U32, sp())));
    rejected(&with_g(m, Expr::new(Types::U32, at(), tag)), Rule::V01, "tag of a non-enum");
    let mut m = base();
    let e = m.tys.intern(TyKind::Enum(TypeId(1)));
    let field = ExprKind::Field { base: Box::new(m.leaf(e, sp())), index: 0 };
    rejected(&with_g(m, Expr::new(Types::U32, at(), field)), Rule::V01, "field access on `E`");
}

/// The terms of the tables of a function, one past the end of each table,
/// and the arm of a `Switch` past its variants.
#[test]
fn each_term_of_the_tables_is_checked() {
    // A function with no body: its result, its parameter.
    let unit = || lit(Types::UNIT, Lit::Unit);
    let x = |ty| Param { local: LocalId(0), mode: Mode::Borrow, ty };
    let xs = || vec![Local::value("x", Types::U32)];
    for (params, ret) in [(vec![], foreign(300)), (vec![x(foreign(300))], Types::UNIT)] {
        let mut m = base();
        m.fns.push(FnDef { body: None, ..f("g", params, ret, xs(), vec![], unit()) });
        rejected(&m, Rule::V20, "ty 300 out of range");
    }
    // The type of a parameter is a table's (V-20), not a mismatch (V-01).
    let mut m = base();
    m.fns.push(f("g", vec![x(foreign(300))], Types::UNIT, xs(), vec![], unit()));
    rejected(&m, Rule::V20, "ty 300 out of range");
    // One past the end: a field, a payload, a copy, a fn, a message.
    let mut m = base();
    let n = m.tys.kinds().len();
    m.types.push(TypeDef { name: "T".into(), kind: TypeDefKind::Struct { fields: vec![("a".into(), foreign(n))] } });
    rejected_as_is(&m, Rule::V20, &format!("ty {n} out of range"));
    let mut m = base();
    m.types
        .push(TypeDef { name: "T".into(), kind: TypeDefKind::Enum { variants: vec![("A".into(), vec![foreign(n)])] } });
    rejected_as_is(&m, Rule::V20, &format!("ty {n} out of range"));
    let copy = |fn_, ty| MoveSite { fn_, span: sp(), ty, kind: MoveKind::Copy, count: Some(1), why: None };
    let mut m = with_g(base(), one());
    m.moves.push(copy(FnId(0), foreign(n)));
    rejected_as_is(&m, Rule::V20, &format!("ty {n} out of range"));
    let mut m = with_g(base(), one());
    m.moves.push(copy(FnId(1), Types::U32));
    rejected(&m, Rule::V20, "fn 1 out of range");
    let panic = ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: vec![] };
    rejected(&with_stmt(base(), Expr::new(Types::UNIT, at(), panic)), Rule::V20, "panic message out of range");
    // An arm of a tag at the number of the variants, or past it.
    for tag in [1, 2, 300] {
        let mut m = base();
        let e = m.tys.intern(TyKind::Enum(TypeId(1)));
        let a = Expr::new(e, sp(), ExprKind::Variant { ty: TypeId(1), tag: 0, fields: vec![one()] });
        let arm = |t| (t, Block { stmts: vec![], value: Some(Box::new(one())) });
        let sw = ExprKind::Switch { scrutinee: Box::new(a), arms: vec![arm(0), arm(tag)], default: None };
        rejected(&with_g(m, Expr::new(Types::U32, sp(), sw)), Rule::V08, "out of range or duplicated");
    }
}

/// Each function and each type of a flow is in range.
#[test]
fn each_function_and_type_of_a_flow_is_checked() {
    use crate::lower::flow::FlowMeta;
    use onsa_sema::clock::ClockStage;
    let m = crate::tests::core("pub flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {\n  x * g\n}\n");
    let fl = &m.flows[0];
    assert!(!fl.params.is_empty() && !fl.sig_inputs.is_empty() && !fl.outputs.is_empty());
    let far = foreign(m.tys.kinds().len() + 7);
    type Set = fn(&mut FlowMeta, CTy);
    let sets: [(&str, Set); 16] = [
        ("config", |fl, _| fl.fns.config = Some(TypeId(999))),
        ("params", |fl, _| fl.fns.params = Some(TypeId(999))),
        ("out", |fl, _| fl.fns.out = TypeId(999)),
        ("init", |fl, _| fl.fns.init = FnId(999)),
        ("reset", |fl, _| fl.fns.reset = FnId(999)),
        ("ctl", |fl, _| fl.fns.ctl = FnId(999)),
        ("process", |fl, _| fl.fns.process = Some(FnId(999))),
        ("process_inplace", |fl, _| fl.fns.process_inplace = Some(FnId(999))),
        ("render", |fl, _| fl.fns.render = Some(FnId(999))),
        ("params_default", |fl, _| fl.fns.params_default = Some(FnId(999))),
        ("reset_kept", |fl, _| fl.fns.reset_kept = Some(FnId(999))),
        ("stages", |fl, _| fl.fns.stages = vec![(ClockStage::SAMPLE, FnId(999))]),
        ("events", |fl, _| fl.fns.events.push((ClockStage::SAMPLE, FnId(999)))),
        ("a param", |fl, t| fl.params[0].1 = t),
        ("a signal input", |fl, t| fl.sig_inputs[0].1 = t),
        ("an output", |fl, t| fl.outputs[0].1 = t),
    ];
    for (name, set) in sets {
        let mut m = m.clone();
        set(&mut m.flows[0], far);
        let err = verify(&m).expect_err(name);
        assert!(err.rule == Rule::V20 && err.fn_name == m.flows[0].name, "{name}: {err}");
    }
}

fn st(span: Span, kind: StmtKind) -> Stmt {
    Stmt { span, kind }
}

fn block(stmts: Vec<Stmt>, value: Expr) -> Block {
    Block { stmts, value: Some(Box::new(value)) }
}

/// A block expression of `stmts` and then the value `value`.
fn inline(stmts: Vec<Stmt>, value: Expr) -> Expr {
    Expr::new(value.ty, sp(), ExprKind::Block(block(stmts, value)))
}

fn yes() -> Expr {
    lit(Types::BOOL, Lit::Bool(true))
}

/// `g` of the locals `a` and `b` (`U32`): its statements `stmts`, then the
/// value of the local `l`, read at `at()`.
fn reads(l: u32, stmts: Vec<Stmt>) -> Module {
    let mut m = base();
    m.messages.push("m".into());
    let ab = vec![Local::value("a", Types::U32), Local::value("b", Types::U32)];
    m.fns.push(f("g", vec![], Types::U32, ab, stmts, Expr::new(Types::U32, at(), ExprKind::Local(LocalId(l)))));
    m
}

/// V-04: a local is seen from its definition to the end of its scope. A
/// block a backend opens and a child not always evaluated close the names
/// defined in them; a block expression does not (W8-02, the `tick` of a
/// flow); an assignment defines nothing.
#[test]
fn a_local_is_seen_in_its_scope_only() {
    let let_a = || st(sp(), StmtKind::Let(LocalId(0), one()));
    let unit = || lit(Types::UNIT, Lit::Unit);
    let empty = || block(vec![], unit());
    let expr = |e| st(sp(), StmtKind::Expr(e));
    let if_expr = |then| ExprKind::IfExpr { cond: Box::new(yes()), then, else_: empty() };
    let logic = ExprKind::Logic { op: LogicOp::And, lhs: Box::new(yes()), rhs: Box::new(inline(vec![let_a()], yes())) };
    let panic =
        ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: vec![inline(vec![let_a()], one())] };
    let past = [
        ("an arm of an if", st(sp(), StmtKind::If(yes(), block(vec![let_a()], unit()), empty()))),
        ("an arm of an if expression", expr(Expr::new(Types::UNIT, sp(), if_expr(block(vec![let_a()], unit()))))),
        ("the body of a while", st(sp(), StmtKind::While(yes(), block(vec![let_a()], unit())))),
        ("the right operand of a logic", expr(Expr::new(Types::BOOL, sp(), logic))),
        ("the condition of a while", st(sp(), StmtKind::While(inline(vec![let_a()], yes()), empty()))),
    ];
    for (name, s) in past {
        let err = rejected(&reads(0, vec![s]), Rule::V04, "local `a` read before definition");
        assert_eq!(err.span, Some(at()), "{name}: {err}");
    }
    // A value a panic shows holds no `let` (V-23, before the read past it).
    rejected(&reads(0, vec![expr(Expr::new(Types::UNIT, sp(), panic))]), Rule::V23, "shows 1 values");
    // The condition of a while is not seen in its body.
    let body = block(vec![st(sp(), StmtKind::Expr(Expr::new(Types::U32, at(), ExprKind::Local(LocalId(0)))))], unit());
    let s = st(sp(), StmtKind::While(inline(vec![let_a()], yes()), body));
    assert_eq!(rejected(&reads(1, vec![let_b(), s]), Rule::V04, "local `a` read").span, Some(at()));
    // The variable of a `for` past its body; an assignment to a local never defined.
    let for_ = st(sp(), StmtKind::for_excluded(LocalId(1), one(), one(), empty()));
    assert_eq!(rejected(&reads(1, vec![for_]), Rule::V04, "local `b` read before").span, Some(at()));
    let assign = st(at(), StmtKind::Assign(Place::Local(LocalId(0)), one()));
    assert_eq!(rejected(&reads(0, vec![assign]), Rule::V04, "local `a` written before").span, Some(at()));
    // Seen: past a block expression, a condition of an if in its arms and
    // past it, a second `let`, the variable of a `for` in its body.
    let mut m = reads(0, vec![expr(inline(vec![let_a()], unit()))]);
    let cond = inline(vec![let_a()], yes());
    let arm = || block(vec![], Expr::new(Types::U32, sp(), ExprKind::Local(LocalId(0))));
    let if_ = ExprKind::IfExpr { cond: Box::new(cond), then: arm(), else_: arm() };
    let ab = m.fns[0].locals.clone();
    m.fns.push(f("h", vec![], Types::U32, ab.clone(), vec![expr(Expr::new(Types::U32, sp(), if_))], read(0)));
    let read_b = block(vec![expr(read(1))], unit());
    let for_ = st(sp(), StmtKind::for_excluded(LocalId(1), one(), one(), read_b));
    m.fns.push(f("k", vec![], Types::U32, ab, vec![let_a(), let_a(), for_], read(0)));
    m.fill_all_facts();
    verify(&m).expect("seen");
}

fn read(l: u32) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Local(LocalId(l)))
}

fn let_b() -> Stmt {
    st(sp(), StmtKind::Let(LocalId(1), one()))
}

/// V-23: a panic shows no value, or the two of a failed `assert`, each one
/// evaluated again with no effect (S-1261): one value, two of a `panic`, a
/// call with an `inout` argument and a block are rejected at the panic.
#[test]
fn a_panic_shows_none_or_the_two_repeatable_values_of_an_assert() {
    use PanicOrigin::{Assert, Panic};
    let unit = || lit(Types::UNIT, Lit::Unit);
    // `g` of `let a = 1`, then the panic of `shown`; `h(inout x: U32)`.
    let of = |origin, shown| {
        let panic = Expr::new(Types::UNIT, at(), ExprKind::Panic { msg: MsgId(0), origin, shown });
        let mut m = reads(0, vec![st(sp(), StmtKind::Let(LocalId(0), one())), st(sp(), StmtKind::Expr(panic))]);
        let x = Param { local: LocalId(0), mode: Mode::Inout, ty: Types::U32 };
        m.fns.push(f("h", vec![x], Types::UNIT, vec![Local::value("x", Types::U32)], vec![], unit()));
        m.fill_all_facts();
        m
    };
    for (origin, shown) in [(Assert, vec![]), (Panic, vec![]), (Assert, vec![read(0), one()])] {
        verify(&of(origin, shown.clone())).unwrap_or_else(|e| panic!("{origin:?} {shown:?}: {e}"));
    }
    let err = rejected(&of(Assert, vec![read(0)]), Rule::V23, "a panic of `assert` that shows 1 values");
    assert_eq!(err.span, Some(at()));
    rejected(&of(Panic, vec![read(0), one()]), Rule::V23, "a panic of `panic` that shows 2 values");
    let call = ExprKind::Call { callee: Callee::Fn(FnId(1)), args: vec![Arg { mode: Mode::Inout, expr: read(0) }] };
    let bumped = inline(vec![st(sp(), StmtKind::Expr(Expr::new(Types::UNIT, sp(), call)))], read(0));
    let not_again = "a value shown that may not be evaluated again";
    rejected(&of(Assert, vec![read(0), bumped]), Rule::V23, not_again);
    rejected(&of(Assert, vec![inline(vec![], read(0)), one()]), Rule::V23, not_again);
}

/// V-05: neither an assignment nor an `inout` argument writes a place of a
/// parameter taken by borrow; one taken by `inout` or by move is written.
#[test]
fn a_borrowed_parameter_is_not_written() {
    let arr = |m: &mut Module| m.tys.intern(TyKind::Array(Types::U32, 2));
    let g = |m: &mut Module, mode, ty, stmts| {
        let x = Param { local: LocalId(0), mode, ty };
        let unit = lit(Types::UNIT, Lit::Unit);
        m.fns.push(f("g", vec![x], Types::UNIT, vec![Local::value("x", ty)], stmts, unit));
    };
    let mut m = base();
    g(&mut m, Mode::Borrow, Types::U32, vec![st(at(), StmtKind::Assign(Place::Local(LocalId(0)), one()))]);
    assert_eq!(rejected(&m, Rule::V05, "write to the borrowed parameter `x`").span, Some(at()));
    let mut m = base();
    let t = arr(&mut m);
    let elem = Place::Index(Box::new(Place::Local(LocalId(0))), Box::new(one()), sp(), Bounds::Checked);
    g(&mut m, Mode::Borrow, t, vec![st(at(), StmtKind::Assign(elem, one()))]);
    assert_eq!(rejected(&m, Rule::V05, "write to the borrowed parameter `x`").span, Some(at()));
    // `callee(inout y: U32)` given `x`, or `x[0]` of an array.
    let callee = |m: &mut Module| {
        let y = Param { local: LocalId(0), mode: Mode::Inout, ty: Types::U32 };
        let unit = lit(Types::UNIT, Lit::Unit);
        m.fns.push(f("callee", vec![y], Types::UNIT, vec![Local::value("y", Types::U32)], vec![], unit));
    };
    let pass = |x: Expr| {
        let call = ExprKind::Call { callee: Callee::Fn(FnId(0)), args: vec![Arg { mode: Mode::Inout, expr: x }] };
        vec![st(sp(), StmtKind::Expr(Expr::new(Types::UNIT, at(), call)))]
    };
    let mut m = base();
    callee(&mut m);
    g(&mut m, Mode::Borrow, Types::U32, pass(read(0)));
    assert_eq!(rejected(&m, Rule::V05, "write to the borrowed parameter `x`").span, Some(at()));
    let mut m = base();
    callee(&mut m);
    let t = arr(&mut m);
    let base_x = Box::new(Expr::new(t, sp(), ExprKind::Local(LocalId(0))));
    let index = ExprKind::Index { base: base_x, index: Box::new(one()), bounds: Bounds::Checked };
    g(&mut m, Mode::Borrow, t, pass(Expr::new(Types::U32, sp(), index)));
    rejected(&m, Rule::V05, "write to the borrowed parameter `x`");
    // Written: a parameter by `inout`, one by move.
    for mode in [Mode::Inout, Mode::Move] {
        let mut m = base();
        callee(&mut m);
        let mut stmts = pass(read(0));
        stmts.push(st(sp(), StmtKind::Assign(Place::Local(LocalId(0)), one())));
        g(&mut m, mode, Types::U32, stmts);
        m.fill_all_facts();
        verify(&m).expect("written");
    }
}

/// V-12: Core borrows a Copy aggregate of no view taken by `move` (`Module::passes`, R-664): an
/// argument so and a parameter so are rejected; borrowed, they pass.
#[test]
fn a_copy_aggregate_is_not_taken_by_move() {
    let unit = || lit(Types::UNIT, Lit::Unit);
    let with = |caller: Option<Mode>, callee: Mode| {
        let mut m = base();
        let s = m.tys.intern(TyKind::Struct(TypeId(0)));
        if let Some(mode) = caller {
            let value = Expr::new(s, sp(), ExprKind::Struct { ty: TypeId(0), fields: vec![(0, one())] });
            let call = ExprKind::Call { callee: Callee::Fn(FnId(1)), args: vec![Arg { mode, expr: value }] };
            let stmts = vec![st(at(), StmtKind::Expr(Expr::new(Types::UNIT, at(), call)))];
            m.fns.push(f("g", vec![], Types::UNIT, vec![], stmts, unit()));
        }
        let y = Param { local: LocalId(0), mode: callee, ty: s };
        m.fns.push(f("callee", vec![y], Types::UNIT, vec![Local::value("y", s)], vec![], unit()));
        m
    };
    assert_eq!(
        rejected(&with(Some(Mode::Move), Mode::Move), Rule::V12, "a `move` argument of a type").span,
        Some(at())
    );
    rejected(&with(None, Mode::Move), Rule::V12, "a `move` parameter of `S`, which Core borrows");
    let mut m = with(Some(Mode::Borrow), Mode::Borrow);
    m.fill_all_facts();
    verify(&m).expect("borrowed");
}

/// V-07: a `break` is in the body of a loop. The condition of a `while` is
/// outside its body (§7): there a `break` is of the loop around it, and
/// with none it is rejected.
#[test]
fn a_break_is_in_the_body_of_a_loop() {
    let unit = || lit(Types::UNIT, Lit::Unit);
    let breaks = || {
        let leave = block(vec![st(at(), StmtKind::Break(0))], unit());
        let cond = inline(vec![st(sp(), StmtKind::If(yes(), leave, block(vec![], unit())))], yes());
        st(sp(), StmtKind::While(cond, block(vec![], unit())))
    };
    let mut m = base();
    m.fns.push(f("g", vec![], Types::UNIT, vec![], vec![breaks()], unit()));
    assert_eq!(rejected(&m, Rule::V07, "break / continue outside a loop").span, Some(at()));
    let mut m = base();
    let outer = st(sp(), StmtKind::While(yes(), block(vec![breaks()], unit())));
    m.fns.push(f("g", vec![], Types::UNIT, vec![], vec![outer], unit()));
    m.fill_all_facts();
    verify(&m).expect("of the loop around");
}

/// The loop is left: a `break` after a `while` is outside a loop.
#[test]
fn a_break_after_a_loop_is_outside_it() {
    let unit = || lit(Types::UNIT, Lit::Unit);
    let mut m = base();
    let looped = st(sp(), StmtKind::While(yes(), block(vec![], unit())));
    m.fns.push(f("g", vec![], Types::UNIT, vec![], vec![looped, st(at(), StmtKind::Break(0))], unit()));
    assert_eq!(rejected(&m, Rule::V07, "break / continue outside a loop").span, Some(at()));
}

/// V-07: a `break 1` or a `continue 1` is in the bodies of two loops; a
/// condition is out of the body of its loop (§7), so one there counts the
/// loops around.
#[test]
fn a_jump_past_a_body_is_in_two() {
    let unit = || lit(Types::UNIT, Lit::Unit);
    let looped = |body: Vec<Stmt>| st(sp(), StmtKind::While(yes(), block(body, unit())));
    let in_cond = |jump: StmtKind| {
        let leave = block(vec![st(at(), jump)], unit());
        let cond = inline(vec![st(sp(), StmtKind::If(yes(), leave, block(vec![], unit())))], yes());
        st(sp(), StmtKind::While(cond, block(vec![], unit())))
    };
    let run = |stmts: Vec<Stmt>| {
        let mut m = base();
        m.fns.push(f("g", vec![], Types::UNIT, vec![], stmts, unit()));
        m.fill_all_facts();
        m
    };
    for jump in [StmtKind::Break(1), StmtKind::Continue(1)] {
        let one = || st(at(), jump.clone());
        // In the body of one loop; in a condition in the body of one loop.
        for stmts in [vec![looped(vec![one()])], vec![looped(vec![in_cond(jump.clone())])]] {
            assert_eq!(rejected(&run(stmts), Rule::V07, "break / continue outside a loop").span, Some(at()));
        }
        // In the bodies of two loops; in a condition in the bodies of two.
        verify(&run(vec![looped(vec![looped(vec![one()])])])).expect("past one body");
        verify(&run(vec![looped(vec![looped(vec![in_cond(jump.clone())])])])).expect("past one body");
    }
}

/// A local seen outside stays seen past an inner scope that `let`s it again.
#[test]
fn a_second_let_in_an_arm_does_not_end_with_the_arm() {
    let unit = || lit(Types::UNIT, Lit::Unit);
    let let_a = || st(sp(), StmtKind::Let(LocalId(0), one()));
    let arm = block(vec![let_a()], unit());
    let s = st(sp(), StmtKind::If(yes(), arm, block(vec![], unit())));
    let mut m = reads(0, vec![let_a(), s]);
    m.fill_all_facts();
    verify(&m).expect("seen past the arm");
}

/// The local of a `let` is not seen in its own value.
#[test]
fn a_let_is_not_seen_in_its_value() {
    let s = st(sp(), StmtKind::Let(LocalId(0), Expr::new(Types::U32, at(), ExprKind::Local(LocalId(0)))));
    assert_eq!(rejected(&reads(1, vec![s]), Rule::V04, "local `a` read before definition").span, Some(at()));
}

/// An `inout` argument of a field of a borrowed parameter.
#[test]
fn a_field_of_a_borrowed_parameter_is_not_written() {
    let mut m = base();
    let s = m.tys.intern(TyKind::Struct(TypeId(0)));
    let unit = || lit(Types::UNIT, Lit::Unit);
    let y = Param { local: LocalId(0), mode: Mode::Inout, ty: Types::U32 };
    m.fns.push(f("callee", vec![y], Types::UNIT, vec![Local::value("y", Types::U32)], vec![], unit()));
    let x = Param { local: LocalId(0), mode: Mode::Borrow, ty: s };
    let base_x = Box::new(Expr::new(s, sp(), ExprKind::Local(LocalId(0))));
    let field = Expr::new(Types::U32, sp(), ExprKind::Field { base: base_x, index: 0 });
    let call = ExprKind::Call { callee: Callee::Fn(FnId(0)), args: vec![Arg { mode: Mode::Inout, expr: field }] };
    let stmts = vec![st(sp(), StmtKind::Expr(Expr::new(Types::UNIT, at(), call)))];
    m.fns.push(f("g", vec![x], Types::UNIT, vec![Local::value("x", s)], stmts, unit()));
    rejected(&m, Rule::V05, "write to the borrowed parameter `x`");
}

/// The value of a block in a loop is checked: a local read there before
/// its definition (V-04).
#[test]
fn a_value_of_a_block_in_a_loop_is_checked() {
    let value = Expr::new(Types::U32, at(), ExprKind::Local(LocalId(0)));
    let s = st(sp(), StmtKind::While(yes(), block(vec![], value)));
    assert_eq!(rejected(&reads(1, vec![let_b(), s]), Rule::V04, "local `a` read before").span, Some(at()));
}

/// A type of the form `shape`, its element `F32`; `inv` gives another type,
/// which is not of it.
fn of_shape(m: &mut Module, shape: Shape, inv: bool) -> CTy {
    let f32 = Types::float(FloatKind::F32);
    if inv {
        return if shape == Shape::Bool { Types::U32 } else { Types::BOOL };
    }
    match shape {
        Shape::Int(k) => Types::int(k),
        Shape::Float(k) => Types::float(k),
        Shape::Bool => Types::BOOL,
        Shape::Unit => Types::UNIT,
        Shape::Parts(k) => m.tys.intern(TyKind::Tuple(vec![Types::BOOL, Types::int(k)].into())),
        Shape::Seq | Shape::SpanOf | Shape::SpanOfNum => m.tys.intern(TyKind::Span(f32)),
        Shape::BufOf => m.tys.intern(TyKind::Buf(f32)),
        Shape::Elem => f32,
        Shape::Any => Types::U32,
    }
}

/// How a call of a primitive is broken (V-02).
#[derive(Clone, Copy, PartialEq, Debug)]
enum Break {
    None,
    Count,
    Mode,
    Operand,
    Value,
    Near(usize, bool),
}

/// `g`, an `rt` function when `rt`, whose value is a call of `prim` at
/// `at()`, its operands the `inout` parameters of `g` of the forms of its
/// row, broken by `how`.
fn calls(prim: &Prim, how: Break, rt: bool) -> Module {
    let mut m = base();
    let sig = sig(prim);
    // The first operand the table reads the type of, broken by `Operand`.
    let read = sig.args.iter().position(|&(_, s)| s != Shape::Any);
    let (mut params, mut locals, mut args) = (Vec::new(), Vec::new(), Vec::new());
    for (i, &(mode, shape)) in sig.args.iter().enumerate() {
        let ty = match how {
            Break::Near(p, e) if p == i => near(&mut m, shape, e).expect("near"),
            _ => of_shape(&mut m, shape, how == Break::Operand && read == Some(i)),
        };
        let mode = match mode {
            _ if how != Break::Mode || i > 0 => mode,
            Mode::Inout => Mode::Borrow,
            _ => Mode::Inout,
        };
        params.push(Param { local: LocalId(i as u32), mode: Mode::Inout, ty });
        locals.push(Local::value(format!("x{i}"), ty));
        args.push(Arg { mode, expr: Expr::new(ty, sp(), ExprKind::Local(LocalId(i as u32))) });
    }
    if how == Break::Count && args.pop().is_none() {
        args.push(Arg { mode: Mode::Borrow, expr: one() });
    }
    let ret = match how {
        Break::Near(p, e) if p == sig.args.len() => near(&mut m, sig.ret, e).expect("near"),
        _ => of_shape(&mut m, sig.ret, how == Break::Value),
    };
    let value = Expr::new(ret, at(), ExprKind::Prim { prim: prim.clone(), args });
    m.fns.push(f("g", params, ret, locals, vec![], value));
    let g = m.fns.last_mut().expect("g");
    (g.sret, g.rt) = (m.tys.is_aggregate(ret), rt);
    crate::lower::result::place(&mut m);
    m
}

/// V-02: a call of each primitive of the forms of its row is of the table,
/// and one with an operand too few (or too many), an operand of another
/// mode, an operand or the value of another type is rejected at the call.
#[test]
fn the_operands_and_the_value_of_a_primitive_are_of_its_row() {
    let prims = super::prim_tests::every_prim();
    let mut broken = 0;
    for prim in &prims {
        let sig = sig(prim);
        let mut m = calls(prim, Break::None, false);
        m.fill_all_facts();
        verify(&m).unwrap_or_else(|e| panic!("{}: {e}", prim.name()));
        for (how, message) in [
            (Break::Count, "operand(s), expected"),
            (Break::Mode, "the mode of operand 0"),
            (Break::Operand, "is not of the form"),
            (Break::Value, "the value of"),
        ] {
            let none = sig.args.is_empty() && how != Break::Count;
            if none
                || (how == Break::Operand && sig.args.iter().all(|&(_, s)| s == Shape::Any))
                || (how == Break::Value && sig.ret == Shape::Any)
            {
                continue;
            }
            let err = rejected(&calls(prim, how, false), Rule::V02, message);
            assert_eq!(err.span, Some(at()), "{how:?} of {}: {err}", prim.name());
            broken += 1;
        }
    }
    assert!(prims.len() > 100 && broken > 3 * prims.len(), "{} primitives, {broken} broken", prims.len());
}

/// V-02: the element of the forms of a row is one type; `add_from` adds numbers.
#[test]
fn the_element_of_the_operands_of_a_primitive_is_one() {
    let mut m = base();
    let (f32, f64) = (Types::float(FloatKind::F32), Types::float(FloatKind::F64));
    let (a, b) = (m.tys.intern(TyKind::Span(f32)), m.tys.intern(TyKind::Span(f64)));
    let bools = m.tys.intern(TyKind::Span(Types::BOOL));
    let call = |m: &Module, prim: Prim, tys: [CTy; 2]| {
        let mut m = m.clone();
        let params = (0..2).map(|i| Param { local: LocalId(i), mode: Mode::Inout, ty: tys[i as usize] }).collect();
        let locals = tys.iter().map(|&ty| Local::value("x", ty)).collect();
        let modes = [Mode::Inout, Mode::Borrow];
        let args =
            (0..2).map(|i| Arg { mode: modes[i], expr: Expr::new(tys[i], sp(), ExprKind::Local(LocalId(i as u32))) });
        let value = Expr::new(Types::UNIT, at(), ExprKind::Prim { prim, args: args.collect() });
        m.fns.push(f("g", params, Types::UNIT, locals, vec![], value));
        m
    };
    let err =
        rejected(&call(&m, Prim::CopyFrom, [a, b]), Rule::V02, "operand 1 of `Span[F64]` is not of the form SpanOf");
    assert_eq!(err.span, Some(at()));
    rejected(&call(&m, Prim::Fill, [a, f64]), Rule::V02, "operand 1 of `F64` is not of the form Elem");
    rejected(
        &call(&m, Prim::AddFrom, [bools, bools]),
        Rule::V02,
        "operand 0 of `Span[Bool]` is not of the form SpanOfNum",
    );
    let mut ok = call(&m, Prim::Fill, [bools, Types::BOOL]);
    ok.fill_all_facts();
    verify(&ok).expect("a span of Bool filled");
    let mut ok = call(&m, Prim::AddFrom, [b, b]);
    ok.fill_all_facts();
    verify(&ok).expect("added");
}

/// V-03: a cast is a widening of §3.3, as sema judges it: not a narrowing,
/// a signed integer to an unsigned one, an `F64` to an `F32` or an integer
/// wider than the mantissa to a float.
#[test]
fn a_cast_is_a_widening() {
    let (int, float) = (Types::int, Types::float);
    let cast = |from: CTy, to: CTy| {
        let x = match from {
            t if t == float(FloatKind::F32) => lit(t, Lit::F32(1.0)),
            t if t == float(FloatKind::F64) => lit(t, Lit::F64(1.0)),
            t => lit(t, Lit::Int(1)),
        };
        with_g(base(), Expr::new(to, at(), ExprKind::Cast(Box::new(x))))
    };
    for (from, to, shown) in [
        (int(IntKind::I32), int(IntKind::I16), "`I32` as `I16`"),
        (int(IntKind::I8), int(IntKind::U16), "`I8` as `U16`"),
        (float(FloatKind::F64), float(FloatKind::F32), "`F64` as `F32`"),
        (int(IntKind::I32), float(FloatKind::F32), "`I32` as `F32`"),
        (int(IntKind::U32), int(IntKind::I32), "`U32` as `I32`"),
    ] {
        let err = rejected(&cast(from, to), Rule::V03, &format!("{shown} is no widening"));
        assert_eq!(err.span, Some(at()), "{err}");
    }
    for (from, to) in [
        (int(IntKind::U8), int(IntKind::I16)),
        (int(IntKind::I16), float(FloatKind::F32)),
        (int(IntKind::U32), float(FloatKind::F64)),
        (float(FloatKind::F32), float(FloatKind::F64)),
        (int(IntKind::I8), int(IntKind::I64)),
    ] {
        let mut m = cast(from, to);
        m.fill_all_facts();
        verify(&m).unwrap_or_else(|e| panic!("{e}"));
    }
}

/// V-06: an `rt` function calls the primitives of the `rt` declarations
/// alone (`Buf.filled` allocates; `assert_near` and the functions of
/// `std.test` are no `rt`), and the float `%`.
#[test]
fn an_rt_function_calls_rt_primitives_alone() {
    let (mut kept, mut out) = (0, 0);
    for prim in super::prim_tests::every_prim() {
        let mut m = calls(&prim, Break::None, true);
        m.fill_all_facts();
        if prim.rt() {
            verify(&m).unwrap_or_else(|e| panic!("{}: {e}", prim.name()));
            kept += 1;
        } else {
            let err = rejected(&m, Rule::V06, &format!("non-rt primitive `{}`", prim.name()));
            assert_eq!(err.span, Some(at()), "{err}");
            out += 1;
        }
    }
    assert!(!Prim::BufZeroed.rt() && !Prim::AssertNear.rt() && Prim::Math(MathFn::Fmod, FloatKind::F32).rt());
    assert!(kept > 100 && out == 7, "{kept} rt, {out} not");
}

/// A type near the form `shape`: of the same family but another kind, or of
/// the form with another element (`elem`).
fn near(m: &mut Module, shape: Shape, elem: bool) -> Option<CTy> {
    let (f32, f64) = (Types::float(FloatKind::F32), Types::float(FloatKind::F64));
    let other = |k: IntKind| Types::int(if k == IntKind::U64 { IntKind::U32 } else { IntKind::U64 });
    Some(match (shape, elem) {
        (Shape::Int(k), false) => other(k),
        (Shape::Float(k), false) => Types::float(if k == FloatKind::F64 { FloatKind::F32 } else { FloatKind::F64 }),
        (Shape::Parts(k), false) => m.tys.intern(TyKind::Tuple(vec![Types::BOOL, other(k)].into())),
        (Shape::SpanOf | Shape::SpanOfNum, false) => m.tys.intern(TyKind::Buf(f32)),
        (Shape::BufOf, false) => m.tys.intern(TyKind::Span(f32)),
        (Shape::SpanOf | Shape::SpanOfNum | Shape::Seq, true) => m.tys.intern(TyKind::Span(f64)),
        (Shape::BufOf, true) => m.tys.intern(TyKind::Buf(f64)),
        (Shape::Elem, true) => f64,
        _ => return None,
    })
}

#[test]
fn a_near_miss_of_an_operand_or_the_value_is_rejected() {
    let carries = |s: Shape| matches!(s, Shape::Seq | Shape::SpanOf | Shape::SpanOfNum | Shape::BufOf | Shape::Elem);
    let mut n = 0;
    for prim in super::prim_tests::every_prim() {
        let sig = sig(&prim);
        let shapes: Vec<Shape> = sig.args.iter().map(|&(_, s)| s).chain([sig.ret]).collect();
        let linked = shapes.iter().filter(|&&s| carries(s)).count() >= 2;
        for (pos, &shape) in shapes.iter().enumerate() {
            for elem in [false, true] {
                if (elem && !linked) || near(&mut base(), shape, elem).is_none() {
                    continue;
                }
                let err = rejected(&calls(&prim, Break::Near(pos, elem), false), Rule::V02, "");
                assert_eq!(err.span, Some(at()), "{} {pos} {elem}", prim.name());
                n += 1;
            }
        }
    }
    assert!(n > 150, "{n}");
}

// ---------------------------------------------------------------- lowering verifies its output

/// Lowering verifies the Core it makes (R-82, W8-02 U5c): what it gives back
/// passes, and a Core that breaks a rule at its end comes back as
/// `LowerFailure::Verify` with the rule, the position of the node and the
/// Core of the item, not as a module.
#[test]
fn lowering_gives_back_a_verified_core_or_the_failure() {
    let src = "const K: I32 = 3\n\npub fn f(x: I32) -> I32 {\n  x + K\n}\n";
    let mut m = crate::lower::verified(super::core(src)).expect("verified");
    let f = m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f");
    let span = f.span;
    f.body = Some(Block { stmts: Vec::new(), value: Some(Box::new(lit(Types::BOOL, Lit::Bool(true)))) });
    let Err(crate::LowerFailure::Verify { error, item_core }) = crate::lower::verified(m) else {
        panic!("a broken Core is not a verify failure")
    };
    assert_eq!((error.rule, error.span, error.fn_name.as_str()), (Rule::V01, Some(span), "t.f"), "{error}");
    assert!(item_core.starts_with("fn t.f(") && !item_core.contains("const t.K"), "{item_core}");
}

/// The flow `t.f` of a `par~` of 3 replicas from 2, of 2 from 0 inside it,
/// around a call that gives events, lowered: its `ev_0(inout s, t, i, j,
/// ev)` calls `ev_1(inout s, i, j, ev)`, both of the records of `i` (2 to 4)
/// and `j` (0 to 1) (V-37), and `tick` calls `ev_0` in the `Build`s of them.
pub(super) fn replicas() -> Module {
    crate::tests::core(
        "flow gen(x: U32 at sample) -> U32 at event { if x % 3 != 0 { Some(x) } else { None } }
flow cnt(m: U32 at event) -> U32 at sample { let n = prev~(^n) + m\n  n }
flow stamp(m: U32 at event) -> U32 at event { Some(m + sample_tick()) }
pub flow f(x: U32 at sample) -> U32 at sample {
  let r = par~ i in 2..<5 { par~ j in 0..<2 { cnt~(stamp~(gen~(x * i + j))) } }
  r[0][1] + r[1][1]
}
",
    )
}

/// The id of the function `t.<name>` of `m`.
pub(super) fn fn_id(m: &Module, name: &str) -> FnId {
    FnId(m.fns.iter().position(|f| f.name == format!("t.{name}")).expect("the function") as u32)
}

/// `m` with a call of `ev_1(inout s, i, j, 0)` of the arguments `i` and `j`
/// (given the parameters of `tick`) at the end of `tick`, verified.
fn calls_ev_1(mut m: Module, args: impl FnOnce(&[Param]) -> (Expr, Expr)) -> Result<(), VerifyError> {
    let (tick, ev_1) = (fn_id(&m, "f.__tick"), fn_id(&m, "f.__ev_1"));
    let ps = m.fns[tick.0 as usize].params.clone();
    let s = Expr::new(ps[0].ty, sp(), ExprKind::Local(ps[0].local));
    let (i, j) = args(&ps);
    let args = [(Mode::Inout, s), (Mode::Borrow, i), (Mode::Borrow, j), (Mode::Borrow, lit(Types::U32, Lit::Int(0)))];
    let args = args.into_iter().map(|(mode, expr)| Arg { mode, expr }).collect();
    let call = Expr::new(Types::UNIT, at(), ExprKind::Call { callee: Callee::Fn(ev_1), args });
    let body = m.fns[tick.0 as usize].body.as_mut().expect("a body");
    body.stmts.push(Stmt { span: at(), kind: StmtKind::Expr(call) });
    // The table of what a call writes is of the bodies before (V-29).
    m.writes = Default::default();
    verify(&m)
}

/// V-37: the lowering records the values of the parameters of the variables
/// of the `par~`s, and every argument of one is proved of its record.
#[test]
fn an_argument_of_a_parameter_of_a_record_is_proved_of_it() {
    let m = replicas();
    let (ev_0, ev_1) = (fn_id(&m, "f.__ev_0"), fn_id(&m, "f.__ev_1"));
    let local = |f: FnId, name: &str| {
        let f = &m.fns[f.0 as usize];
        f.params.iter().map(|p| p.local).find(|l| f.locals[l.0 as usize].name == name).expect("a parameter")
    };
    let given = |fn_, name, from, count| Given { fn_, param: local(fn_, name), from, count };
    let records = [given(ev_0, "i", 2, 3), given(ev_0, "j", 0, 2), given(ev_1, "i", 2, 3), given(ev_1, "j", 0, 2)];
    assert_eq!(m.flows.last().expect("f").fns.ranges, records);
    let u32_ = |n| lit(Types::U32, Lit::Int(n));
    calls_ev_1(m.clone(), |_| (u32_(4), u32_(1))).expect("in the records");
    // A literal past the last of the record, or before its first; a value not known.
    let past = [(u32_(5), u32_(1)), (u32_(4), u32_(2)), (u32_(1), u32_(0))];
    for (i, j) in past {
        let err = calls_ev_1(m.clone(), |_| (i, j)).expect_err("V-37");
        assert!(err.rule == Rule::V37 && err.span == Some(at()), "{err}");
    }
    let x = |ps: &[Param]| Expr::new(Types::U32, sp(), ExprKind::Local(ps.last().expect("x").local));
    let err = calls_ev_1(m, |ps| (x(ps), u32_(0))).expect_err("V-37");
    assert!(err.rule == Rule::V37 && err.message.contains("not proved of its record"), "{err}");
}

/// V-37: a record is of a parameter of a value of `U32` of a function of
/// a stage of an event that no host calls; of another, rejected.
#[test]
fn a_record_is_of_a_parameter_of_a_value_of_a_stage_of_an_event() {
    let m = replicas();
    let (tick, ev_0) = (fn_id(&m, "f.__tick"), fn_id(&m, "f.__ev_0"));
    let f = |id: FnId| m.fns[id.0 as usize].clone();
    let (x, s) = (f(tick).params.last().expect("x").local, f(ev_0).params[0].local);
    let local = f(ev_0).locals.iter().position(|l| l.name == "__event").expect("a local of a let");
    // Of `tick`, among the stages of the events too (an entry still).
    let cases = [
        ("of a function of no event", (tick, x), false),
        ("of a stage a host calls", (tick, x), true),
        ("of a parameter not of a value", (ev_0, s), false),
        ("of a local not a parameter", (ev_0, LocalId(local as u32)), false),
    ];
    for (name, (fn_, l), host) in cases {
        let mut m = m.clone();
        let fl = m.flows.last_mut().expect("f");
        if host {
            fl.fns.events.push((fl.fns.events[0].0, fn_));
        }
        fl.fns.ranges.push(Given { fn_, param: l, from: 0, count: 1 });
        let err = verify(&m).expect_err(name);
        assert!(err.rule == Rule::V37 && err.message.contains("a record of the values"), "{name}: {err}");
    }
}

/// `base[index]` of a value of `ty`, known in range (V-25).
fn known_at(ty: CTy, base: Expr, index: Expr) -> Expr {
    Expr::new(ty, sp(), ExprKind::Index { base: Box::new(base), index: Box::new(index), bounds: Bounds::Known })
}

/// `base[index]` of a place, known in range.
fn known_place(base: Place, index: Expr) -> Place {
    Place::Index(Box::new(base), Box::new(index), sp(), Bounds::Known)
}

fn binary(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr::new(a.ty, sp(), ExprKind::Binary { op, overflow: Overflow::Checked, lhs: Box::new(a), rhs: Box::new(b) })
}

fn int(n: i128) -> Expr {
    lit(Types::U32, Lit::Int(n))
}

fn local_at(ty: CTy, l: u32) -> Expr {
    Expr::new(ty, sp(), ExprKind::Local(LocalId(l)))
}

/// An array literal of the elements `xs`.
fn array(m: &mut Module, xs: Vec<Expr>) -> Expr {
    let ty = m.tys.intern(TyKind::Array(xs[0].ty, xs.len() as u32));
    Expr::new(ty, sp(), ExprKind::Array(xs))
}

fn ints(m: &mut Module, xs: &[i128]) -> Expr {
    array(m, xs.iter().map(|&n| int(n)).collect())
}

/// The constant `name` of `init` pushed to `m`, and a read of it.
fn konst(m: &mut Module, name: &str, init: Expr) -> Expr {
    let read = Expr::new(init.ty, sp(), ExprKind::Const(ConstId(m.consts.len() as u32)));
    m.consts.push(ConstDef::new(name.into(), init.ty, init.span, onsa_sema::DefId(0), ConstInit::Expr(init)));
    read
}

/// `m` with `pub fn f(a: U32, b: U32) -> U32` of the other locals `locals`
/// (from 2), the statements `stmts` and the value `value`, its facts filled.
fn with_f(mut m: Module, locals: Vec<Local>, stmts: Vec<Stmt>, value: Expr) -> Module {
    let params: Vec<Param> = [0, 1].map(|l| Param { local: LocalId(l), mode: Mode::Borrow, ty: Types::U32 }).into();
    let ls = [Local::value("a", Types::U32), Local::value("b", Types::U32)].into_iter().chain(locals).collect();
    m.fns.push(f("f", params, Types::U32, ls, stmts, value));
    m.fill_all_facts();
    m
}

/// V-25 of the normal form of a row of a table of constants named by a
/// read alias (W8-19 U4, `Env::define`): `let t = X2`, `alias __r = t[(b *
/// 3) % 2]`, then `Y4[__r[(a / (b | 1)) % 3]]` of `X2 = [[1, 3, 2], [0, 3,
/// 1]]`; and of `X3` of three levels, `let __t = X3[a % 2]`, `alias __r =
/// __t[b % 3]`, `Y4[__r[a % 2]]`: the alias has the facts of the table. Of
/// its root written (named by an alias written through, assigned), none.
#[test]
fn a_read_alias_of_a_row_of_a_table_has_its_facts() {
    let (a, b) = (local_at(Types::U32, 0), local_at(Types::U32, 1));
    let read = |name, ty| Local { kind: LocalKind::Alias { write: false }, ..Local::value(name, ty) };
    let x2 = |write: u8| {
        let mut m = Module::default();
        let y4 = ints(&mut m, &[5, 6, 7, 8]);
        let y4 = konst(&mut m, "Y4", y4);
        let rows = vec![ints(&mut m, &[1, 3, 2]), ints(&mut m, &[0, 3, 1])];
        let row = rows[0].ty;
        let x2 = array(&mut m, rows);
        let grid = x2.ty;
        let x2 = konst(&mut m, "X2", x2);
        let w = Local { kind: LocalKind::Alias { write: true }, ..Local::value("__w", grid) };
        let locals = vec![Local::value("t", grid), read("__r", row), w];
        let t = Place::Local(LocalId(2));
        let mut stmts = vec![st(sp(), StmtKind::Let(LocalId(2), x2))];
        match write {
            1 => stmts.push(st(sp(), StmtKind::Alias(LocalId(4), t.clone()))),
            2 => stmts.push(st(sp(), StmtKind::Assign(known_place(known_place(t.clone(), int(0)), int(0)), int(9)))),
            _ => {}
        }
        let i = binary(BinOp::Rem, binary(BinOp::Mul, b.clone(), int(3)), int(2));
        stmts.push(st(sp(), StmtKind::Alias(LocalId(3), known_place(t, i))));
        let j = binary(BinOp::Rem, binary(BinOp::Div, a.clone(), binary(BinOp::BitOr, b.clone(), int(1))), int(3));
        with_f(m, locals, stmts, known_at(Types::U32, y4, known_at(Types::U32, local_at(row, 3), j)))
    };
    verify(&x2(0)).unwrap_or_else(|e| panic!("{e}"));
    for write in [1, 2] {
        assert_eq!(verify(&x2(write)).map_err(|e| e.rule), Err(Rule::V25), "{write}");
    }
    let mut m = Module::default();
    let y4 = ints(&mut m, &[5, 6, 7, 8]);
    let y4 = konst(&mut m, "Y4", y4);
    let planes = [[[1, 0], [2, 3], [0, 0]], [[3, 1], [0, 2], [1, 1]]];
    let planes: Vec<Expr> = planes
        .iter()
        .map(|p| {
            let xs = p.iter().map(|r| ints(&mut m, r)).collect();
            array(&mut m, xs)
        })
        .collect();
    let (plane, pair) = (planes[0].ty, m.tys.intern(TyKind::Array(Types::U32, 2)));
    let x3 = array(&mut m, planes);
    let x3 = konst(&mut m, "X3", x3);
    let rem = |x: &Expr, n| binary(BinOp::Rem, x.clone(), int(n));
    let stmts = vec![
        st(sp(), StmtKind::Let(LocalId(2), known_at(plane, x3, rem(&a, 2)))),
        st(sp(), StmtKind::Alias(LocalId(3), known_place(Place::Local(LocalId(2)), rem(&b, 3)))),
    ];
    let value = known_at(Types::U32, y4, known_at(Types::U32, local_at(pair, 3), rem(&a, 2)));
    let m = with_f(m, vec![Local::value("__t", plane), read("__r", pair)], stmts, value);
    verify(&m).unwrap_or_else(|e| panic!("{e}"));
}

/// V-25 of an index of a call (`Y3[g(k, a, a)]` of `let k = 1`, of `g(x,
/// y, z)`): of a body of no statement and a literal, proved; of a body of
/// its parameter `z` (whose number is that of `k` in the caller), of a
/// statement before its literal (`if x > 1 { return 99 }`), or of an
/// operation (`z * 2`), not (W8-19 U1b/b M-1: a rule that read them in the
/// caller would prove them).
#[test]
fn an_index_of_a_call_of_a_body_not_an_atom_is_not_proved() {
    let of = |kind: u8| {
        let mut m = Module::default();
        let y3 = ints(&mut m, &[5, 6, 7]);
        let y3 = konst(&mut m, "Y3", y3);
        let (x, z) = (local_at(Types::U32, 0), local_at(Types::U32, 2));
        let (stmts, value) = match kind {
            0 => (Vec::new(), int(1)),
            1 => (Vec::new(), z),
            2 => {
                let gt = Expr::new(
                    Types::BOOL,
                    sp(),
                    ExprKind::Cmp { op: CmpOp::Gt, lhs: Box::new(x), rhs: Box::new(int(1)) },
                );
                let ret = Block { stmts: vec![st(sp(), StmtKind::Return(Some(int(99))))], value: None };
                (vec![st(sp(), StmtKind::If(gt, ret, Block::default()))], int(1))
            }
            _ => (Vec::new(), binary(BinOp::Mul, z, int(2))),
        };
        let params: Vec<Param> =
            [0, 1, 2].map(|l| Param { local: LocalId(l), mode: Mode::Borrow, ty: Types::U32 }).into();
        let locals = ["x", "y", "z"].map(|n| Local::value(n, Types::U32)).into();
        m.fns.push(f("g", params, Types::U32, locals, stmts, value));
        let args = [2, 0, 0].map(|l| Arg { mode: Mode::Borrow, expr: local_at(Types::U32, l) }).into();
        let call = Expr::new(Types::U32, sp(), ExprKind::Call { callee: Callee::Fn(FnId(0)), args });
        let k = st(sp(), StmtKind::Let(LocalId(2), int(1)));
        let read = known_at(Types::U32, y3, call);
        let m = with_f(m, vec![Local::value("k", Types::U32)], vec![k], read);
        verify(&m).map_err(|e| e.rule)
    };
    assert_eq!(of(0), Ok(()));
    for kind in 1..=3 {
        assert_eq!(of(kind), Err(Rule::V25), "{kind}");
    }
}

/// V-25 past a `for` that does not run (W8-19 U4/b M-1): of `for i in 5
/// ..< b % 3 { Y3[i]; Y3[7] }` (`Y3` of 3 elements), the body takes its
/// indexes `Known` (all is proved there), and past the loop the verifier
/// proves as before it: `Y3[a % 3]` and not `Y3[a]`.
#[test]
fn past_a_for_that_does_not_run_an_index_is_proved_as_before_it() {
    let of = |past: Option<Expr>| {
        let mut m = Module::default();
        let y3 = ints(&mut m, &[5, 6, 7]);
        let y3 = konst(&mut m, "Y3", y3);
        let (a, b, i) = (local_at(Types::U32, 0), local_at(Types::U32, 1), local_at(Types::U32, 2));
        let body = [i, int(7)].map(|x| st(sp(), StmtKind::Expr(known_at(Types::U32, y3.clone(), x)))).into();
        let hi = binary(BinOp::Rem, b, int(3));
        let body = Block { stmts: body, value: None };
        let stmts = vec![st(sp(), StmtKind::ForRange { local: LocalId(2), lo: int(5), hi, body, inclusive: false })];
        let mut value = known_at(Types::U32, y3.clone(), binary(BinOp::Rem, a, int(3)));
        if let Some(x) = past {
            value = binary(BinOp::Add, value, known_at(Types::U32, y3, x));
        }
        verify(&with_f(m, vec![Local::value("i", Types::U32)], stmts, value)).map_err(|e| e.rule)
    };
    assert_eq!(of(None), Ok(()));
    assert_eq!(of(Some(local_at(Types::U32, 0))), Err(Rule::V25));
    assert_eq!(of(Some(int(3))), Err(Rule::V25));
}

/// V-25: only the outer sample while of an event output may rely on the
/// entry check before the inner ForRange. The index alone has no proof.
#[test]
fn known_in_the_outer_while_of_an_event_output() {
    let mut m = crate::tests::core_unnormalized(
        "pub fn plain() -> U32 { 1 }
pub flow samples(p: U32 at event) -> U32 at sample { (p at (sample / 4)) at sample }
pub flow events(p: U32 at param) -> U32 at event { Some(p at (sample / 4)) }
pub flow fast(x: U32 at sample) -> U32 at event { Some(x) }
pub flow segments(p: U32 at event) -> U32 at event { Some(p at (sample / 4)) }
",
    );
    let flow = |name| &m.flows.iter().find(|fl| fl.name == name).unwrap().fns;
    let plain = fn_id(&m, "plain");
    let samples = flow("t.samples").process_body.unwrap();
    let wrapper = flow("t.events").process.unwrap();
    let events = flow("t.events").process_body.unwrap();
    let fast = flow("t.fast").process_body.unwrap();
    let read = st(at(), StmtKind::Expr(known_at(Types::U32, ints(&mut m, &[0]), int(1))));
    m.fill_all_facts();
    let body = |s| Block { stmts: vec![s], value: None };
    let cond = || lit(Types::BOOL, Lit::Bool(false));
    let looped = |s| st(sp(), StmtKind::While(cond(), body(s)));
    let check = |id: FnId, s| {
        let mut m = m.clone();
        let stmts = &mut m.fns[id.0 as usize].body.as_mut().unwrap().stmts;
        stmts.insert(0, s);
        verify(&m).map_err(|e| e.rule)
    };
    let bad = Err(Rule::V25);
    assert_eq!(check(plain, looped(read.clone())), bad, "ordinary U32 function");
    assert_eq!(check(wrapper, looped(read.clone())), bad, "entry checks only");
    assert_eq!(check(samples, looped(read.clone())), bad, "no event output");
    assert_eq!(check(fast, looped(read.clone())), bad, "no slow stage");
    let branch = st(sp(), StmtKind::If(cond(), body(read.clone()), Block::default()));
    assert_eq!(check(events, branch), bad, "if");
    let test = inline(vec![read.clone()], cond());
    assert_eq!(check(events, st(sp(), StmtKind::While(test, Block::default()))), bad, "condition");
    assert_eq!(check(events, looped(looped(read.clone()))), bad, "nested while");
    assert_eq!(check(events, looped(read)), Ok(()));
}

/// V-16 (§11.6): each mismatch of metadata and generated Core on its own.
#[test]
fn rejects_broken_flow_metadata() {
    let mut m = crate::tests::core(
        "pub flow f(x: F32 at sample, y: I32 at sample, p: F32 at param) -> F32 at sample {
  x * p + F32.from(y)
}
pub flow g(x: F32 at sample) -> F32 at sample { x }
",
    );
    crate::target::place_module(&mut m, &Default::default());
    crate::verify::target(&m).unwrap();
    let reset = fn_id(&m, "f.reset");
    let other = m.fn_(fn_id(&m, "g.reset")).params[0].ty;
    let reject = |change: &dyn Fn(&mut Module), message: &str| {
        let mut broken = m.clone();
        change(&mut broken);
        let (e, item) = crate::verify::target(&broken).expect_err(message);
        assert_eq!((e.rule, e.span), (Rule::V16, Some(m.flows[0].name_span)));
        assert!(e.message.contains(message), "{e}");
        assert!(item.contains(&e.fn_name) && e.fn_name.starts_with("t.f."), "{item}");
    };
    reject(&|m| m.flows[0].params[0].1 = Types::BOOL, "parameters");
    reject(&|m| m.flows[0].sig_inputs.swap(0, 1), "inputs");
    reject(&|m| m.fns[reset.0 as usize].params[0].ty = other, "state");
    reject(&|m| m.flows[0].outputs.clear(), "outputs");
}

#[test]
fn rejects_spurious_flow_inputs_and_parameters() {
    let mut m = crate::tests::core(
        "pub flow f(x: F32 at sample) -> F32 at sample { x }
pub flow g(p: F32 at param, c: F32 at init) -> F32 at sample { p * c }
",
    );
    crate::target::place_module(&mut m, &Default::default());
    crate::verify::target(&m).unwrap();
    let reject = |change: &dyn Fn(&mut Module)| {
        let mut broken = m.clone();
        change(&mut broken);
        let (e, _) = crate::verify::target(&broken).expect_err("invalid flow signature");
        assert_eq!(e.rule, Rule::V16);
    };
    let f = &m.flows[0].fns;
    let g = &m.flows[1].fns;
    reject(&|m| m.flows[0].params.push(("p".into(), Types::U32, None)));
    reject(&|m| m.flows[0].init.push(("c".into(), Types::U32)));
    let c = &m.flows[1].init[0];
    for fields in [vec![c.clone(), ("extra".into(), c.1)], vec![("other".into(), c.1)], vec![(c.0.clone(), Types::U32)]]
    {
        reject(&|m| {
            m.types[g.config.unwrap().0 as usize].kind = TypeDefKind::Struct { fields: fields.clone() };
            crate::target::place_module(m, &Default::default());
        });
    }
    reject(&|m| {
        m.flows[1].params.clear();
        m.types[g.params.unwrap().0 as usize].kind = TypeDefKind::Struct { fields: vec![] };
        crate::target::place_module(m, &Default::default());
    });
    for id in [f.init, f.ctl, f.process.unwrap(), f.process_inplace.unwrap(), f.render.unwrap()] {
        reject(&|m| {
            let ps = &mut m.fns[id.0 as usize].params;
            ps.push(ps[0].clone());
        });
    }
    reject(&|m| m.fns[g.ctl.0 as usize].params[1].ty = Types::U32);
    reject(&|m| m.fns[g.init.0 as usize].params[0].ty = Types::U32);
    reject(&|m| m.flows[0].fns.params_default = Some(f.init));
}

mod homes;
mod no_fill;

#[test]
fn rejects_misplaced_flow_inputs() {
    let mut m = crate::tests::core(
        "flow child(a: F32 at sample, b: F32 at sample, c: F32 at sample, d: F32 at sample,
                     x: F32 at sample, y: F32 at (sample / 4), e: F32 at event) -> F32 at sample {
             a + b + c + d + x + (y at sample) + e
         }
         pub flow top(x: F32 at sample, b: F32 at param, y: F32 at (sample / 4), e: F32 at event) -> F32 at sample {
             child~(1.0, b, 2.0, b, x, y, e)
         }",
    );
    crate::target::place_module(&mut m, &Default::default());
    crate::verify::target(&m).unwrap();
    let k = m.flows.iter().position(|p| p.name.ends_with("child.__at_ipipxxx")).unwrap();
    let reject = |change: &dyn Fn(&mut Module)| {
        let mut broken = m.clone();
        change(&mut broken);
        let (e, _) = crate::verify::target(&broken).unwrap_err();
        assert_eq!(e.rule, Rule::V16, "{e}");
    };
    for (i, j) in [(0, 2), (1, 3)] {
        reject(&|m| m.flows[k].inputs.swap(i, j));
    }
    let f = &m.flows[k].fns;
    for id in [f.tick, f.stages[0].1, f.events[0].1] {
        reject(&|m| {
            m.fns[id.0 as usize].params.pop();
        });
        reject(&|m| {
            let ps = &mut m.fns[id.0 as usize].params;
            ps.push(ps.last().unwrap().clone());
        });
    }
    reject(&|m| m.flows[k].fns.stages.clear());
    reject(&|m| {
        m.flows[k].inputs.remove(4);
    });
    reject(&|m| m.flows[k].inputs[1].0 = m.flows[k].inputs[0].0);
}
