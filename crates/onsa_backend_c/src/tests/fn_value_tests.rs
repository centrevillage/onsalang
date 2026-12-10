//! The values of a `fn` type in C (W8-09 U5a): the type of each signature
//! has a name of its own, a value is called through its pointer, and a
//! `fn!` value, which this unit does not lower, stops where the code has it.

use onsa_core::*;
use onsa_diag::{Code, FileId, Span};

use super::{e, local, sp};
use crate::names::TypeNames;
use crate::{EmitOptions, emit};

fn module(tys: Types, fns: Vec<FnDef>) -> Module {
    Module { tys, fns, form: verify::Form::Normal, ..Module::default() }
}

/// `name(params) -> ret { body }`, its locals the parameters first.
fn func(name: &str, params: Vec<(Mode, CTy)>, ret: CTy, locals: Vec<Local>, body: Block, span: Span) -> FnDef {
    FnDef {
        env: 0,
        wrapper: false,
        name: name.into(),
        params: params
            .iter()
            .enumerate()
            .map(|(i, &(mode, ty))| Param { local: LocalId(i as u32), mode, ty })
            .collect(),
        ret,
        sret: false,
        rt: true,
        locals,
        body: Some(body),
        span,
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
    }
}

fn emitted(m: &Module) -> Result<String, Vec<onsa_diag::Diagnostic>> {
    let opts = EmitOptions { prefix: Some("t_".into()), export_fns: vec!["m.f".into()], ..Default::default() };
    emit(m, &opts).map(|u| u.source)
}

fn sig(params: Vec<(Mode, CTy)>, ret: CTy) -> Box<FnSig> {
    Box::new(FnSig { params, ret })
}

/// Signatures that differ in a mode, a parameter or the result have types
/// of two names, and so do the arrays of them (the code of Core, W8-11).
#[test]
fn the_types_of_two_signatures_have_two_names() {
    let mut tys = Types::default();
    let f32t = Types::float(FloatKind::F32);
    let plain = tys.intern(TyKind::FnPtr(sig(vec![(Mode::Borrow, f32t)], f32t)));
    let inout = tys.intern(TyKind::FnPtr(sig(vec![(Mode::Inout, f32t)], f32t)));
    let to_u32 = tys.intern(TyKind::FnPtr(sig(vec![(Mode::Borrow, f32t)], Types::U32)));
    let pair = tys.intern(TyKind::Closure(sig(vec![(Mode::Borrow, f32t)], f32t)));
    let arrs = [plain, inout].map(|t| tys.intern(TyKind::Array(t, 2)));
    let m = module(tys, Vec::new());
    let mut names = TypeNames::new(&m);
    let got: Vec<String> = [plain, inout, to_u32, pair, arrs[0], arrs[1]].iter().map(|t| names.name(*t)).collect();
    let want = [
        "onsa_P1_F32_F32",
        "onsa_P1_iF32_F32",
        "onsa_P1_F32_U32",
        "onsa_K1_F32_F32",
        "onsa_arr_P1_F32_F32_2",
        "onsa_arr_P1_iF32_F32_2",
    ];
    assert_eq!(got, want);
}

/// `let g = inc; g.(x)`: the type is a C pointer to a function of the
/// parameters `inc` has, `g` holds the address and is called.
#[test]
fn a_value_is_called_through_its_pointer() {
    let mut tys = Types::default();
    let f32t = Types::float(FloatKind::F32);
    let fp = tys.intern(TyKind::FnPtr(sig(vec![(Mode::Borrow, f32t)], f32t)));
    let body = |v: Expr| Block { stmts: Vec::new(), value: Some(Box::new(v)) };
    let inc =
        func("m.inc", vec![(Mode::Borrow, f32t)], f32t, vec![Local::value("y", f32t)], body(local(0, f32t)), sp());
    let call = e(
        f32t,
        ExprKind::Call {
            callee: Callee::Value(Box::new(local(1, fp))),
            args: vec![Arg { mode: Mode::Borrow, expr: local(0, f32t) }],
        },
    );
    let let_g = Stmt { span: sp(), kind: StmtKind::Let(LocalId(1), e(fp, ExprKind::FnRef(FnId(0)))) };
    let locals = vec![Local::value("x", f32t), Local::value("g", fp)];
    let f = func(
        "m.f",
        vec![(Mode::Borrow, f32t)],
        f32t,
        locals,
        Block { stmts: vec![let_g], value: Some(Box::new(call)) },
        sp(),
    );
    let c = emitted(&module(tys, vec![inc, f])).unwrap_or_else(|d| panic!("{d:?}"));
    for want in ["typedef float (*onsa_P1_F32_F32)(float);", "onsa_P1_F32_F32 g = m__inc;", "return g(x);"] {
        assert!(c.contains(want), "{want} not in\n{c}");
    }
}

fn at(lo: u32) -> Span {
    Span::new(FileId(0), lo, lo + 3)
}

/// The E0200 of a `fn!` value (U5b) is where the code has it: a parameter
/// of it at its function, a function that names a type with a part of it
/// at that function, a pair made at the expression; the type itself
/// reports none (no report at the start of the file).
#[test]
fn a_closure_stops_where_the_code_has_it() {
    let mut tys = Types::default();
    let f32t = Types::float(FloatKind::F32);
    let fp = tys.intern(TyKind::FnPtr(sig(vec![(Mode::Borrow, f32t)], f32t)));
    let pair = tys.intern(TyKind::Closure(sig(vec![(Mode::Borrow, f32t)], f32t)));
    let body = |v: Expr| Block { stmts: Vec::new(), value: Some(Box::new(v)) };
    // `m.k(c: fn!(F32) -> F32, x: F32) -> F32 { x }`, reached as a value:
    // `m.f(x: F32) -> F32 { let g = k; x }`.
    let takes = tys.intern(TyKind::FnPtr(sig(vec![(Mode::Borrow, pair), (Mode::Borrow, f32t)], f32t)));
    let locals = vec![Local::value("c", pair), Local::value("x", f32t)];
    let k = func("m.k", vec![(Mode::Borrow, pair), (Mode::Borrow, f32t)], f32t, locals, body(local(1, f32t)), at(10));
    let let_g = Stmt { span: sp(), kind: StmtKind::Let(LocalId(1), e(takes, ExprKind::FnRef(FnId(0)))) };
    let locals = vec![Local::value("x", f32t), Local::value("g", takes)];
    let block = Block { stmts: vec![let_g], value: Some(Box::new(local(0, f32t))) };
    let f = func("m.f", vec![(Mode::Borrow, f32t)], f32t, locals, block, at(30));
    let d = emitted(&module(tys.clone(), vec![k, f])).expect_err("a parameter of a fn! type");
    let got: Vec<(Code, Span)> = d.iter().map(|d| (d.code, d.span)).collect();
    assert_eq!(got, [(Code::E0200, at(10)), (Code::E0200, at(30))]);
    // `m.f(x: F32) -> F32 { let c = <inc as a pair>; x }`.
    let inc =
        func("m.inc", vec![(Mode::Borrow, f32t)], f32t, vec![Local::value("y", f32t)], body(local(0, f32t)), sp());
    let made = Expr::new(pair, at(20), ExprKind::AsClosure(Box::new(e(fp, ExprKind::FnRef(FnId(0))))));
    let let_c = Stmt { span: sp(), kind: StmtKind::Let(LocalId(1), made) };
    let locals = vec![Local::value("x", f32t), Local::value("c", pair)];
    let f = func(
        "m.f",
        vec![(Mode::Borrow, f32t)],
        f32t,
        locals,
        Block { stmts: vec![let_c], value: Some(Box::new(local(0, f32t))) },
        at(10),
    );
    let d = emitted(&module(tys, vec![inc, f])).expect_err("a pair made");
    let got: Vec<(Code, Span)> = d.iter().map(|d| (d.code, d.span)).collect();
    assert_eq!(got, [(Code::E0200, at(20))]);
}

/// The C of `struct m.N { f: fn(P) -> U32 }` with a function `m.g(p: P)`
/// as its value, `P` the type `param` makes of `m.N`.
fn self_in_signature(param: impl Fn(&mut Types, CTy) -> CTy) -> String {
    let mut tys = Types::default();
    let n = tys.intern(TyKind::Struct(TypeId(0)));
    let p = param(&mut tys, n);
    let fp = tys.intern(TyKind::FnPtr(sig(vec![(Mode::Borrow, p)], Types::U32)));
    let types = vec![TypeDef { name: "m.N".into(), kind: TypeDefKind::Struct { fields: vec![("f".into(), fp)] } }];
    let u32_ = |v| e(Types::U32, ExprKind::Lit(Lit::Int(v)));
    let body = |v: Expr| Block { stmts: Vec::new(), value: Some(Box::new(v)) };
    // `m.g(p: P) -> U32 { 0 }`, `m.f(x: U32) -> U32 { let s = m.N { f: g }; x }`.
    let g = func("m.g", vec![(Mode::Borrow, p)], Types::U32, vec![Local::value("p", p)], body(u32_(0)), sp());
    let made = e(n, ExprKind::Struct { ty: TypeId(0), fields: vec![(0, e(fp, ExprKind::FnRef(FnId(0))))] });
    let let_s = Stmt { span: sp(), kind: StmtKind::Let(LocalId(1), made) };
    let locals = vec![Local::value("x", Types::U32), Local::value("s", n)];
    let block = Block { stmts: vec![let_s], value: Some(Box::new(local(0, Types::U32))) };
    let f = func("m.f", vec![(Mode::Borrow, Types::U32)], Types::U32, locals, block, sp());
    emitted(&Module { types, ..module(tys, vec![g, f]) }).unwrap_or_else(|d| panic!("{d:?}"))
}

/// Whether the texts `parts` are in `c` in their order.
fn in_order(c: &str, parts: &[&str]) {
    let at: Vec<usize> = parts.iter().map(|s| c.find(s).unwrap_or_else(|| panic!("{s} not in\n{c}"))).collect();
    assert!(at.windows(2).all(|w| w[0] < w[1]), "not in the order {parts:?}:\n{c}");
}

/// `struct m.N { f: fn(m.N) -> U32 }`: the type of the field names the
/// struct before its definition, so the struct is declared first.
#[test]
fn a_struct_with_a_field_of_a_function_of_itself_is_declared_first() {
    let c = self_in_signature(|_, n| n);
    let fp = "typedef uint32_t (*onsa_P1_N3_m__N_U32)(const m__N*);";
    in_order(&c, &["typedef struct m__N m__N;", fp, "struct m__N { onsa_P1_N3_m__N_U32 f; };"]);
}

/// `struct m.N { f: fn([m.N; 2]) -> U32 }`: the array of the signature is
/// declared before the type of the field and defined after the struct
/// (whose elements it holds).
#[test]
fn an_array_of_a_struct_in_the_signature_of_its_field_is_defined_after_it() {
    let c = self_in_signature(|t, n| t.intern(TyKind::Array(n, 2)));
    let arr = "onsa_arr_m__N_2";
    in_order(
        &c,
        &[
            &format!("typedef struct {arr} {arr};"),
            &format!("typedef uint32_t (*onsa_P1_A2_N3_m__N_U32)(const {arr}*);"),
            "struct m__N { onsa_P1_A2_N3_m__N_U32 f; };",
            &format!("typedef struct {arr} {{ m__N a[2]; }} {arr};"),
        ],
    );
}

/// `let g = add; g.(x, inout y)`: each argument as the parameter of its
/// place in the signature takes it, a value and an address.
#[test]
fn the_arguments_of_a_value_follow_its_modes() {
    let mut tys = Types::default();
    let u = Types::U32;
    let fp = tys.intern(TyKind::FnPtr(sig(vec![(Mode::Borrow, u), (Mode::Inout, u)], Types::UNIT)));
    let unit = |v: Option<Expr>| Block { stmts: Vec::new(), value: v.map(Box::new) };
    let add_locals = vec![Local::value("n", u), Local::value("acc", u)];
    let add = func("m.add", vec![(Mode::Borrow, u), (Mode::Inout, u)], Types::UNIT, add_locals, unit(None), sp());
    let call = e(
        Types::UNIT,
        ExprKind::Call {
            callee: Callee::Value(Box::new(local(1, fp))),
            args: vec![Arg { mode: Mode::Borrow, expr: local(0, u) }, Arg { mode: Mode::Inout, expr: local(2, u) }],
        },
    );
    let stmts = vec![
        Stmt { span: sp(), kind: StmtKind::Let(LocalId(1), e(fp, ExprKind::FnRef(FnId(0)))) },
        Stmt { span: sp(), kind: StmtKind::Let(LocalId(2), local(0, u)) },
        Stmt { span: sp(), kind: StmtKind::Expr(call) },
    ];
    let locals = vec![Local::value("x", u), Local::value("g", fp), Local::value("y", u)];
    let f = func("m.f", vec![(Mode::Borrow, u)], u, locals, Block { stmts, value: Some(Box::new(local(2, u))) }, sp());
    let c = emitted(&module(tys, vec![add, f])).unwrap_or_else(|d| panic!("{d:?}"));
    for want in ["typedef void (*onsa_P2_U32_iU32_Unit)(uint32_t, uint32_t*);", "g(x, &y);"] {
        assert!(c.contains(want), "{want} not in\n{c}");
    }
}
