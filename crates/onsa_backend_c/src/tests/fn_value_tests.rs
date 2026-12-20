//! The values of a `fn` type in C (W8-09 U5a): the type of each signature
//! has a name of its own and a value is called through its pointer; of a
//! `fn!` type (U5b), a pair of a function and its environment.

use onsa_core::*;
use onsa_diag::Span;

use super::emit;
use super::{e, local, sp};
use crate::EmitOptions;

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
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    }
}

fn emitted(m: &Module) -> Result<String, Vec<onsa_diag::Diagnostic>> {
    let opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    emit(m, &[m.fns.len() as u32 - 1], Default::default(), &opts).map(|u| u.source)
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
    let mut names = super::names(&m);
    let got: Vec<String> = [plain, inout, to_u32, pair, arrs[0], arrs[1]].iter().map(|t| names.name(*t)).collect();
    let want = [
        "onsa__P1_F32_F32",
        "onsa__P1_iF32_F32",
        "onsa__P1_F32_U32",
        "onsa__K1_F32_F32",
        "onsa__arr_P1_F32_F32_2",
        "onsa__arr_P1_iF32_F32_2",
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
    for want in ["typedef float (*onsa__P1_F32_F32)(float);", "onsa__P1_F32_F32 g = m__inc;", "return g(x);"] {
        assert!(c.contains(want), "{want} not in\n{c}");
    }
}

/// `m.f(x: F32) -> F32 { let k = x; let xs = [x, x]; let t = apply(<g with
/// k, xs>, x); apply(<inc as a pair>, t) }`, `g(y, k, xs)` the function of
/// the closure (`env` 2), `apply(c, x) { c.(x) }`: the pair is a function and
/// an environment, `g` takes its environment last and reads its captures
/// from it at its head (a scalar as a value, an array by its address), the
/// environment is a struct of the frame of `f` its fields are set in before
/// the pair is made, `inc` is a pair of no environment, and a call of a pair
/// calls the function of the environment when it has one.
#[test]
fn a_pair_is_a_function_and_its_environment() {
    let mut tys = Types::default();
    let f32t = Types::float(FloatKind::F32);
    let arr = tys.intern(TyKind::Array(f32t, 2));
    let fp = tys.intern(TyKind::FnPtr(sig(vec![(Mode::Borrow, f32t)], f32t)));
    let pair = tys.intern(TyKind::Closure(sig(vec![(Mode::Borrow, f32t)], f32t)));
    let body = |v: Expr| Block { stmts: Vec::new(), value: Some(Box::new(v)) };
    let inc =
        func("m.inc", vec![(Mode::Borrow, f32t)], f32t, vec![Local::value("y", f32t)], body(local(0, f32t)), sp());
    let g_params = vec![(Mode::Borrow, f32t), (Mode::Borrow, f32t), (Mode::Borrow, arr)];
    let g_locals = vec![Local::value("y", f32t), Local::value("k", f32t), Local::value("xs", arr)];
    let g = FnDef { env: 2, ..func("m.g", g_params, f32t, g_locals, body(local(0, f32t)), sp()) };
    let arg = |x: Expr| Arg { mode: Mode::Borrow, expr: x };
    let call =
        e(f32t, ExprKind::Call { callee: Callee::Value(Box::new(local(0, pair))), args: vec![arg(local(1, f32t))] });
    let apply = func(
        "m.apply",
        vec![(Mode::Borrow, pair), (Mode::Borrow, f32t)],
        f32t,
        vec![Local::value("c", pair), Local::value("x", f32t)],
        body(call),
        sp(),
    );
    let apply_to =
        |c: Expr, x: Expr| e(f32t, ExprKind::Call { callee: Callee::Fn(FnId(2)), args: vec![arg(c), arg(x)] });
    let made = e(pair, ExprKind::Closure { fn_: FnId(1), caps: vec![local(1, f32t), local(2, arr)] });
    let as_pair = e(pair, ExprKind::AsClosure(Box::new(e(fp, ExprKind::FnRef(FnId(0))))));
    let let_ = |l: u32, v: Expr| Stmt { span: sp(), kind: StmtKind::Let(LocalId(l), v) };
    let stmts = vec![
        let_(1, local(0, f32t)),
        let_(2, e(arr, ExprKind::Array(vec![local(0, f32t), local(0, f32t)]))),
        let_(3, apply_to(made, local(0, f32t))),
    ];
    let locals =
        vec![Local::value("x", f32t), Local::value("k", f32t), Local::value("xs", arr), Local::value("t", f32t)];
    let block = Block { stmts, value: Some(Box::new(apply_to(as_pair, local(3, f32t)))) };
    let f = func("m.f", vec![(Mode::Borrow, f32t)], f32t, locals, block, sp());
    let c = emitted(&module(tys, vec![inc, g, apply, f])).unwrap_or_else(|d| panic!("{d:?}"));
    in_order(
        &c,
        &[
            "typedef struct onsa__K1_F32_F32 { void (*f)(void); const void* env; } onsa__K1_F32_F32;",
            "struct onsa__env1 { float c0; const onsa__arr_f32_2* c1; };",
            "ONSA__INLINE float m__g(float y, const void* onsa__env);",
            "ONSA__INLINE float m__g(float y, const void* onsa__env) {\n  float k = ((const struct onsa__env1*)onsa__env)->c0;\n",
            "  const onsa__arr_f32_2* xs = ((const struct onsa__env1*)onsa__env)->c1;\n",
            "(c.env ? ((float (*)(float, const void*))c.f)(x, c.env) : ((float (*)(float))c.f)(x))",
            "ONSA__INLINE float m__f(float x) {\n  struct onsa__env1 onsa__env1;\n",
            "onsa__env1.c0 = k;\n  onsa__env1.c1 = &xs;\n",
            "m__apply(((onsa__K1_F32_F32){ .f = (void (*)(void))m__g, .env = &onsa__env1 }), x)",
            "m__apply(((onsa__K1_F32_F32){ .f = (void (*)(void))m__inc, .env = NULL }), t)",
        ],
    );
}

/// `m.h(x: U32) -> [U32; 2] { (<g with x>).(x) }`, `g(y, k) -> [U32; 2]` the
/// function of the closure (`env` 1), `m.f(x: U32) -> U32 { let a = h(x); x }`:
/// a pair whose result is returned through `out` is given it first, and its
/// environment last; the pair, a literal there, is read once, in a temporary.
#[test]
fn a_pair_of_a_result_through_out_takes_it_first() {
    let mut tys = Types::default();
    let u = Types::U32;
    let arr = tys.intern(TyKind::Array(u, 2));
    let pair = tys.intern(TyKind::Closure(sig(vec![(Mode::Borrow, u)], arr)));
    let body = |v: Expr| Block { stmts: Vec::new(), value: Some(Box::new(v)) };
    let made = e(arr, ExprKind::Array(vec![local(0, u), local(1, u)]));
    // Of a result through `out`, the local of it, not named by the body.
    let out = |l: u32| Some(ResultLocal { local: LocalId(l), by: ResultBy::Unnamed });
    let g_locals = vec![Local::value("y", u), Local::value("k", u), Local::value("r", arr)];
    let g = func("m.g", vec![(Mode::Borrow, u); 2], arr, g_locals, body(made), sp());
    let g = FnDef { env: 1, sret: true, ret_local: out(2), ..g };
    let closure = e(pair, ExprKind::Closure { fn_: FnId(0), caps: vec![local(0, u)] });
    let args = vec![Arg { mode: Mode::Borrow, expr: local(0, u) }];
    let call = e(arr, ExprKind::Call { callee: Callee::Value(Box::new(closure)), args });
    let h_locals = vec![Local::value("x", u), Local::value("r", arr)];
    let h = FnDef {
        sret: true,
        ret_local: out(1),
        reuse: None,
        ..func("m.h", vec![(Mode::Borrow, u)], arr, h_locals, body(call), sp())
    };
    let args = vec![Arg { mode: Mode::Borrow, expr: local(0, u) }];
    let let_a = Stmt {
        span: sp(),
        kind: StmtKind::Let(LocalId(1), e(arr, ExprKind::Call { callee: Callee::Fn(FnId(1)), args })),
    };
    let locals = vec![Local::value("x", u), Local::value("a", arr)];
    let f = func(
        "m.f",
        vec![(Mode::Borrow, u)],
        u,
        locals,
        Block { stmts: vec![let_a], value: Some(Box::new(local(0, u))) },
        sp(),
    );
    let c = emitted(&module(tys, vec![g, h, f])).unwrap_or_else(|d| panic!("{d:?}"));
    in_order(
        &c,
        &[
            "ONSA__INLINE void m__g(onsa__arr_u32_2* out, uint32_t y, const void* onsa__env);",
            "onsa__K1_U32_A2_U32 onsa__t1 = ((onsa__K1_U32_A2_U32){ .f = (void (*)(void))m__g, .env = &onsa__env1 });",
            "(onsa__t1.env ? ((void (*)(onsa__arr_u32_2*, uint32_t, const void*))onsa__t1.f)(&(*out), x, onsa__t1.env) \
             : ((void (*)(onsa__arr_u32_2*, uint32_t))onsa__t1.f)(&(*out), x));",
        ],
    );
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
    let fp = "typedef uint32_t (*onsa__P1_N3_mZpN_U32)(const m__N*);";
    in_order(&c, &["typedef struct m__N m__N;", fp, "struct m__N { onsa__P1_N3_mZpN_U32 f; };"]);
}

/// `struct m.N { f: fn([m.N; 2]) -> U32 }`: the array of the signature is
/// declared before the type of the field and defined after the struct
/// (whose elements it holds).
#[test]
fn an_array_of_a_struct_in_the_signature_of_its_field_is_defined_after_it() {
    let c = self_in_signature(|t, n| t.intern(TyKind::Array(n, 2)));
    let arr = "onsa__arr_n4_m__N_2";
    in_order(
        &c,
        &[
            &format!("typedef struct {arr} {arr};"),
            &format!("typedef uint32_t (*onsa__P1_A2_N3_mZpN_U32)(const {arr}*);"),
            "struct m__N { onsa__P1_A2_N3_mZpN_U32 f; };",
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
    for want in ["typedef void (*onsa__P2_U32_iU32_Unit)(uint32_t, uint32_t*);", "g(x, &y);"] {
        assert!(c.contains(want), "{want} not in\n{c}");
    }
}
