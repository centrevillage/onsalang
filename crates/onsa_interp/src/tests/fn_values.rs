//! W8-09 U1b-2: the function values on hand-built Core. `FnRef` is the
//! function, `Closure` the function and its captures (of a scalar its value,
//! of an aggregate borrowed in the normal form its place, as an argument),
//! `AsClosure` the function with no environment; a call of a value
//! evaluates the value, then the arguments, and calls the function once
//! (one level of depth, spec §12.5) with the captures last.

use onsa_core::verify::Form;
use onsa_core::*;

use super::{as_i128, bin, call, int, limit_message, on_stack, panic_of, recursive_fn, sp, tys, u32_, value_block};
use crate::{Interp, Value};

/// The locals of `h`: `n`, `k: U32`, `xs: [U32; 1]`, `c` of the type of a
/// closure and `p` of a pointer, both `fn(U32) -> U32`.
const N: u32 = 0;
const K: u32 = 1;
const XS: u32 = 2;
const C: u32 = 3;
const P: u32 = 4;

/// The functions of [`module`].
const F: FnId = FnId(0);
const H: FnId = FnId(2);
const HP: FnId = FnId(3);
const HA: FnId = FnId(4);

fn local(ty: CTy, l: u32) -> Expr {
    Expr::new(ty, sp(), ExprKind::Local(LocalId(l)))
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn let_(l: u32, e: Expr) -> Stmt {
    st(StmtKind::Let(LocalId(l), e))
}

/// `(callee).(n)`.
fn call_value(callee: Expr) -> Expr {
    let args = vec![Arg { mode: Mode::Borrow, expr: local(u32_(), N) }];
    Expr::new(u32_(), sp(), ExprKind::Call { callee: Callee::Value(Box::new(callee)), args })
}

fn fn_def(name: &str, params: usize, locals: Vec<Local>, env: u32, body: Block) -> FnDef {
    let ps = locals.iter().take(params).enumerate();
    FnDef {
        env,
        wrapper: false,
        name: name.into(),
        params: ps.map(|(i, l)| Param { local: LocalId(i as u32), mode: Mode::Borrow, ty: l.ty }).collect(),
        ret: u32_(),
        sret: false,
        rt: false,
        locals,
        body: Some(body),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
    }
}

/// `f(n) -> U32` makes `n` nested calls and is 0; `g(n, k, xs) -> U32 env 2
/// { f(n) + k + xs[0] }`; `h(n) { let k = 10; let xs = [5]; let c = closure
/// g [k, xs]; k = 20; xs[0] = 7; c.(n) }`; `hp(n) { let p = fn f; p.(n) }`;
/// `ha(n) { let c = as_closure(fn f); c.(n) }`, in the form `form`.
fn module(form: Form) -> Module {
    let mut m = Module { tys: tys(), form, ..Module::default() };
    let arr = m.tys.intern(TyKind::Array(u32_(), 1));
    let sig = || Box::new(FnSig { params: vec![(Mode::Borrow, u32_())], ret: u32_() });
    let (ptr, clo) = (m.tys.intern(TyKind::FnPtr(sig())), m.tys.intern(TyKind::Closure(sig())));
    let add = |a, b| bin(BinOp::Add, Overflow::Checked, a, b);
    m.fns.push(recursive_fn("f", int(IntKind::U32, 0), call(0, vec![super::n_minus_1()]), Vec::new()));
    let xs0 = |l| {
        let index = Box::new(int(IntKind::U32, 0));
        Expr::new(u32_(), sp(), ExprKind::Index { base: Box::new(local(arr, l)), index, bounds: Bounds::Checked })
    };
    let g = add(add(call(0, vec![local(u32_(), 0)]), local(u32_(), 1)), xs0(2));
    let g_locals = vec![Local::value("n", u32_()), Local::value("k", u32_()), Local::value("xs", arr)];
    m.fns.push(fn_def("g", 3, g_locals, 2, value_block(Vec::new(), g)));
    let locals = vec![
        Local::value("n", u32_()),
        Local::value("k", u32_()),
        Local::value("xs", arr),
        Local::value("c", clo),
        Local::value("p", ptr),
    ];
    let caps = vec![local(u32_(), K), local(arr, XS)];
    let xs0_place =
        Place::Index(Box::new(Place::Local(LocalId(XS))), Box::new(int(IntKind::U32, 0)), sp(), Bounds::Checked);
    let h = vec![
        let_(K, int(IntKind::U32, 10)),
        let_(XS, Expr::new(arr, sp(), ExprKind::Array(vec![int(IntKind::U32, 5)]))),
        let_(C, Expr::new(clo, sp(), ExprKind::Closure { fn_: FnId(1), caps })),
        st(StmtKind::Assign(Place::Local(LocalId(K)), int(IntKind::U32, 20))),
        st(StmtKind::Assign(xs0_place, int(IntKind::U32, 7))),
    ];
    m.fns.push(fn_def("h", 1, locals.clone(), 0, value_block(h, call_value(local(clo, C)))));
    let hp = vec![let_(P, Expr::new(ptr, sp(), ExprKind::FnRef(F)))];
    m.fns.push(fn_def("hp", 1, locals.clone(), 0, value_block(hp, call_value(local(ptr, P)))));
    let as_closure = ExprKind::AsClosure(Box::new(Expr::new(ptr, sp(), ExprKind::FnRef(F))));
    let ha = vec![let_(C, Expr::new(clo, sp(), as_closure))];
    m.fns.push(fn_def("ha", 1, locals, 0, value_block(ha, call_value(local(clo, C)))));
    m
}

/// A scalar captured is its value when the closure is made; an aggregate,
/// borrowed, its place in the normal form, read when the closure is called,
/// a copy as an argument is in a Core not normalized.
#[test]
fn a_closure_holds_a_scalar_captured_by_value_and_an_array_by_its_place() {
    on_stack(|| {
        let normal = module(Form::Normal);
        assert_eq!(Interp::new(&normal).call(H, vec![Value::U32(0)]).map(as_i128), Ok(17));
        let lowered = module(Form::Lowered);
        assert_eq!(Interp::new(&lowered).call(H, vec![Value::U32(0)]).map(as_i128), Ok(15));
    })
}

/// A call of a value of a pointer, of a closure and of a pointer as a
/// closure is one call deep (spec §12.5, S-229): `f(n)` makes `n` calls
/// past it, `g` one more before `f`.
#[test]
fn a_call_of_a_value_is_one_call_deep() {
    on_stack(|| {
        let m = module(Form::Normal);
        let interp = Interp::new(&m);
        let limit = crate::MAX_CALL_DEPTH;
        for (entry, deepest, value) in [(HP, limit - 1, 0), (HA, limit - 1, 0), (H, limit - 2, 17)] {
            assert_eq!(interp.call(entry, vec![Value::U32(deepest)]).map(as_i128), Ok(value), "{entry:?}");
            let e = panic_of(interp.call(entry, vec![Value::U32(deepest + 1)]).unwrap_err());
            assert_eq!(e.message, limit_message(), "{entry:?}");
        }
    })
}
