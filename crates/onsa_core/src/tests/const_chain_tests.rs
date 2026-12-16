//! A chain on a `const` (W8-04 U9, R-530): a view reads it where it is
//! (`call::view_of`, V-01), and the lowering names it only when an index of
//! it may panic (`effects::unnamed`): no copy of a constant at a view, a
//! planar argument, a `for`, a `match` or a pattern of a `let`. The Core of
//! the lowering, normalized and verified (`tests::core`).

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::{Rule, verify};

const SRC: &str = "const BIG: [F32; 8] = [0.5; 8]\nconst BIG2: [[F32; 8]; 2] = [[0.25; 8]; 2]\n\
const PAIR: ([F32; 4], U32) = ([1.0, 2.0, 3.0, 4.0], 7)\n\
const TT: [(U32, U32); 4] = [(1, 2), (3, 4), (5, 6), (7, 8)]\nconst OPT: Option[U32] = Some(9)\nconst K: U32 = 1\n\
fn take(s: Span[F32]) -> F32 {\n  s[3]\n}\n\
fn two(xs: [Span[F32]; 2]) -> F32 {\n  xs[0][1] + xs[1][2]\n}\n\
pub fn whole() -> F32 {\n  take(BIG)\n}\n\
pub fn planar() -> F32 {\n  two(BIG2)\n}\n\
pub fn each() -> F32 {\n  var s = 0.0\n  for x in BIG {\n    s = s + x\n  }\n  s\n}\n\
pub fn pick(i: U32) -> F32 {\n  take(BIG2[i])\n}\n\
pub fn field() -> F32 {\n  take(PAIR.0)\n}\n\
pub fn opt() -> U32 {\n  match OPT {\n    Some(x) => x,\n    None => 0,\n  }\n}\n\
pub fn pair() -> U32 {\n  let (a, n) = PAIR\n  if a[1] > 1.0 { n } else { 0 }\n}\n\
pub fn inside() -> U32 {\n  var r: U32 = 0\n  match TT[3] {\n    _ => {\n      r = 1\n    },\n  }\n  r\n}\n\
pub fn past() -> U32 {\n  var r: U32 = 0\n  match TT[4] {\n    _ => {\n      r = 1\n    },\n  }\n  r\n}\n\
pub fn named(i: U32) -> F32 {\n  var s = 0.0\n  for x in BIG2[K] {\n    s = s + x\n  }\n  for x in BIG2[i] {\n    s = s + x\n  }\n  s\n}\n";

/// The Core of the function `t.<name>` of [`SRC`].
fn item(name: &str) -> String {
    thread_local!(static M: Module = crate::tests::core(SRC));
    M.with(|m| crate::dump::dump_item(m, &format!("t.{name}")))
}

/// A view of a whole constant, of an element at a literal or a variable
/// index, of a field, and the channels of a planar argument read the
/// constant: no `__arr` nor `__planar` (R-530).
#[test]
fn a_view_reads_a_constant_where_it_is() {
    let d = item("whole");
    assert!(d.contains("t.take(span(const t.BIG))") && !d.contains("__arr"), "{d}");
    let d = item("planar");
    let want = "[span(const t.BIG2[known 0:U32]), span(const t.BIG2[known 1:U32])]";
    assert!(d.contains(want) && !d.contains("__planar"), "{d}");
    let d = item("pick");
    assert!(d.contains("= span(const t.BIG2[i])") && !d.contains("__arr"), "{d}");
    let d = item("field");
    assert!(d.contains("t.take(span(const t.PAIR.0))") && !d.contains("__arr"), "{d}");
}

/// A `for`, a `match` and a pattern of a `let` of a chain whose indices are
/// literals or named constants in range read the constant: no `__seq`,
/// `__match` nor `__tuple`.
#[test]
fn a_chain_that_panics_nowhere_is_not_named() {
    let d = item("each");
    assert!(d.contains("= const t.BIG[known __i]") && !d.contains("__seq"), "{d}");
    let d = item("opt");
    assert!(d.contains("switch const t.OPT {") && !d.contains("__match"), "{d}");
    let d = item("pair");
    assert!(d.contains("let a: [F32; 4] = const t.PAIR.0") && !d.contains("__tuple"), "{d}");
    let d = item("inside");
    assert!(!d.contains("__match"), "{d}");
    let d = item("named");
    assert!(d.contains("= const t.BIG2[known const t.K][known __i") && d.matches("let __seq").count() == 1, "{d}");
}

/// A chain whose index may be out of range is named where it is evaluated,
/// so that its check stays there (§3.5): a literal at the length, a variable.
#[test]
fn a_chain_that_may_panic_is_named() {
    let d = item("past");
    assert!(d.contains("let __match: (U32, U32) = const t.TT[4:U32]"), "{d}");
    let d = item("named");
    assert!(d.contains(": [F32; 8] = const t.BIG2[i]") && d.matches("let __seq").count() == 1, "{d}");
}

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

/// A module of the constant `K: [U32; 2]`, of `callee(s: Span[U32])`
/// whose parameter has the mode `mode`, of `g` calling it with `arg`, and
/// of `mk() -> [U32; 2]`.
fn calls(mode: Mode, arg: impl Fn(&mut Module) -> Expr) -> Module {
    let mut m = Module::default();
    let arr = m.tys.intern(TyKind::Array(Types::U32, 2));
    let view = m.tys.intern(TyKind::Span(Types::U32));
    let one = || Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(1)));
    m.consts.push(ConstDef::new(
        "K".into(),
        arr,
        sp(),
        onsa_sema::DefId(0),
        ConstInit::Expr(Expr::new(arr, sp(), ExprKind::Array(vec![one(), one()]))),
    ));
    let s = Param { local: LocalId(0), mode, ty: view };
    let unit = || Expr::new(Types::UNIT, sp(), ExprKind::Lit(Lit::Unit));
    let callee_body = Some(Block { stmts: vec![], value: Some(Box::new(unit())) });
    let expr = arg(&mut m);
    let call =
        Expr::new(Types::UNIT, sp(), ExprKind::Call { callee: Callee::Fn(FnId(0)), args: vec![Arg { mode, expr }] });
    let g_body = Some(Block { stmts: vec![], value: Some(Box::new(call)) });
    let mk_body = Some(Block { stmts: vec![], value: Some(Box::new(m.consts[0].init_expr().unwrap().clone())) });
    for (name, params, locals, body, ret) in [
        ("callee", vec![s], vec![Local::value("s", view)], callee_body, Types::UNIT),
        ("g", vec![], vec![], g_body, Types::UNIT),
        ("mk", vec![], vec![], mk_body, arr),
    ] {
        let (span, sret, rt, fp_relaxed, test, decl, hoisted) =
            (sp(), ret == arr, false, false, None, None, Vec::new());
        m.fns.push(FnDef {
            env: 0,
            wrapper: false,
            name: name.into(),
            params,
            ret,
            sret,
            rt,
            locals,
            body,
            span,
            fp_relaxed,
            test,
            decl,
            hoisted,
            ret_local: None,
        });
    }
    crate::lower::result::place(&mut m);
    m.fill_all_facts();
    m
}

/// `span` of `x`, of the type `Span[U32]`.
fn span_of(m: &mut Module, x: Expr) -> Expr {
    let view = m.tys.intern(TyKind::Span(Types::U32));
    Expr::new(view, sp(), ExprKind::SpanOf(Box::new(x)))
}

/// The constant `K`.
fn k(m: &mut Module) -> Expr {
    let arr = m.tys.intern(TyKind::Array(Types::U32, 2));
    Expr::new(arr, sp(), ExprKind::Const(ConstId(0)))
}

/// V-01: the base of a `SpanOf` is a place or a chain on a constant; an
/// array literal or a call is rejected. V-05: a view of a constant is no
/// place an `inout` argument writes.
#[test]
fn a_view_is_of_a_place_or_of_a_chain_on_a_constant() {
    let m = calls(Mode::Borrow, |m| {
        let x = k(m);
        span_of(m, x)
    });
    assert_eq!(verify(&m), Ok(()));
    let literal = calls(Mode::Borrow, |m| {
        let one = Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(1)));
        let arr = m.tys.intern(TyKind::Array(Types::U32, 2));
        let x = Expr::new(arr, sp(), ExprKind::Array(vec![one.clone(), one]));
        span_of(m, x)
    });
    let called = calls(Mode::Borrow, |m| {
        let arr = m.tys.intern(TyKind::Array(Types::U32, 2));
        let x = Expr::new(arr, sp(), ExprKind::Call { callee: Callee::Fn(FnId(2)), args: vec![] });
        span_of(m, x)
    });
    for m in [literal, called] {
        let err = verify(&m).expect_err("a span of a value");
        assert!(err.rule == Rule::V01 && err.message.contains("span of a non-place"), "{err}");
    }
    let written = calls(Mode::Inout, |m| {
        let x = k(m);
        span_of(m, x)
    });
    let err = verify(&written).expect_err("an inout span of a constant");
    assert!(err.rule == Rule::V05 && err.message.contains("inout argument is not a place"), "{err}");
}
