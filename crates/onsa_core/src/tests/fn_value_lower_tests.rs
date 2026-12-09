//! W8-09 U2a: the lowering of the named function values. A `fn!` type is a
//! closure and a `fn` one a pointer (`measured_ty`), an `rt fn` the same
//! pointer; a `fn` value where a `fn!` goes is `as_closure` (an argument,
//! each arm of a merge of a `fn!`, a block's tail), an arm that diverges
//! keeps its `panic`; a value whose Core signature is not its type is a
//! wrapper made once ([`crate::lower`]'s table of them); `Buf.zeroed` of
//! elements that hold a function value is an E0200 (S-1296).

use super::{core, core_err, text};
use crate::dump::dump;
use crate::ir::*;

const FNS: &str = "fn inc(x: U32) -> U32 {\n  x + 1\n}\n\nfn dbl(x: U32) -> U32 {\n  x * 2\n}\n\n\
fn takeb(f: fn!(U32) -> U32, x: U32) -> U32 {\n  f.(x)\n}\n\nfn take(f: fn(U32) -> U32) -> U32 {\n  f.(1)\n}\n";

/// The text of the function `name` of the dump of `d`, to its closing brace.
fn fn_text<'a>(d: &'a str, name: &str) -> &'a str {
    let at = d.find(&format!("fn t.{name}(")).unwrap_or_else(|| panic!("no `{name}` in\n{d}"));
    let len = d[at..].find("\n}\n").unwrap_or_else(|| panic!("no end of `{name}`"));
    &d[at..at + len]
}

#[test]
fn a_fn_bang_type_is_a_closure_and_a_fn_type_a_pointer_of_no_rt() {
    let src = format!(
        "{FNS}pub fn h(f: fn!(U32) -> U32, g: fn(U32) -> U32, r: rt fn(U32) -> U32) -> U32 {{\n  f.(g.(r.(1)))\n}}\n"
    );
    let m = core(&src);
    let h = m.fns.iter().find(|f| f.name == "t.h").unwrap();
    let kinds: Vec<_> = h.params.iter().map(|p| m.tys.kind(p.ty).clone()).collect();
    let sig = Box::new(FnSig { params: vec![(Mode::Borrow, Types::U32)], ret: Types::U32 });
    assert_eq!(kinds, [TyKind::Closure(sig.clone()), TyKind::FnPtr(sig.clone()), TyKind::FnPtr(sig)]);
}

/// §8.1 rule 3: an `rt fn` value where a `fn` goes is of the same Core type,
/// with no conversion.
#[test]
fn an_rt_function_value_where_a_fn_goes_is_the_value_itself() {
    let src = format!("{FNS}pub fn go(g: rt fn(U32) -> U32) -> U32 {{\n  take(g)\n}}\n");
    assert!(fn_text(&text(&src), "go").contains("t.take(g)"), "{}", text(&src));
}

#[test]
fn a_fn_value_at_a_fn_bang_argument_is_a_closure_of_no_environment() {
    let src = format!("{FNS}pub fn go(g: fn(U32) -> U32) -> U32 {{\n  takeb(inc, 1) + takeb(g, 2)\n}}\n");
    let d = text(&src);
    let go = fn_text(&d, "go");
    assert!(go.contains("t.takeb(as_closure(fn t.inc), 1:U32)") && go.contains("as_closure(g)"), "{go}");
}

/// Each arm of a merge of a `fn!` and a block's tail of one is converted
/// (sema records each of its own type); an arm that diverges is its `panic`.
#[test]
fn the_arms_of_a_merge_of_a_fn_bang_are_closures() {
    let src = format!(
        "{FNS}pub enum M {{\n  Up,\n  Down,\n}}\n\npub fn go(c: Bool, n: U32, m: M) -> U32 {{\n  let a = takeb(if c {{ inc }} else {{ dbl }}, 1)\n  let b = takeb(match m {{\n    M.Up => inc,\n    M.Down => dbl,\n  }}, 2)\n  let d = takeb({{\n    let k: U32 = 2\n    if k > n {{ inc }} else {{ dbl }}\n  }}, 3)\n  a + b + d + takeb(if c {{ inc }} else {{ panic(\"no\") }}, 4) + takeb({{ inc }}, 5)\n}}\n"
    );
    let d = text(&src);
    let go = fn_text(&d, "go");
    assert_eq!(go.matches("as_closure(fn t.inc)").count(), 5, "{go}");
    assert_eq!(go.matches("as_closure(fn t.dbl)").count(), 3, "{go}");
    assert!(go.contains("panic(\"no\")") && !go.contains("as_closure(panic"), "{go}");
}

/// F2, F3: a member a flow generates of a parameter in Core alone and the
/// `default` of a type of no declaration are values of a wrapper of their
/// type, one each whatever the uses, whose body calls the member or is the
/// default.
#[test]
fn a_value_of_another_core_signature_is_one_wrapper() {
    let src = "pub flow fan(l: F32 at sample) -> F32 at sample {\n  l\n}\n\n\
fn make(mk: fn(F32) -> fan.State) -> fan.State {\n  mk.(8.0)\n}\n\n\
fn gen[T: Default]() -> T {\n  let d = T.default\n  d.()\n}\n\n\
pub fn go() -> U32 {\n  let _ = make(fan.init)\n  var st = make(fan.init)\n  let r = fan.reset\n  r.(inout st)\n  gen::[U32]() + gen::[U32]()\n}\n";
    let m = core(src);
    let d = dump(&m);
    let init = m.fns.iter().filter(|f| f.name == "__value.t.fan.init").collect::<Vec<_>>();
    assert_eq!(init.len(), 1, "{d}");
    assert!(m.fns.iter().all(|f| f.name != "__value.t.fan.reset"), "a member of no parameter in Core alone: {d}");
    assert_eq!(m.fns.iter().filter(|f| f.name == "__default.U32").count(), 1, "{d}");
    let w = &d[d.find("fn __value.t.fan.init(").unwrap()..];
    assert!(w.starts_with("fn __value.t.fan.init(a0: F32) -> t.fan.State sret"), "{w}");
    assert!(w[..w.find("\n}\n").unwrap()].contains("t.fan.init("), "{w}");
    assert!(d.contains("fn __default.U32() -> U32 {\n  0:U32\n}"), "{d}");
    assert!(d.contains("let r: fn(inout t.fan.State) -> () = fn t.fan.reset"), "{d}");
}

/// S-1296: a function value has no zero, so `Buf.zeroed` of elements that
/// are or hold one (a part of a tuple, a field) is an E0200, not one of a
/// number.
#[test]
fn buf_zeroed_of_function_values_is_not_supported() {
    let held = "pub struct H {\n  n: U32,\n  f: fn(U32) -> U32,\n}\n\n";
    for ty in ["fn(U32) -> U32", "(U32, H)", "[H; 2]"] {
        let src =
            format!("{held}pub fn go() -> U32 uses {{Alloc}} {{\n  let b = Buf::[{ty}].zeroed(2)\n  b.len()\n}}\n");
        let diags = core_err(&src);
        assert_eq!(diags[0].code, onsa_diag::Code::E0200, "{src}");
        assert!(diags[0].message.contains("`Buf.zeroed`"), "{src}: {}", diags[0].message);
    }
    core(&format!(
        "{held}pub fn go() -> U32 uses {{Alloc}} {{\n  let b = Buf::[(U32, Bool)].zeroed(2)\n  b.len()\n}}\n"
    ));
}

/// The wrapper of `name` in `m`, which there is one of.
fn one<'a>(m: &'a Module, name: &str) -> &'a FnDef {
    let found: Vec<_> = m.fns.iter().filter(|f| f.name == name).collect();
    assert_eq!(found.len(), 1, "one `{name}` in\n{}", dump(m));
    found[0]
}

/// W8-09 U2b, §4.4: a variant of a payload as a value is a wrapper of its
/// type and tag, one whatever the uses, one of each type an enum is made
/// at; its body makes the variant of its `move` parameters, a payload not
/// Copy taken (`move a0`), a Copy one read.
#[test]
fn a_variant_value_is_one_wrapper_of_each_type_and_tag() {
    let src = "pub enum Sh {\n  Circle(F32),\n  Many(Buf[F32]),\n}\n\n\
fn mk(f: fn(move Buf[F32]) -> Sh) -> Sh uses {Alloc} {\n  f.(Buf::[F32].zeroed(2))\n}\n\n\
pub fn go() -> Bool uses {Alloc} {\n  let c = Sh.Circle\n  let d = Sh.Circle\n  let _ = mk(Sh.Many)\n  let _ = c.(1.0)\n  let _ = d.(2.0)\n  let a = Some::[U8]\n  let b = Some::[F32]\n  let _ = Some::[U8]\n  let _ = b.(2.0)\n  a.(1) == Some(1)\n}\n";
    let m = core(src);
    let d = dump(&m);
    for (name, body) in [
        ("__ctor.N4_t.Sh.0", "t.Sh.Circle(a0)"),
        ("__ctor.N4_t.Sh.1", "t.Sh.Many(move a0)"),
        ("__ctor.N19_std.core.Option__U8.1", "Option__U8.Some(a0)"),
        ("__ctor.N20_std.core.Option__F32.1", "Option__F32.Some(a0)"),
    ] {
        let at = d.find(&format!("fn {name}(move a0: ")).unwrap_or_else(|| panic!("{name}: {d}"));
        assert!(d[at..at + d[at..].find("\n}\n").unwrap()].contains(body), "{name}: {d}");
        assert_eq!(one(&m, name).params[0].mode, Mode::Move, "{d}");
    }
    let go = fn_text(&d, "go");
    assert_eq!(go.matches("fn __ctor.N4_t.Sh.0").count(), 2, "{go}");
    assert!(go.contains("t.mk(fn __ctor.N4_t.Sh.1)"), "{go}");
}

/// W8-09 U2b, §6.1: a `target` declaration of std as a value is a wrapper
/// whose body is its primitive, one of each primitive and type (two of
/// `T.round_from` at two types, two of `Buf.zeroed` of one primitive), at
/// the declaration in std (S-1304).
#[test]
fn a_target_value_is_one_wrapper_of_each_primitive_and_type() {
    let src = "fn via[T: Float](k: U32) -> T {\n  let g: fn(U32) -> T = T.round_from\n  g.(k)\n}\n\n\
pub fn go(b: U32) -> F32 uses {Alloc} {\n  let g = F32.from_bits\n  let h = F32.from_bits\n  let z = Buf::[U32].zeroed\n  let _ = z.(2)\n  let y = Buf::[F32].zeroed\n  let _ = y.(2)\n  let _ = via::[F64](b)\n  g.(b) + h.(b) + via::[F32](b)\n}\n";
    let m = core(src);
    let d = dump(&m);
    let user = m.fns.iter().find(|f| f.name == "t.go").unwrap().span.file;
    for (name, body) in [
        ("__prim.from_bits.F32.U32_F32", "from_bits.F32(a0)"),
        ("__prim.round.U32.F32.U32_F32", "round.U32.F32(a0)"),
        ("__prim.round.U32.F64.U32_F64", "round.U32.F64(a0)"),
        ("__prim.buf.zeroed.U32_Buf_U32", "buf.zeroed(a0)"),
        ("__prim.buf.zeroed.U32_Buf_F32", "buf.zeroed(a0)"),
    ] {
        let w = one(&m, name);
        assert_ne!(w.span.file, user, "{name}: at its declaration in std");
        let value = w.body.as_ref().and_then(|b| b.value.as_deref()).unwrap();
        assert!(matches!(value.kind, ExprKind::Prim { .. }) && value.span == w.span, "{name}: {d}");
        assert!(d.contains(&format!("fn {name}(a0: ")) && d.contains(body), "{name}: {d}");
    }
    assert_eq!(fn_text(&d, "go").matches("fn __prim.from_bits.F32.U32_F32").count(), 2, "{d}");
}

/// §11.8, S-1304: `assert_near` panics at its call, which a wrapper is not;
/// `array.from_fn` is expanded where it is called; the `std.test` ones have
/// no primitive to run (M5): each as a value is an E0200 naming it. So is
/// `Buf.zeroed` of function values as a value (S-1296), as its call is.
#[test]
fn target_values_of_no_wrapper_are_not_supported() {
    let forms = [
        ("use std.dsp.test.assert_near\n", "assert_near", "`std.dsp.test.assert_near` as a function value"),
        ("use std.array\n", "array.from_fn::[U32, 3]", "`std.array.from_fn` as a function value"),
        ("use std.test.check\n", "check::[U32]", "`std.test.check` as a function value"),
        ("", "Buf::[fn(U32) -> U32].zeroed", "`Buf.zeroed` of elements that are or hold function values"),
    ];
    for (head, value, says) in forms {
        let src = format!("{head}\npub fn go() -> U32 {{\n  let _ = {value}\n  1\n}}\n");
        let diags = core_err(&src);
        assert_eq!(diags.len(), 1, "{src}");
        assert_eq!(diags[0].code, onsa_diag::Code::E0200, "{src}");
        assert!(diags[0].message.contains(says), "{src}: {}", diags[0].message);
    }
}
