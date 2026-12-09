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
