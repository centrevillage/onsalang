//! The places of a second-class type (§5.3): a `fn!` (S-1029) is the type
//! of a default-mode argument alone, where a `Span` is also that of an
//! `inout` argument, a borrow binding, a planar element and a type argument
//! of a `?Escape` parameter.

use super::*;
use crate::tests::{check, def};

#[test]
fn a_bang_stands_at_a_default_mode_argument_alone() {
    let src = "pub fn f(a: fn!(U32) -> U32, b: fn(U32) -> U32, c: Span[F32], d: fn(fn!(U32) -> U32) -> U32) {}\n";
    let a = check(src);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let p: Vec<TyId> = a.def(def(&a, "f")).as_fn().unwrap().params.iter().map(|p| p.ty).collect();
    let (bang, plain, span, holder) = (p[0], p[1], p[2], p[3]);
    let under = Bounds { a: &a, generics: &[] };
    assert_eq!([bang, plain, span, holder].map(|t| second_class(&under, t)), [true, false, true, false]);
    let places = [
        (Pos::Arg(Mode::Borrow), ROOT),
        (Pos::Arg(Mode::Inout), ROOT),
        (Pos::Arg(Mode::Move), ROOT),
        (Pos::Bind, ROOT),
        (Pos::Arg(Mode::Borrow), PLANAR),
        (Pos::Bind, PLANAR),
        LIFTED,
        (Pos::Other, ROOT),
        ARGUMENT,
        (Pos::Alias, ROOT),
        (Pos::Alias, INSIDE),
    ];
    let of = |t| places.map(|at| fits(&a, t, at));
    assert_eq!(of(bang), [true, false, false, false, false, false, false, false, false, true, true]);
    assert_eq!(of(span), [true, true, false, true, true, true, true, false, false, true, true]);
    // A type argument holds no `fn!` out of the arguments of a function type.
    assert_eq!([bang, holder, plain].map(|t| no_kind_argument(&under, t, false)), [true, false, false]);
    assert!(no_kind_argument(&under, bang, true), "`?Escape` takes no `fn!`");
}
