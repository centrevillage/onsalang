//! Unit tests of the summaries of kinds and drops.

use crate::summary::Read;
use crate::tests::{check, codes, def};
use crate::ty::{BuiltinTy, FloatKind, IntKind, Ty};
use crate::{Analysis, Kind};

/// Whether dropping a value of `t`, with no type parameters in scope, needs
/// `Alloc` (§12.2). A type that holds itself has no answer, so no use.
fn needs_alloc_drop(a: &Analysis, t: crate::ty::TyId) -> bool {
    Read::new(a, Vec::new()).of(t).drops.unwrap_or(false)
}

/// A generic type nested in itself has the kind of what it
/// holds (R-310), and a generic type with an Affine argument is Affine
/// whether the substituted field types were interned elsewhere or not
/// (R-30: the walks read the fields under the arguments, W4-05 U1).
#[test]
fn kinds_read_generic_fields_under_their_arguments() {
    let mut a = check("pub struct Pair[T] { a: T }\npub struct Holder[T: ?Dup] { items: (T, U32) }\n");
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let i32 = a.types.int(IntKind::I32);
    let inner = a.types.intern(Ty::Named(def(&a, "Pair"), vec![i32]));
    let outer = a.types.intern(Ty::Named(def(&a, "Pair"), vec![inner]));
    let outer3 = a.types.intern(Ty::Named(def(&a, "Pair"), vec![outer]));
    for t in [inner, outer, outer3] {
        assert_eq!(a.kind_of(t), Some(Kind::Copy));
    }
    let f32 = a.types.float(FloatKind::F32);
    let buf = a.types.builtin(BuiltinTy::Buf, vec![f32]);
    let holder = a.types.intern(Ty::Named(def(&a, "Holder"), vec![buf]));
    let field = Ty::Tuple(vec![buf, a.types.int(IntKind::U32)]);
    assert_eq!(a.types.find(&field), None, "the field type is not interned");
    assert_eq!(a.kind_of(holder), Some(Kind::Affine));
    a.types.intern(field);
    assert_eq!(a.kind_of(holder), Some(Kind::Affine));
    assert!(needs_alloc_drop(&a, holder));
    let pair_of_str = a.types.builtin(BuiltinTy::Str, vec![]);
    let p1 = a.types.intern(Ty::Named(def(&a, "Pair"), vec![pair_of_str]));
    let p2 = a.types.intern(Ty::Named(def(&a, "Pair"), vec![p1]));
    assert!(needs_alloc_drop(&a, p2), "`Pair[Pair[Str]]` holds a `Str`");
}

/// A type that holds itself by value (E0311) has no kind.
#[test]
fn a_type_that_holds_itself_has_no_kind() {
    let srcs =
        ["pub struct Node { v: I32, next: Node }\n", "pub struct W[T] { a: T }\npub struct Node { w: W[Node] }\n"];
    for src in srcs {
        let run = move || {
            let mut a = check(src);
            let node = a.types.intern(Ty::Named(def(&a, "Node"), vec![]));
            (a.kind_of(node), needs_alloc_drop(&a, node))
        };
        assert_eq!(onsa_diag::stack::spawn("t", run).unwrap().join().unwrap(), (None, false), "{src}");
    }
}

/// A chain doubling at every step (R-313) has a kind and drop summary
/// both with and without parameters.
#[test]
fn a_chain_that_doubles_each_step_has_its_answers() {
    let mut src = String::from("pub struct A0 { v: F32 }\npub struct G0[T] { v: T }\n");
    for k in 1..=64 {
        src.push_str(&format!("pub struct A{k} {{ x: A{0}, y: A{0} }}\n", k - 1));
        src.push_str(&format!("pub struct G{k}[T] {{ x: G{0}[T], y: G{0}[T] }}\n", k - 1));
    }
    let run = move || {
        let mut a = check(&src);
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        let f32 = a.types.float(FloatKind::F32);
        for (k, name, args) in [(29, "A", vec![]), (29, "G", vec![f32]), (64, "A", vec![]), (64, "G", vec![f32])] {
            let d = def(&a, &format!("{name}{k}"));
            let t = a.types.intern(Ty::Named(d, args.clone()));
            assert_eq!(a.kind_of(t), Some(Kind::Copy), "{name}{k}");
            assert_eq!(Read::new(&a, Vec::new()).of(t).drops, Some(false), "{name}{k}: the drops are found");
        }
    };
    onsa_diag::stack::spawn("t", run).unwrap().join().unwrap();
}

/// A kind is the same whichever declaration is asked first (§18.1; W4-05
/// U2b/b, S-782): each step holds the one before with arguments of two forms,
/// so a walk would keep none of them twice, and `Q` holds five such chains.
#[test]
fn a_kind_does_not_hang_on_the_order() {
    let mut src = String::from("pub struct G0[T] { v: T }\n");
    for k in 1..=10 {
        src.push_str(&format!("pub struct G{k}[T] {{ x: G{0}[Option[T]], y: G{0}[(T, T)] }}\n", k - 1));
    }
    src.push_str("pub struct Z { f0: G10[F32], f1: G10[I32], f2: G10[U8] }\n");
    src.push_str("pub struct Q { z: Z, g0: G10[Bool], g1: G10[I8] }\n");
    let kind_of_q = |z_first: bool| {
        let mut a = check(&src);
        let ty = |a: &mut Analysis, name| a.types.intern(Ty::Named(def(a, name), vec![]));
        let (z, q) = (ty(&mut a, "Z"), ty(&mut a, "Q"));
        if z_first {
            a.kind_of(z);
        }
        a.kind_of(q)
    };
    assert_eq!(kind_of_q(true), kind_of_q(false));
    assert_eq!(kind_of_q(false), Some(Kind::Copy));
}

/// The kinds of 20 bodies keep one summary for each declaration (S-782).
#[test]
fn what_is_kept_does_not_grow_with_the_roots() {
    let mut src = String::from("pub struct G0[T] { v: T }\n");
    for k in 1..=6 {
        src.push_str(&format!("pub struct G{k}[T] {{ x: G{0}[Option[T]], y: G{0}[[T; 2]] }}\n", k - 1));
    }
    let mut shape = String::from("T");
    for n in 0..20 {
        shape = if n % 2 == 0 { format!("Option[{shape}]") } else { format!("({shape}, U8)") };
        src.push_str(&format!("pub fn f{n}[T: Copy](g: G6[{shape}]) -> (G6[{shape}], G6[{shape}]) {{ (g, g) }}\n"));
    }
    let a = check(&src);
    assert_eq!(codes(&a), []);
    let kept = a.known.summaries.borrow().decls.keys().filter(|&&d| a.is_new(d)).count();
    assert!(kept <= 7, "{kept} summaries kept");
}

/// A type that holds itself and a part that needs `Alloc`, or is Affine, has
/// the answer of that part whichever is written first (S-782; the type is an
/// E0311), and the kind does not hang on which declaration of a chain of
/// arguments of two forms is read (the `Facts` of a declaration, its parameter
/// held through both).
#[test]
fn a_part_with_an_answer_outweighs_a_type_that_holds_itself() {
    for src in ["pub struct N { n: N, s: Buf[F32] }\n", "pub struct N { s: Buf[F32], n: N }\n"] {
        let run = move || {
            let mut a = check(src);
            let n = a.types.intern(Ty::Named(def(&a, "N"), vec![]));
            (a.kind_of(n), needs_alloc_drop(&a, n))
        };
        assert_eq!(onsa_diag::stack::spawn("t", run).unwrap().join().unwrap(), (Some(Kind::Affine), true), "{src}");
    }
}

/// A question reads each type once (`Read::seen`): a type made from the one
/// before it twice has 2^40 parts and 40 `TyId`s, with no steps to stop it.
#[test]
fn a_type_made_from_one_type_twice_is_read_once() {
    let mut a = check("");
    let mut t = a.types.float(FloatKind::F32);
    for _ in 0..40 {
        t = a.types.intern(Ty::Tuple(vec![t, t]));
    }
    assert_eq!((a.kind_of(t), needs_alloc_drop(&a, t)), (Some(Kind::Copy), false));
}

/// The facts of a type with no parameter in it are kept for every question
/// (R-449): the judgment of `W[W[…[I32]]]`, which asks the kind of each
/// part, reads the declarations in proportion to the depth, not its square.
#[test]
fn the_questions_of_a_nested_closed_type_grow_with_its_depth() {
    let asked = |d: usize| {
        let ty = format!("{}I32{}", "W[".repeat(d), "]".repeat(d));
        let src = format!("pub struct W[T] {{ v: T }}\npub struct S {{ f: {ty} }}\n");
        // Of this check alone (std is read before, once).
        let run = move || {
            check("");
            let before = crate::summary::NAMED.with(|n| n.get());
            let a = check(&src);
            assert_eq!(codes(&a), []);
            crate::summary::NAMED.with(|n| n.get()) - before
        };
        onsa_diag::stack::spawn("t", run).unwrap().join().unwrap()
    };
    let (d8, d16, d32) = (asked(8), asked(16), asked(32));
    assert!(d16 > d8, "{d8} {d16}");
    // Linear: the step from 16 to 32 is twice that from 8 to 16 (four times if square).
    assert!((d32 - d16) * 2 <= (d16 - d8) * 5, "{d8} {d16} {d32}");
}

/// As a field of a cycle through no value turns to the error type (R-464),
/// what is kept goes only if it holds a declaration of the cycle: the type a
/// flow of it generates goes (its users after have no E0416 of the alias in
/// error), and the summaries of a chain the cycles ask are read once for
/// all of them, not again for each.
#[test]
fn a_cycle_forgets_only_what_holds_its_declarations() {
    let src = "pub struct OC[T: Copy] { t: T }\npub type AE = Array[Buf[F32]]\n\
        pub struct H { p: Ptr[OC[fa.Config]] }\n\
        pub flow fa(x: F32 at sample, k: Ptr[H] at init, e: AE at init) -> F32 at sample { x }\n\
        pub struct U { q: OC[fa.Config] }\npub fn f(x: OC[fa.Config]) -> I32 { 0 }\n";
    let a = check(src);
    let users = src.find("pub struct U").unwrap() as u32;
    assert!(!a.diagnostics.is_empty() && a.diagnostics.iter().all(|d| d.span.start < users), "{:?}", a.diagnostics);
    let asked = |n: usize| {
        let chain: String = (0..n).map(|i| format!("pub struct C{i} {{ f: C{}, g: I32 }}\n", i + 1)).collect();
        let ring = |i| format!("pub struct R{i}a {{ h: OC[C0], b: Ptr[R{i}b], w: Array[Buf[F32]] }}\n");
        let rings: String = (0..n).map(|i| ring(i) + &format!("pub struct R{i}b {{ p: Ptr[R{i}a] }}\n")).collect();
        let src = format!("pub struct OC[T: Copy] {{ t: T }}\n{rings}{chain}pub struct C{n} {{ g: I32 }}\n");
        let run = move || {
            check("");
            let before = crate::summary::NAMED.with(|n| n.get());
            assert_eq!(codes(&check(&src)).len(), n);
            crate::summary::NAMED.with(|n| n.get()) - before
        };
        onsa_diag::stack::spawn("t", run).unwrap().join().unwrap()
    };
    let (n8, n16, n32) = (asked(8), asked(16), asked(32));
    assert!(n16 > n8, "{n8} {n16}");
    // Linear: the step from 16 to 32 is twice that from 8 to 16 (four times if square).
    assert!((n32 - n16) * 2 <= (n16 - n8) * 5, "{n8} {n16} {n32}");
}
