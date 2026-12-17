//! Unit tests of the Core layout (§12.4).

use super::*;
use crate::ir::{FnSig, Mode, TypeDef, Types};
use crate::target::{Target, place_module, size_align};
use crate::{FloatKind, IntKind};

const F32: CTy = Types::float(FloatKind::F32);

fn arr(m: &mut Module, e: CTy, n: u32) -> CTy {
    m.tys.intern(TyKind::Array(e, n))
}

/// A value of no elements or no fields takes the bytes its C takes (R-504): an
/// array of none one element (`a[1]`), `()` and a record of no fields one byte
/// (`onsa_unit`, `uint8_t onsa_empty`).
#[test]
fn no_value_is_of_no_bytes() {
    let mut m = Module::default();
    let none = arr(&mut m, F32, 0);
    m.types.push(TypeDef { name: "t.Nothing".into(), kind: TypeDefKind::Struct { fields: Vec::new() } });
    m.types.push(TypeDef {
        name: "t.Fields".into(),
        kind: TypeDefKind::Struct { fields: vec![("none".into(), none), ("v".into(), F32)] },
    });
    m.types.push(TypeDef {
        name: "t.Opt".into(),
        kind: TypeDefKind::Enum { variants: vec![("None".into(), Vec::new()), ("Some".into(), vec![none])] },
    });
    let (four, f64s) = (arr(&mut m, F32, 4), arr(&mut m, Types::float(FloatKind::F64), 0));
    let kinds = [
        TyKind::Tuple(Box::new([])),
        TyKind::Tuple(Box::new([Types::UNIT, F32])),
        TyKind::Tuple(Box::new([none, F32])),
        TyKind::Struct(TypeId(0)),
        TyKind::Struct(TypeId(1)),
        TyKind::Enum(TypeId(2)),
    ]
    .map(|k| m.tys.intern(k));
    let cases = [
        (none, (4, 4)),
        (f64s, (8, 8)),
        (arr(&mut m, none, 4), (16, 4)),
        (arr(&mut m, four, 0), (16, 4)),
        (Types::UNIT, (1, 1)),
        (kinds[0], (1, 1)),
        (kinds[1], (8, 4)),
        (kinds[2], (8, 4)),
        (kinds[3], (1, 1)),
        (kinds[4], (8, 4)),
        (kinds[5], (8, 4)),
        (arr(&mut m, F32, 3), (12, 4)),
    ];
    m.fill_all_facts();
    place_module(&mut m, &Target::default());
    for (ty, want) in cases {
        assert_eq!(size_align(&m, ty), want, "{:?}", m.tys.kind(ty));
    }
}

/// The state of a delay of `[F32; 0]` (the flow of R-504): its field takes four
/// bytes, so the marks follow at 4 and 5.
#[test]
fn a_delay_of_no_elements_takes_one() {
    let mut m = crate::tests::core(
        "pub flow f(x: F32 at sample) -> F32 at sample {\n  let z: [F32; 0] = ([] at sample)\n  \
         let p = prev~(z, [])\n  x + F32.round_from(p.len())\n}\n",
    );
    place_module(&mut m, &Target::default());
    let l = &m.layouts().flows[0];
    let at = |n: &str| l.fast_fields.iter().find(|f| f.name == n).map(|f| (f.offset, f.size));
    assert_eq!((l.size, l.align), (8, 4));
    assert_eq!(at("_poisoned"), Some((4, 1)));
    assert_eq!(at("_initialized"), Some((5, 1)));
}

/// The internal error `f` stops with ([`onsa_diag::internal::bug`]).
fn internal_error_of(f: impl FnOnce()) -> String {
    let payload = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).expect_err("an internal error");
    match payload.downcast::<onsa_diag::internal::InternalBug>() {
        Ok(b) => b.message,
        Err(p) => std::panic::resume_unwind(p),
    }
}

/// The module of the types of the tests of the facts at the pointer width
/// `ptr`: `S { v: Span[F32], k: U8 }` (`TypeId(0)`), `E { A, B(Span[F32]) }`
/// (`TypeId(1)`), `O` opaque (`TypeId(2)`), and its types by name.
fn of_width(ptr: u32) -> (Module, std::collections::HashMap<&'static str, CTy>) {
    let mut m = Module::default();
    let span = m.tys.intern(TyKind::Span(F32));
    let u8t = Types::int(IntKind::U8);
    let def = |name: &str, kind| TypeDef { name: name.into(), kind };
    m.types.push(def("t.S", TypeDefKind::Struct { fields: vec![("v".into(), span), ("k".into(), u8t)] }));
    m.types.push(def("t.E", TypeDefKind::Enum { variants: vec![("A".into(), vec![]), ("B".into(), vec![span])] }));
    m.types.push(def("t.O", TypeDefKind::Opaque));
    let fn_ = TyKind::FnPtr(Box::new(FnSig { params: vec![(Mode::Borrow, span)], ret: span }));
    let kinds = [
        ("span", TyKind::Span(F32)),
        ("buf", TyKind::Buf(span)),
        ("fn", fn_),
        ("planar", TyKind::Array(span, 2)),
        ("pair", TyKind::Tuple(Box::new([u8t, span]))),
        ("s", TyKind::Struct(TypeId(0))),
        ("e", TyKind::Enum(TypeId(1))),
        ("o", TyKind::Struct(TypeId(2))),
        ("f32s", TyKind::Array(F32, 2)),
        ("span_of_span", TyKind::Span(span)),
    ];
    let names = kinds.into_iter().map(|(n, k)| (n, m.tys.intern(k))).collect();
    m.fill_all_facts();
    place_module(&mut m, &Target { ptr, ..Default::default() });
    (m, names)
}

/// Spec §12.4, §5.3: a `Span` is a pointer and a length, a `Buf` and a
/// function value a pointer, of the target width; what
/// holds them is laid out at that width too.
#[test]
fn the_layout_is_at_the_pointer_width_of_the_target() {
    for (ptr, want) in [
        (
            8,
            [
                ("span", (16, 8)),
                ("buf", (8, 8)),
                ("fn", (8, 8)),
                ("planar", (32, 8)),
                ("pair", (24, 8)),
                ("s", (24, 8)),
            ],
        ),
        (
            4,
            [("span", (8, 4)), ("buf", (4, 4)), ("fn", (4, 4)), ("planar", (16, 4)), ("pair", (12, 4)), ("s", (12, 4))],
        ),
    ] {
        let (m, ty) = of_width(ptr);
        for (name, sa) in want {
            assert!(m.facts(ty[name]).pointer, "{name}");
            assert_eq!(size_align(&m, ty[name]), sa, "`{name}` at {ptr}");
        }
        assert!(m.facts(ty["e"]).pointer);
        assert!(!m.facts(ty["f32s"]).pointer);
        // `E`: a tag of one byte, then the payload at its alignment.
        assert_eq!(size_align(&m, ty["e"]), (3 * ptr, ptr), "`e` at {ptr}");
        assert_eq!(size_align(&m, ty["o"]), (0, 1));
    }
}

/// A value holds a view when it is a `Span` or holds one by value: in an
/// element, a part, a field or a payload; not the element of a `Buf` or what
/// a function value takes or gives, nor a type of no fields known.
#[test]
fn a_value_views_by_what_it_holds() {
    let (m, ty) = of_width(8);
    let views = |n: &str| m.facts(ty[n]).views;
    for n in ["span", "planar", "pair", "s", "e", "span_of_span"] {
        assert!(views(n), "`{n}` holds a view");
    }
    for n in ["buf", "fn", "o", "f32s"] {
        assert!(!views(n), "`{n}` holds no view");
    }
    assert!(!m.facts(Types::UNIT).views && !m.facts(F32).views);
}

/// The facts are read once they are filled, and filled once: a type met
/// again on the way down holds itself by value, which the check rejects, so
/// lowering stops with an internal error rather than going on.
#[test]
fn a_type_that_holds_itself_or_has_no_facts_is_an_internal_error() {
    let mut m = Module::default();
    let s = m.tys.intern(TyKind::Struct(TypeId(0)));
    let pair = m.tys.intern(TyKind::Tuple(Box::new([F32, s])));
    m.types.push(TypeDef { name: "t.S".into(), kind: TypeDefKind::Struct { fields: vec![("p".into(), pair)] } });
    assert_eq!(
        internal_error_of(|| {
            m.facts(F32);
        }),
        "the facts of `F32` read before they are filled"
    );
    let message = internal_error_of(|| m.clone().fill_facts(s));
    assert!(message.ends_with("holds itself by value"), "{message}");
    // Filled twice, the facts are the same, and no part is met again.
    let mut m = Module::default();
    let pair = m.tys.intern(TyKind::Tuple(Box::new([F32, Types::UNIT])));
    m.fill_facts(pair);
    m.fill_facts(pair);
    m.fill_all_facts();
    assert_eq!(
        m.facts(pair),
        TyFacts { depth: 1, leaves: 2, views: false, pointer: false, copy: true, drop: DropKind::None }
    );
}

/// The verifier holds the facts to cover the type table (V-20): a slot
/// empty or open, the table of facts shorter, or longer by a filled slot,
/// is rejected.
#[test]
fn the_verifier_rejects_facts_that_do_not_cover_the_types() {
    let m = crate::tests::core("pub flow f(x: F32 at sample) -> F32 at sample {\n  x\n}\n");
    assert!(m.has_all_facts());
    let last = m.facts.of.len() - 1;
    for i in 0..5 {
        let mut m = m.clone();
        let of = &mut m.facts.of;
        match i {
            0 => of[0] = Slot::Empty,
            1 => of[3] = Slot::Open,
            2 => of[last] = Slot::Empty,
            3 => assert!(of.pop().is_some()),
            _ => of.push(of[0]),
        }
        let err = crate::verify(&m).expect_err("facts");
        assert!(err.rule == crate::Rule::V20 && err.message.contains("the facts do not cover"), "{i}: {err}");
    }
}

/// The tag of an enum is the smallest of U8, U16, U32 for its number of variants.
#[test]
fn the_tag_of_an_enum_by_its_variants() {
    for (n, want) in [(2usize, (2, 1)), (256, (2, 1)), (257, (4, 2)), (65536, (4, 2)), (65537, (8, 4))] {
        let mut m = Module::default();
        let u8t = Types::int(IntKind::U8);
        let variants = (0..n).map(|i| (format!("V{i}"), vec![u8t])).collect();
        m.types.push(TypeDef { name: "t.E".into(), kind: TypeDefKind::Enum { variants } });
        let e = m.tys.intern(TyKind::Enum(TypeId(0)));
        m.fill_all_facts();
        place_module(&mut m, &Target::default());
        assert_eq!(size_align(&m, e), want, "{n} variants");
    }
}

/// Char is four bytes.
#[test]
fn a_char_is_four_bytes() {
    let mut m = Module::default();
    let t = m.tys.intern(TyKind::Tuple(Box::new([Types::CHAR, Types::UNIT])));
    m.fill_all_facts();
    place_module(&mut m, &Target::default());
    assert_eq!(size_align(&m, Types::CHAR), (4, 4));
    assert_eq!(size_align(&m, t), (8, 4));
}

/// The bulk of a state at the threshold; a bulk array wider than the pointer sets the alignment.
#[test]
fn bulk_at_the_threshold_and_its_alignment() {
    let mut m = Module::default();
    let f64t = Types::float(FloatKind::F64);
    let arr = m.tys.intern(TyKind::Array(f64t, 512));
    m.types.push(TypeDef { name: "t.S".into(), kind: TypeDefKind::Struct { fields: vec![("a".into(), arr)] } });
    m.fill_all_facts();
    let placement = |m: &mut Module, n| {
        place_module(m, &Target { ptr: 4, bulk_threshold: Some(n) });
        m.layouts().flow_layout(m, TypeId(0))
    };
    let at = placement(&mut m, 4096);
    assert_eq!((at.bulk_size, at.size, at.align), (4096, 4, 8), "{at:?}");
    assert_eq!(placement(&mut m, 4097).bulk_size, 0);
}

/// W8-04 U1: a struct or an enum is Copy when its declaration is and its
/// parts are (§4.6): one declared not Copy (`Facts::declare`, a flow's
/// state) is not, of parts all Copy; one not declared is, as is the same
/// struct declared Copy; a struct that holds a `Buf` is not.
#[test]
fn a_struct_is_copy_by_its_declaration_and_its_parts() {
    let mut m = Module::default();
    let u8t = Types::int(IntKind::U8);
    let buf = m.tys.intern(TyKind::Buf(F32));
    let def =
        |name: &str, fields: Vec<(String, CTy)>| TypeDef { name: name.into(), kind: TypeDefKind::Struct { fields } };
    m.types.push(def("t.State", vec![("k".into(), u8t)]));
    m.types.push(def("t.Plain", vec![("k".into(), u8t)]));
    m.types.push(def("t.Held", vec![("b".into(), buf)]));
    m.types.push(def("t.Said", vec![("k".into(), u8t)]));
    m.facts.declare(TypeId(0), false);
    m.facts.declare(TypeId(3), true);
    let copy: Vec<bool> = (0..4)
        .map(|i| {
            let t = m.tys.intern(TyKind::Struct(TypeId(i)));
            m.copy(t)
        })
        .collect();
    assert_eq!(copy, [false, true, false, true], "State Plain Held Said");
    // Not Copy of its declaration, a state has nothing to drop (W8-04 U2).
    let ids: Vec<CTy> = (0..4).map(|i| m.tys.intern(TyKind::Struct(TypeId(i)))).collect();
    let drop: Vec<DropKind> = ids.into_iter().map(|t| m.facts(t).drop).collect();
    assert_eq!(drop, [DropKind::None, DropKind::None, DropKind::Parts, DropKind::None], "State Plain Held Said");
    let span = m.tys.intern(TyKind::Span(F32));
    assert!(!m.copy(buf) && m.copy(F32) && m.copy(span));
}

/// Declaration order, nested generic arguments and the U32 boundary (R-30, R-313).
#[test]
fn named_types_are_placed_under_their_arguments() {
    let mut src = String::from(
        "pub struct W[T] { v: T }\npub struct R[const N: U32] { xs: [F32; N] }\n\
         pub struct Mixed { x: U8, y: W[W[W[I32]]], z: R[3], a: (F64, U8) }\n\
         pub enum One { A }\npub struct Ints { a: I8, b: U16, c: I32, d: U64, e: I16, f: U8, g: I64, h: U32 }\n\
         pub enum Big { A(F64), B(U8, U8) }\npub struct G0[T] { v: T }\n",
    );
    for i in 1..=30 {
        src.push_str(&format!("pub struct G{i}[T] {{ x: G{0}[T], y: G{0}[T] }}\n", i - 1));
    }
    src.push_str("pub struct Fits { a: G29[F32] }\npub struct Over { a: G30[F32] }\n");
    let (_, pkg, a) = crate::tests::checked(&src);
    let ids = ["Mixed", "Big", "Fits", "Over", "One", "Ints"].map(|name| {
        onsa_sema::DefId(a.defs.iter().position(|d| d.name == name && a.modules.is_own(d.module)).unwrap() as u32)
    });
    let layouts = crate::lower::type_layouts(&pkg, &a, &ids, &Target::default(), &Default::default());
    let [mixed, big, fits, over, one, ints] = ids.map(|d| layouts[&d].as_ref());
    let mixed = mixed.unwrap();
    assert_eq!((mixed.size, mixed.align), (40, 8));
    assert_eq!(mixed.offsets, [0, 4, 8, 24]);
    assert_eq!((big.unwrap().size, big.unwrap().align), (16, 8));
    assert_eq!((one.unwrap().size, one.unwrap().align), (1, 1));
    assert_eq!(ints.unwrap().offsets, [0, 2, 4, 8, 16, 18, 24, 32]);
    assert_eq!(ints.unwrap().size, 40);
    assert_eq!(fits.unwrap().size, 4 << 29);
    assert_eq!(over.unwrap_err().code, onsa_diag::Code::E0409);
}

/// Each root has the limit of the instances (§4.5) to itself: one over it has
/// no layout, and those before and after it have theirs (§12.1).
#[test]
fn the_instances_of_a_named_type_are_counted_for_it_alone() {
    let src = "pub struct V[const N: U32] { a: [U8; N] }\n\
               pub struct A { x: V[1], y: V[2] }\npub struct B { x: V[3], y: V[4] }\n\
               pub struct C { x: V[5], y: V[6], z: V[7] }\npub struct D { x: V[8], y: V[9] }\n";
    let (_, pkg, a) = crate::tests::checked(src);
    let ids = ["A", "B", "C", "D"].map(|name| {
        onsa_sema::DefId(a.defs.iter().position(|d| d.name == name && a.modules.is_own(d.module)).unwrap() as u32)
    });
    let opts = crate::lower::LowerOptions { instance_limit: 3, ..Default::default() };
    let layouts = crate::lower::type_layouts(&pkg, &a, &ids, &Target::default(), &opts);
    let sizes = ids.map(|d| layouts[&d].as_ref().map(|l| l.size).map_err(|e| e.code));
    assert_eq!(sizes, [Ok(3), Ok(7), Err(onsa_diag::Code::E0423), Ok(17)]);
}
