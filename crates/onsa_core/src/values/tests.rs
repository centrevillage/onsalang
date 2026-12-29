use super::*;
use crate::{FnSig, TypeDef, TypeId};
use onsa_diag::{FileId, Span, internal};

fn b32(xs: &[u32]) -> ValueNode {
    Scalars(ScalarBits::B32(xs.into()))
}

fn b64(xs: &[u64]) -> ValueNode {
    Scalars(ScalarBits::B64(xs.into()))
}

fn aggregate(m: &mut Module, kind: TypeDefKind) -> CTy {
    let id = TypeId(m.types.len() as u32);
    let t = if matches!(kind, TypeDefKind::Struct { .. }) { TyKind::Struct(id) } else { TyKind::Enum(id) };
    m.types.push(TypeDef { name: "T".into(), kind });
    m.tys.intern(t)
}

#[test]
fn rejects_bad_shapes_at_the_constant() {
    let mut m = Module::default();
    let mut v = Values::default();
    let u = Types::U32;
    let x = v.intern(&m, u, Scalar(0));
    let y = v.intern(&m, Types::BOOL, Scalar(0));
    let tuple = m.tys.intern(TyKind::Tuple(Box::new([u])));
    let row = m.tys.intern(TyKind::Array(u, 2));
    let nested = m.tys.intern(TyKind::Array(tuple, 1));
    let bytes = m.tys.intern(TyKind::Array(Types::int(IntKind::U8), 1));
    let single = m.tys.intern(TyKind::Array(u, 1));
    let s = aggregate(&mut m, TypeDefKind::Struct { fields: vec![("x".into(), u)] });
    let e = aggregate(&mut m, TypeDefKind::Enum { variants: vec![("A".into(), vec![u])] });
    let span = Span::new(FileId(0), 7, 10);
    let _scope = internal::item_scope(span);
    for (ty, node) in [
        (Types::BOOL, Scalar(2)),
        (Types::CHAR, Scalar(0xd800)),
        (Types::UNIT, Scalar(1)),
        (Types::int(IntKind::I8), Scalar(256)),
        (u, Scalar(1 << 32)),
        (tuple, Scalar(0)),
        (u, Fn(FnId(0))),
        (row, b32(&[0])),
        (row, b64(&[0, 1])),
        (bytes, b32(&[256])),
        (row, Parts(Box::new([x, y]))),
        (row, Repeat(y, 2)),
        (row, Repeat(x, 3)),
        (single, Repeat(x, 1)),
        (row, Repeat(ValueId(99), 2)),
        (nested, Parts(Box::new([x]))),
        (nested, Parts(Box::new([]))),
        (nested, b32(&[0])),
        (tuple, Parts(Box::new([y]))),
        (tuple, Parts(Box::new([]))),
        (s, Parts(Box::new([y]))),
        (s, Parts(Box::new([]))),
        (e, Variant(1, Box::new([x]))),
        (e, Variant(0, Box::new([y]))),
        (e, Variant(0, Box::new([]))),
        (e, Parts(Box::new([x]))),
    ] {
        let err = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| v.intern(&m, ty, node))).unwrap_err();
        assert_eq!(err.downcast_ref::<internal::InternalBug>().unwrap().span, Some(span));
    }
}

#[test]
fn packed_and_repeated_integers() {
    let mut m = Module::default();
    let mut v = Values::default();
    let i = Types::int(IntKind::I8);
    let one = m.tys.intern(TyKind::Array(i, 1));
    let two = m.tys.intern(TyKind::Array(i, 2));
    let wide = m.tys.intern(TyKind::Array(Types::int(IntKind::U64), 2));
    let neg = v.intern(&m, i, Scalar(255));
    assert_eq!(neg, v.intern(&m, i, Scalar(255)));
    assert_ne!(neg, v.intern(&m, Types::int(IntKind::U8), Scalar(255)));
    let a = v.intern(&m, one, b32(&[255]));
    let b = v.intern(&m, two, b32(&[255, 255]));
    let c = v.intern(&m, two, b32(&[128, 127]));
    let d = v.intern(&m, wide, b64(&[0, u64::MAX]));
    assert_eq!(v.node(a), &b32(&[255]));
    assert_eq!(v.node(b), &Repeat(neg, 2));
    assert_eq!(b, v.intern(&m, two, Repeat(neg, 2)));
    assert_eq!(v.scalar(c, 0), 128);
    assert_eq!(v.scalar(d, 1), u64::MAX);
    for id in [neg, a, b] {
        assert_eq!(v.int_ranges(&m.tys)(id), Some((-1, -1)));
    }
    assert_eq!(v.int_ranges(&m.tys)(c), Some((-128, 127)));
    assert_eq!(v.int_ranges(&m.tys)(d), Some((0, u64::MAX as i128)));
    let grid = m.tys.intern(TyKind::Array(two, 2));
    let both = v.intern(&m, grid, Parts(Box::new([b, c])));
    let same = v.intern(&m, grid, Parts(Box::new([c, c])));
    assert_eq!(v.node(same), &Repeat(c, 2));
    assert_eq!(v.int_ranges(&m.tys)(both), Some((-128, 127)));
    assert!(c.0 < both.0);
    let single = m.tys.intern(TyKind::Array(two, 1));
    let nested = v.intern(&m, single, Parts(Box::new([c])));
    assert_eq!(v.node(nested), &Parts(Box::new([c])));
    let empty = m.tys.intern(TyKind::Array(i, 0));
    let none = v.intern(&m, empty, b32(&[]));
    assert_eq!(v.int_ranges(&m.tys)(none), None);
    assert!(v.facts().all_zero(none));
}

#[test]
fn canonical_nan_and_signed_zero() {
    let mut m = Module::default();
    let mut v = Values::default();
    for (k, nan, other, negative_zero) in [
        (FloatKind::F32, 0x7fc00000, 0xff800001, 1 << 31),
        (FloatKind::F64, 0x7ff8000000000000, 0xfff0000000000001, 1 << 63),
    ] {
        let ty = Types::float(k);
        let a = m.tys.intern(TyKind::Array(ty, 2));
        let pair = |x, y| if k == FloatKind::F32 { b32(&[x as u32, y as u32]) } else { b64(&[x, y]) };
        let n = v.intern(&m, ty, Scalar(other));
        assert_eq!(v.node(n), &Scalar(nan));
        assert_eq!(n, v.intern(&m, ty, Scalar(nan)));
        let repeated = v.intern(&m, a, pair(nan, other));
        assert_eq!(v.node(repeated), &Repeat(n, 2));
        let packed = v.intern(&m, a, pair(other, 0));
        assert_eq!(v.scalar(packed, 0), nan);
        let zero = v.intern(&m, a, pair(0, 0));
        let mixed = v.intern(&m, a, pair(0, negative_zero));
        let minus = v.intern(&m, ty, Scalar(negative_zero));
        assert_ne!(minus, v.intern(&m, ty, Scalar(0)));
        let facts = v.facts();
        assert!(!facts.all_zero(minus));
        assert!(facts.all_zero(zero));
        assert!(!facts.all_zero(mixed));
        assert_eq!(v.scalar(mixed, 1), negative_zero);
        assert_eq!(v.int_ranges(&m.tys)(zero), None);
    }
}

#[test]
fn fields_and_functions() {
    let mut m = Module::default();
    let mut v = Values::default();
    let f = m.tys.intern(TyKind::FnPtr(Box::new(FnSig { params: vec![], ret: Types::UNIT })));
    let s = aggregate(&mut m, TypeDefKind::Struct { fields: vec![("f".into(), f)] });
    let e = aggregate(&mut m, TypeDefKind::Enum { variants: vec![("A".into(), vec![]), ("B".into(), vec![s, s])] });
    let g = v.intern(&m, f, Fn(FnId(2)));
    let x = v.intern(&m, s, Parts(Box::new([g])));
    let a = v.intern(&m, e, Variant(0, Box::new([])));
    let b = v.intern(&m, e, Variant(1, Box::new([x, x])));
    let facts = v.facts();
    assert!(facts.all_zero(a));
    assert!(!facts.all_zero(b));
    assert!(!facts.names_fn(a));
    assert!(facts.names_fn(b));
    let mut seen = HashSet::new();
    assert!(v.fns(a, &mut seen).is_empty());
    assert_eq!(v.fns(b, &mut seen), [FnId(2)]);
    assert!(v.fns(x, &mut seen).is_empty());
}

#[test]
fn settled_values_are_written_once_and_dumped_without_recursion() {
    use crate::{ConstDef, ConstId, ConstInit, DefId, Expr, ExprKind, Lit, Outcome};
    let mut m = Module::default();
    let mut values = Values::default();
    let at = Span::new(FileId(0), 1, 2);
    let id = ConstId(0);
    let mut ty = m.tys.intern(TyKind::Array(Types::U32, 1_000_000));
    let n = values.intern(&m, Types::U32, Scalar(7));
    let mut v = values.intern(&m, ty, Repeat(n, 1_000_000));
    for _ in 0..5000 {
        ty = aggregate(&mut m, TypeDefKind::Struct { fields: vec![("x".into(), ty)] });
        v = values.intern(&m, ty, Parts(Box::new([v])));
    }
    m.values = values;
    let init = ConstInit::Expr(Expr::new(ty, at, ExprKind::Lit(Lit::Unit)));
    m.consts.push(ConstDef::new("K".into(), ty, at, DefId(0), init));
    m.settle(id, Outcome::Value(v));
    assert_eq!(
        crate::dump_item(&m, "K"),
        format!("const K: T = {}[7:U32; 1000000]{}\n", "T { x: ".repeat(5000), " }".repeat(5000))
    );
    assert!(crate::item_depths(&m).is_empty());
    let err = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| m.settle(id, Outcome::Failed))).unwrap_err();
    assert_eq!(err.downcast_ref::<internal::InternalBug>().unwrap().span, Some(at));
    assert_eq!(m.const_value(id), Some(v));
}

#[test]
fn a_branch_must_be_untaken_in_every_replica() {
    let mut m = Module::default();
    let mut v = Values::default();
    let row = m.tys.intern(TyKind::Array(Types::BOOL, 2));
    let grid = m.tys.intern(TyKind::Array(row, 2));
    let yes = v.intern(&m, Types::BOOL, Scalar(1));
    let both = v.intern(&m, row, Repeat(yes, 2));
    let mixed = v.intern(&m, row, b32(&[1, 0]));
    let all = v.intern(&m, grid, Repeat(both, 2));
    let some = v.intern(&m, grid, Parts(Box::new([both, mixed])));
    assert!(v.all_true(all));
    assert!(!v.all_true(some));
}
