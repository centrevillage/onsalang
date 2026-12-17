//! Unit tests of the table of types: the depth and the size of §4.4, and
//! the rate types (S-120).

use crate::tests::check;
use crate::ty::{BuiltinTy, FloatKind, Ty};

/// The depth and the size of §4.4 (S-264), held once per type: a chain of
/// pairs doubles its size each step without being expanded.
#[test]
fn types_hold_their_depth_and_size() {
    let mut a = check("pub fn f() {}\n");
    let t = &mut a.types;
    let f32 = t.float(FloatKind::F32);
    assert_eq!((t.depth(f32), t.size(f32)), (0, 1));
    let mut pair = f32;
    for k in 1..=11 {
        pair = t.intern(Ty::Tuple(vec![pair, pair]));
        assert_eq!((t.depth(pair), t.size(pair)), (k, (1 << (k + 1)) - 1));
    }
    assert!(!t.over_limit(pair));
    let over = t.intern(Ty::Tuple(vec![pair, pair]));
    assert!(t.over_limit(over));
    assert_eq!(t.size(over), crate::ty::TYPE_SIZE_LIMIT + 1, "held at the limit + 1");
    let arr = t.array(f32, 4);
    assert_eq!((t.depth(arr), t.size(arr)), (1, 3));
    let mut deep = f32;
    for _ in 0..crate::ty::TYPE_DEPTH_LIMIT {
        deep = t.builtin(BuiltinTy::Span, vec![deep]);
    }
    assert!(!t.over_limit(deep));
    let deeper = t.builtin(BuiltinTy::Span, vec![deep]);
    assert!(t.over_limit(deeper) && t.depth(deeper) == crate::ty::TYPE_DEPTH_LIMIT + 1);
    let err = t.error();
    let with_err = t.intern(Ty::Tuple(vec![deeper, err]));
    assert!(t.has_error(with_err) && !t.has_error(deeper));
}

/// The measure of a type with variables (§4.4, S-264, S-849): an unbound
/// variable is a name, a bound one its type; a shared part with a variable
/// is walked once, and the walk stops below the depth limit.
#[test]
fn a_measure_follows_the_bound_variables() {
    use crate::infer::{Cause, Infer, LitKind, Walk};
    let walk = || Walk::default();
    use crate::ty::{TYPE_DEPTH_LIMIT, TYPE_SIZE_LIMIT};
    let mut a = check("pub fn f() {}\n");
    let (t, mut inf) = (&mut a.types, Infer::default());
    let f32 = t.float(FloatKind::F32);
    let (v, lit) = (inf.fresh(t, None), inf.fresh(t, Some(LitKind::Int)));
    assert!(t.holds_infer_var(v) && !t.holds_infer_var(f32));
    let pair = t.intern(Ty::Tuple(vec![v, lit]));
    let m = inf.measure(t, pair, &mut walk());
    assert!((m.measure.depth, m.measure.size, m.waits, m.error) == (1, 3, true, false));
    let cause = Cause::At { span: onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0), why: None };
    // A length waits like a const argument, but its failed binding
    // leaves a hole in the array and does not hide a size error.
    let len = inf.fresh(t, None);
    let array = t.intern(Ty::Array(f32, len));
    let before = inf.measure(t, array, &mut walk());
    assert!(before.waits && !before.error);
    let err = t.error();
    inf.unify(t, len, err, &cause).unwrap();
    let after = inf.measure(t, array, &mut walk());
    assert!(!after.waits && !after.error);
    assert_eq!(before.measure, after.measure);
    let resolved = inf.resolve(t, array);
    assert_eq!(resolved, array);
    assert!(!t.has_error(resolved));
    assert_eq!(t.display_vars(resolved, &|_| unreachable!(), &|_| unreachable!(), &|_| "_".into()), "[F32; _]");
    let param = t.intern(Ty::Param(0));
    let field = t.intern(Ty::Array(f32, param));
    assert_eq!(t.subst(field, &[err]), field);
    let mut wide = array;
    for _ in 0..11 {
        wide = t.intern(Ty::Tuple(vec![wide, wide]));
    }
    let m = inf.measure(t, wide, &mut walk());
    assert!(m.measure.over_limit() && !m.error);
    // Doubled 11 times over `v`: 2^12 - 1 parts with `v` a name, walked once each.
    let mut dbl = v;
    for _ in 0..11 {
        dbl = t.intern(Ty::Tuple(vec![dbl, dbl]));
    }
    assert!(!inf.measure(t, dbl, &mut walk()).measure.over_limit());
    inf.unify(t, v, pair, &cause).unwrap_err();
    inf.unify(t, v, f32, &cause).unwrap();
    let m = inf.measure(t, dbl, &mut walk());
    assert!(!m.waits && m.measure.size == (1 << 12) - 1);
    // A variable bound to a pair doubles each leaf: over the size limit.
    let w = inf.fresh(t, None);
    let mut big = w;
    for _ in 0..11 {
        big = t.intern(Ty::Tuple(vec![big, big]));
    }
    let wide = t.intern(Ty::Tuple(vec![f32, f32]));
    inf.unify(t, w, wide, &cause).unwrap();
    assert_eq!(inf.measure(t, big, &mut walk()).measure.size, TYPE_SIZE_LIMIT + 1);
    // A chain of variables deeper than the limit is cut at the limit.
    let (mut deep, mut chain) = (inf.fresh(t, None), Vec::new());
    for _ in 0..TYPE_DEPTH_LIMIT + 10 {
        let x = inf.fresh(t, None);
        let up = t.builtin(BuiltinTy::Span, vec![deep]);
        inf.unify(t, x, up, &cause).unwrap();
        (deep, chain) = (x, [chain, vec![x]].concat());
    }
    let shared = &mut walk();
    let m = inf.measure(t, deep, shared);
    assert_eq!(u32::from(m.measure.depth), TYPE_DEPTH_LIMIT + 1);
    // What the cut walk kept is measured whole: a part within the limit is read right after it.
    let m = inf.measure(t, chain[5], shared);
    assert!(m.waits && m.measure.depth == 6 && !m.measure.over_limit());
    let err = t.error();
    let with_err = t.intern(Ty::Tuple(vec![deep, err]));
    assert!(inf.measure(t, with_err, &mut walk()).error);
}

/// `ClockName::of_type_name` pairs `ClockName::ALL` with `RATE_TYPES` by
/// position (S-120): the two lists have one length, and each rate type names
/// the clock of its place (`Init` `init`, `Ctl` `block`, `Sig` `sample`).
#[test]
fn the_rate_types_are_the_clocks_in_their_order() {
    use crate::clock::ClockName;
    use onsa_syntax::foreign::RATE_TYPES;
    assert_eq!(ClockName::ALL.len(), RATE_TYPES.len());
    let pairs = [("Init", "init"), ("Ctl", "block"), ("Sig", "sample")];
    for ((clock, name), (ty, written)) in ClockName::ALL.into_iter().zip(RATE_TYPES).zip(pairs) {
        assert_eq!((name, clock.name()), (ty, written));
        assert_eq!(ClockName::of_type_name(name), Some(clock));
    }
}

/// S-1029: the mark of `fn!(…)` is part of a function type, `may_capture`:
/// written, it is lowered; `fn` and `fn!` of one shape are two types; the
/// display writes it after `rt`; the substitution, the replacement, the
/// resolution of variables keep it, and the join of `fn` and `fn!` is `fn!`.
#[test]
fn the_mark_of_a_function_that_may_capture_is_part_of_its_type() {
    use crate::infer::{Cause, Infer};
    use crate::ty::FnTy;
    let src = "pub fn f(a: fn!(U32) -> U32, b: fn(U32) -> U32, c: fn!(U32) -> U32, d: rt fn!(move U32)) {}\n";
    let mut a = check(src);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let params: Vec<_> = a.def(crate::tests::def(&a, "f")).as_fn().unwrap().params.iter().map(|p| p.ty).collect();
    let t = &mut a.types;
    let show = |t: &crate::ty::Types, id| t.display(id, &|_| String::new(), &|_| String::new());
    assert!(params[0] != params[1] && params[0] == params[2], "fn and fn! differ, fn! and fn! are one");
    let shown: Vec<String> = params.iter().map(|&p| show(t, p)).collect();
    assert_eq!(shown, ["fn!(U32) -> U32", "fn(U32) -> U32", "fn!(U32) -> U32", "rt fn!(move U32)"]);
    let marked = |t: &crate::ty::Types, id| matches!(t.get(id), Ty::Fn(f) if f.may_capture);
    let (bang, plain) = (params[0], params[1]);
    // Over a parameter: `fn!(T) -> T` with `T := fn(U32) -> U32`.
    let p0 = t.intern(Ty::Param(0));
    let Ty::Fn(f) = t.get(bang).clone() else { unreachable!() };
    let generic = t.intern(Ty::Fn(FnTy { params: vec![(f.params[0].0, p0)], ret: p0, ..f }));
    let substituted = t.subst(generic, &[plain]);
    assert!(marked(t, substituted) && show(t, substituted) == "fn!(fn(U32) -> U32) -> fn(U32) -> U32");
    let replaced = t.replace(generic, p0, plain);
    assert_eq!(replaced, substituted);
    let mut inf = Infer::default();
    let v = inf.fresh(t, None);
    let Ty::Fn(f) = t.get(bang).clone() else { unreachable!() };
    let open = t.intern(Ty::Fn(FnTy { params: vec![(f.params[0].0, v)], ..f }));
    let cause = Cause::At { span: onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0), why: None };
    let u32_ = match t.get(plain) {
        Ty::Fn(g) => g.ret,
        _ => unreachable!(),
    };
    inf.unify(t, v, u32_, &cause).unwrap();
    assert_eq!(inf.resolve(t, open), bang);
    for (x, y) in [(plain, bang), (bang, plain), (bang, bang)] {
        assert_eq!(inf.join(t, x, y), bang, "the join of a fn! is fn!");
    }
    assert_eq!(inf.join(t, plain, plain), plain);
}
