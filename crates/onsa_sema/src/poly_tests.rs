//! S-1303, §4.5. The spelling tests read sums of products, independently of the printer.
use crate::infer::{Cause, Infer, Walk};
use crate::poly::{Over, Poly};
use crate::{Ty, TyId, Types};

fn read(t: &Types, s: &str) -> Result<Poly, Over> {
    s.split(" + ").try_fold(Poly::constant(0), |sum, term| {
        let term = term.split(" * ").try_fold(Poly::constant(1), |prod, x| {
            let p = match x {
                "N" => Poly::of(t, TyId(1))?,
                "M" => Poly::of(t, TyId(0))?,
                "K" => Poly::of(t, TyId(2))?,
                _ => Poly::constant(x.parse().unwrap()),
            };
            prod.mul(t, &p)
        })?;
        sum.add(t, &term)
    })
}

fn types() -> Types {
    let mut t = Types::default();
    for i in [1, 0, 2] {
        t.intern(Ty::Param(i));
    }
    t
}

#[test]
fn normal_form() {
    let mut t = types();
    for (input, expected) in [
        ("N + N", "N * 2"),
        ("2 * N", "N * 2"),
        ("1 + M * N", "N * M + 1"),
        ("M + N + M * M + K * N + N * M", "N * M + N * K + M * M + N + M"),
    ] {
        let id = t.poly(read(&t, input));
        let shown = t.display(id, &|_| unreachable!(), &|i| ["N", "M", "K"][i as usize].into());
        assert_eq!(shown, expected);
        assert_eq!(id, t.poly(read(&t, &shown)));
    }
    let p = read(&t, "N + 1").unwrap();
    let square = t.poly(p.mul(&t, &p));
    assert_eq!(square, t.poly(read(&t, "N * N + N * 2 + 1")));
    assert_eq!(t.poly(read(&t, "N * 0")), t.intern(Ty::ConstVal(0)));
    assert_eq!(t.poly(read(&t, "N * 1")), TyId(1));
    assert!(!p.may_be_zero());
    let twice = read(&t, "N * 2").unwrap();
    assert!(twice.may_be_zero());
    assert_eq!(twice.value(|_| Some(1 << 31)), Err(Over::Value));
    assert_eq!(p.cancel(twice), (Poly::constant(1), read(&t, "N").unwrap()));
}

#[test]
fn bounds() {
    let t = types();
    let p = |s| read(&t, s);
    assert_eq!(p("N * M * 2 + N * 3 + M + 1").unwrap().size(), 7);
    let n = p("N + 1").unwrap();
    let sq = n.mul(&t, &n).unwrap();
    let fourth = sq.mul(&t, &sq).unwrap();
    assert_eq!(fourth.mul(&t, &fourth).unwrap().size(), 44);
    let power = |k| vec!["N"; k].join(" * ");
    assert_eq!(read(&t, &power(64)).unwrap().size(), 64);
    assert_eq!(read(&t, &power(65)), Err(Over::Size));
    let big = read(&t, &format!("{} * 4294967295", power(63))).unwrap();
    assert_eq!(big.mul(&t, &p("N * 2").unwrap()), Err(Over::Size));
    assert!(p("N * 4294967295").is_ok());
    for s in ["N * 65536 * 65536", "N + 4294967295 + 1", "4294967295 + 1 + N", "4294967295 * 2 * N * 0"] {
        assert_eq!(p(s), Err(Over::Value));
    }
    assert_eq!(p("N * 0 * 4294967295 * 2"), Ok(Poly::constant(0)));
}

#[test]
fn zero_in_any_order() {
    for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        let mut t = types();
        let mut inf = Infer::default();
        let vars = [(); 3].map(|_| inf.fresh(&mut t, None));
        let p = read(&t, "N * M * K").unwrap();
        assert_eq!(p.value(|x| Some(if x == TyId(2) { 0 } else { 65536 })), Ok(Some(0)));
        let id = t.poly(Ok(p));
        let big = t.intern(Ty::ConstVal(65536));
        let zero = t.intern(Ty::ConstVal(0));
        let values = [big, big, zero];
        let env = crate::ty::Env { args: &values, outer: None, key: None };
        assert_eq!(t.value_in(id, Some(&env)), Some(0));
        assert_eq!(t.subst(id, &values), zero);
        let open = t.subst(id, &vars);
        assert_eq!((t.depth(open), t.size(open)), (0, 1));
        let mut partial = vars;
        for i in order {
            partial[i] = values[i];
            inf.unify(&mut t, vars[i], values[i], &Cause::Default).unwrap();
            let mut remaining = Vec::new();
            inf.open_vars(&t, open, &mut remaining);
            let m = inf.measure(&t, open, &mut Walk::default());
            assert_eq!(m.waits, !remaining.is_empty());
            assert_eq!(m.over, None);
            let resolved = inf.resolve(&mut t, open);
            if partial == [big, big, vars[2]] {
                assert_eq!(resolved, open);
                assert_eq!(t.subst(id, &partial), id);
            }
        }
        assert_eq!(inf.resolve(&mut t, open), zero);
    }
}

#[test]
fn overflow_of_a_planar_view() {
    use crate::tests::{analyze, codes, def, pkg};
    let src = "fn take[const N: U32](a: [Span[F32]; N]) {}\nfn f(x: [[F32; 1]; 2]) { take::[2](x) }\n";
    let pkg = pkg(&[("main", src)]);
    let mut a = analyze(&pkg);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    // Supply N * U32::MAX in the signature while its source form is still closed.
    let d = def(&a, "take");
    let crate::def::DefKind::Fn(f) = &mut a.defs[d.0 as usize].kind else { unreachable!() };
    let t = &mut a.types;
    let Ty::Array(elem, n) = *t.get(f.params[0].ty) else { unreachable!() };
    let len = t.poly(Poly::of(t, n).unwrap().mul(t, &Poly::constant(u32::MAX)));
    f.params[0].ty = t.intern(Ty::Array(elem, len));
    let two = t.intern(Ty::ConstVal(2));
    let over = t.subst(len, &[two]);
    assert!(!t.has_error(over));
    let mut inf = Infer::default();
    assert_eq!(inf.unify(t, over, over, &Cause::Default), Err(crate::infer::Mismatch::Over(Over::Value)));
    crate::body::check_all(&pkg, &mut a);
    assert_eq!(codes(&a), [onsa_diag::Code::E0419]);
}

#[test]
fn open_atoms() {
    let mut t = types();
    let mut inf = Infer::default();
    let x = inf.fresh(&mut t, None);
    let id = t.poly(read(&t, "N * M + K"));
    let p = t.subst(id, &[x, TyId(1), TyId(0)]);
    let shown = t.display_vars(p, &|_| unreachable!(), &|i| ["N", "M"][i as usize].into(), &|_| "_".into());
    assert_eq!(shown, "N * _ + M");
    let err = t.error();
    inf.unify(&mut t, p, err, &Cause::Default).unwrap();
    assert!(inf.measure(&t, p, &mut Walk::default()).error);
    assert_eq!(inf.resolve(&mut t, p), err);
    assert_eq!(inf.decided_by(&t, p), Some(Cause::Default));
}
