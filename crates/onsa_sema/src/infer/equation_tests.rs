//! §4.5, §4.2 (S-1303). N, M, K are fresh, P is an enclosing parameter.
use super::*;
use crate::poly::{Over, Poly};
use crate::tests::{analyze, codes, def, pkg};

fn fresh() -> (Types, Infer) {
    let (mut t, mut i) = (Types::default(), Infer::default());
    for _ in 0..3 {
        i.fresh(&mut t, None);
    }
    t.intern(Ty::Param(0));
    (t, i)
}

fn term(t: &mut Types, s: &str) -> TyId {
    if s == "err" {
        return t.error();
    }
    let mut sum = Poly::constant(0);
    for product in s.split('+') {
        let mut p = Poly::constant(1);
        for x in product.split('*') {
            let atom = match "NMKP".find(x) {
                Some(k) => Poly::of(t, TyId(k as u32)).unwrap(),
                None => Poly::constant(x.parse().unwrap()),
            };
            p = p.mul(t, &atom).unwrap();
        }
        sum = sum.add(t, &p).unwrap();
    }
    t.poly(Ok(sum))
}

#[test]
fn equations() {
    for (steps, want) in [
        ("M=N M=N+1", "reject"),
        ("N=N+1", "reject"),
        ("M=N M=N*2", "0"),
        ("M=N*2 M=N", "0"),
        ("M=N+1 M=5", "4"),
        ("M=N+1 M=0", "later"),
        ("N*M=6 M=2", "3"),
        ("N*M=6 M=2 N=4", "reject"),
        ("N*M=6 M=4", "later"),
        ("N+M=8 M=3", "5"),
        ("N+M=8 N=3 M=4", "reject"),
        ("N+M=8 N+M*2=13", "wait"),
        ("N+M=8 M=err", "err"),
        ("N*P=P*2", "wait"),
        ("N+M=M+3", "3"),
        ("N*2=P*2", "P"),
        ("N+1=P", "reject"),
        ("N*N=9", "wait"),
        ("N*N=9 N=3", "3"),
        ("N*2=8", "4"),
        ("N*2=3", "reject"),
        ("N*N=1 N=65536", "over"),
        ("N*N*N*N*N*N*N*N*N=1 N=P*P*P*P*P*P*P*P", "size"),
    ] {
        let (mut t, mut i) = fresh();
        let mut result = Ok(());
        for step in steps.split(' ') {
            assert_eq!(result, Ok(()), "{steps}");
            let (a, b) = step.split_once('=').unwrap();
            let (x, y) = (term(&mut t, a), term(&mut t, b));
            result = i.unify(&mut t, x, y, &Cause::Default);
        }
        let n = TyId(0);
        match want {
            "reject" => assert_eq!(result, Err(Mismatch::Types), "{steps}"),
            "later" => assert!(matches!(result, Err(Mismatch::Length(..))), "{steps}"),
            "size" => assert_eq!(result, Err(Mismatch::Over(Over::Size))),
            "over" => assert_eq!(result, Err(Mismatch::Over(Over::Value))),
            _ => {
                assert_eq!(result, Ok(()), "{steps}");
                assert_eq!(i.pending(&t, n).is_some(), want == "wait", "{steps}");
                assert_eq!(i.resolve(&mut t, n), term(&mut t, if want == "wait" { "N" } else { want }), "{steps}");
            }
        }
        assert!(i.equations.ready.is_empty());
    }
}

#[test]
fn zero_product() {
    for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        let (mut t, mut i) = fresh();
        let [p, z, big] = ["N*M*K", "0", "65536"].map(|x| term(&mut t, x));
        i.unify(&mut t, p, z, &Cause::Default).unwrap();
        for k in order {
            i.unify(&mut t, TyId(k), if k == 2 { z } else { big }, &Cause::Default).unwrap();
        }
        assert_eq!(i.resolve(&mut t, p), z);
        assert!(i.equations.items.iter().all(Option::is_none));
    }
}

#[test]
fn trial_and_failed_unification() {
    let (mut t, mut i) = fresh();
    let [p, n, m, a, b, eight, twice, ten] = ["N+M", "N", "M", "3", "5", "8", "N*2", "10"].map(|x| term(&mut t, x));
    i.unify(&mut t, p, eight, &Cause::Default).unwrap();
    let kept = i.clone();
    let lhs = t.intern(Ty::Tuple(vec![n, a]));
    let rhs = t.intern(Ty::Tuple(vec![a, b]));
    assert_eq!(i.unify(&mut t, lhs, rhs, &Cause::Default), Err(Mismatch::Types));
    assert!(i.equations.ready.is_empty());
    assert_eq!(i.shallow(&t, m), b);
    i = kept;
    assert!(i.pending(&t, n).is_some());
    let mut fun = |ret| {
        t.intern(Ty::Fn(FnTy { params: vec![], ret, rt: false, may_capture: false, effects: Default::default() }))
    };
    let pair = (fun(twice), fun(ten));
    assert_eq!(i.fits(&mut t, pair, Fit::Join, &Cause::Default), Ok(true));
    assert_eq!(i.shallow(&t, m), a);
}

#[test]
fn literal_capacity() {
    use onsa_diag::Code::{E0401, E0408};
    // Install N * 2 or N + 4 in the checked signature until source syntax opens.
    for (first, second, changed, expected) in [
        ("x", "\"ab\"", 0, None),
        ("\"ab\"", "x", 1, Some(E0401)),
        ("\"abc\"", "x", 0, Some(E0401)),
        ("x", "\"abcdefghijklmnopq\"", 1, Some(E0408)),
        ("y", "\"ab\"", 1, Some(E0401)),
    ] {
        let src = format!(
            "use std.text.FixedStr\nfn take[const N: U32](a: FixedStr[N], b: FixedStr[N]) {{}}\n\
            fn f[const P: U32](x: FixedStr[8], y: FixedStr[P]) {{ take({first}, {second}) }}\n"
        );
        let pkg = pkg(&[("main", &src)]);
        let mut a = analyze(&pkg);
        a.diagnostics.clear();
        let d = def(&a, "take");
        let crate::DefKind::Fn(f) = &mut a.defs[d.0 as usize].kind else { unreachable!() };
        let t = &mut a.types;
        let ty = &mut f.params[changed].ty;
        let Ty::Named(id, args) = t.get(*ty).clone() else { unreachable!() };
        let p = Poly::of(t, args[0]).unwrap();
        let len = t.poly(if first == "y" { p.add(t, &Poly::constant(4)) } else { p.mul(t, &Poly::constant(2)) });
        *ty = t.intern(Ty::Named(id, vec![len]));
        crate::body::check_all(&pkg, &mut a);
        assert_eq!(codes(&a), expected.into_iter().collect::<Vec<_>>(), "{src}");
    }
}

#[test]
fn deferred_diagnostic() {
    use onsa_diag::Code::{E0401, E0406};
    for (param, arg, code) in [("", "", E0406), (", b: [U32; N]", ", y", E0401)] {
        let src = format!(
            "fn sq[const N: U32](a: [U32; N]{param}) {{}}\n\
            fn f(x: [U32; 9], y: [U32; 2]) {{ sq(x{arg}) }}\n"
        );
        let pkg = pkg(&[("main", &src)]);
        let mut a = analyze(&pkg);
        a.diagnostics.clear();
        let d = def(&a, "sq");
        let crate::DefKind::Fn(f) = &mut a.defs[d.0 as usize].kind else { unreachable!() };
        let t = &mut a.types;
        let Ty::Array(el, n) = *t.get(f.params[0].ty) else { unreachable!() };
        let p = Poly::of(t, n).unwrap();
        let len = t.poly(p.mul(t, &p));
        f.params[0].ty = t.intern(Ty::Array(el, len));
        crate::body::check_all(&pkg, &mut a);
        assert_eq!(codes(&a), [code]);
        let d = &a.diagnostics[0];
        assert_eq!(d.notes[0].span.unwrap().text_in(&src), "x");
        if code == E0401 {
            assert_eq!(d.span.text_in(&src), "y");
            assert!(d.message.contains("`4`") && d.message.contains("`9`"));
        } else {
            assert!(d.notes[0].message.contains("_ * _") && d.notes[1].message.contains("::["));
        }
    }
}
