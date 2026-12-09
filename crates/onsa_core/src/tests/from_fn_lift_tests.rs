//! W8-09 U4 (N1): `array.from_fn` of an anonymous function written in it
//! expands its body in the `Build` of the `call` (R-363), but one that an
//! exit of its body leaves (a `?` or a `return` of its own, S-192), which
//! is a function of its own (`env` 0) the body calls of the index and of
//! its captures. Another function value is evaluated once before the
//! `Build` and called through; a function item is called by name.

use super::{core, text};
use crate::dump::dump;
use crate::ir::*;

const HEAD: &str = "use std.array\n\nfn half(n: U32) -> Option[U32] {\n  if n < 100 {\n    Some(n / 2)\n  } else {\n    None\n  }\n}\n\n\
fn inc(x: U32) -> U32 {\n  x + 1\n}\n\nfn opt(o: Option[U32]) -> U32 {\n  match o {\n    Some(v) => v,\n    None => 0,\n  }\n}\n\n";

fn fn_named<'m>(m: &'m Module, name: &str) -> &'m FnDef {
    m.fns.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no `{name}` in\n{}", dump(m)))
}

/// The `Build`s of the body of `f`, in the order of the walk: whether of a
/// `call`, and the value of the body.
fn builds(f: &FnDef) -> Vec<(bool, Expr)> {
    let mut out = Vec::new();
    crate::walk::walk_block(f.body.as_ref().unwrap(), &mut |e| {
        if let ExprKind::Build { call, body, .. } = &e.kind {
            out.push((*call, *body.value.clone().unwrap()));
        }
    });
    out
}

/// The names of the functions made of anonymous functions, sorted.
fn made(m: &Module) -> Vec<&str> {
    let mut names: Vec<&str> = m.fns.iter().map(|f| f.name.as_str()).filter(|n| n.contains(".__fn_")).collect();
    names.sort();
    names
}

/// N1: no exit, expanded in the `Build` of the `call`; a `return` or a `?`
/// of its own, a function called. The exits of an anonymous function in it
/// (`.(`, or another `from_fn`) are not its own; a `return` of the
/// function around it is not either.
#[test]
fn an_exit_of_its_own_makes_the_anonymous_function_a_function() {
    let src = format!(
        "{HEAD}pub fn plain(k: U32) -> [U32; 2] {{\n  array.from_fn(fn(i: U32) -> U32 {{ i + k }})\n}}\n\n\
pub fn ret() -> [U32; 2] {{\n  array.from_fn(fn(i: U32) -> U32 {{\n    if i == 1 {{\n      return 5\n    }}\n    i\n  }})\n}}\n\n\
pub fn try_() -> [Option[U32]; 2] {{\n  array.from_fn(fn(i: U32) -> Option[U32] {{\n    let h = half(i)?\n    Some(h)\n  }})\n}}\n\n\
pub fn inner(k: U32) -> [U32; 2] {{\n  array.from_fn(fn(i: U32) -> U32 {{\n    let ys: [Option[U32]; 2] = array.from_fn(fn(j: U32) -> Option[U32] {{\n      \
let h = half(j + k)?\n      Some(h)\n    }})\n    let h = fn(j: U32) -> U32 {{\n      if j > 3 {{\n        return 0\n      }}\n      j\n    }}\n    \
h.(i) + i + opt(ys[0])\n  }})\n}}\n\n\
pub fn outer(c: Bool) -> [U32; 2] {{\n  if c {{\n    return [0, 0]\n  }}\n  array.from_fn(fn(i: U32) -> U32 {{ i }})\n}}\n"
    );
    let m = core(&src);
    let call_of = |e: &Expr| match &e.kind {
        ExprKind::Call { callee: Callee::Fn(g), .. } => m.fn_(*g).name.clone(),
        k => format!("{k:?}"),
    };
    for name in ["t.plain", "t.outer"] {
        let b = builds(fn_named(&m, name));
        assert!(matches!(&b[..], [(true, _)]), "{name}: {}", dump(&m));
    }
    for (name, g) in [("t.ret", "t.ret.__fn_0"), ("t.try_", "t.try_.__fn_0")] {
        let [(false, v)] = &builds(fn_named(&m, name))[..] else { panic!("{name}: {}", dump(&m)) };
        assert_eq!(call_of(v), g, "{}", dump(&m));
        assert_eq!(fn_named(&m, g).env, 0);
    }
    // The outer one of `inner` is expanded (its `__fn_0` is not made); the
    // inner `from_fn` in it lifted, the one called by `.(` a function.
    let b = builds(fn_named(&m, "t.inner"));
    let [(true, _), (false, v)] = &b[..] else { panic!("{}", dump(&m)) };
    assert_eq!(call_of(v), "t.inner.__fn_1", "{}", dump(&m));
    assert_eq!(made(&m), ["t.inner.__fn_1", "t.inner.__fn_2", "t.ret.__fn_0", "t.try_.__fn_0"], "{}", dump(&m));
}

/// The function lifted takes the index and then its captures, borrowed, in
/// the order of their first reads (decided 4), an aggregate by its address
/// (E2); the body of the `Build` calls it of `__i` and of the reads of the
/// captures, by their numbers of sema; its `env` is 0 (called by name).
#[test]
fn the_lifted_function_takes_the_index_and_its_captures() {
    let src = format!(
        "{HEAD}pub fn f(k: U32, w: [U32; 3]) -> [U32; 3] {{\n  array.from_fn(fn(i: U32) -> U32 {{\n    if i == k {{\n      return 7\n    }}\n    \
w[i] + k\n  }})\n}}\n"
    );
    let m = core(&src);
    let g = fn_named(&m, "t.f.__fn_0");
    let params: Vec<(&str, Mode)> =
        g.params.iter().map(|p| (g.locals[p.local.0 as usize].name.as_str(), p.mode)).collect();
    assert_eq!(params, [("i", Mode::Borrow), ("k", Mode::Borrow), ("w", Mode::Borrow)], "{}", dump(&m));
    assert_eq!(g.env, 0);
    let f = fn_named(&m, "t.f");
    let [(false, v)] = &builds(f)[..] else { panic!("{}", dump(&m)) };
    let ExprKind::Call { args, .. } = &v.kind else { panic!("{v:?}") };
    let got: Vec<(&str, Mode)> = args
        .iter()
        .map(|a| match a.expr.kind {
            ExprKind::Local(l) => (f.locals[l.0 as usize].name.as_str(), a.mode),
            _ => panic!("an argument not of a local: {a:?}"),
        })
        .collect();
    assert_eq!(got, [("__i", Mode::Borrow), ("k", Mode::Borrow), ("w", Mode::Borrow)], "{}", dump(&m));
    assert!(text(&src).contains("t.f.__fn_0(__i, k, w)"));
}

/// A function value that is not a literal: a parameter or a local is
/// called through as it is; another expression (a call) is named once
/// before the `Build` (`__f`), not evaluated of each element (the F6 of
/// stage B); a function item is called by its name, as before. None is of
/// a `call`: the call of each element is the frame (R-363).
#[test]
fn a_function_value_is_evaluated_once_and_called_through() {
    let src = format!(
        "{HEAD}fn pick(inout log: U32) -> fn(U32) -> U32 {{\n  log = log + 1\n  inc\n}}\n\n\
pub fn param(h: fn!(U32) -> U32) -> [U32; 2] {{\n  array.from_fn(h)\n}}\n\n\
pub fn called(inout log: U32) -> [U32; 4] {{\n  array.from_fn(pick(inout log))\n}}\n\n\
pub fn named() -> [U32; 2] {{\n  array.from_fn(inc)\n}}\n"
    );
    let m = core(&src);
    let d = dump(&m);
    let value_of = |name: &str| {
        let [(false, v)] = &builds(fn_named(&m, name))[..] else { panic!("{name}: {d}") };
        v.clone()
    };
    let local = |name: &str, e: &Expr| match &e.kind {
        ExprKind::Call { callee: Callee::Value(x), args } if args.len() == 1 => match x.kind {
            ExprKind::Local(l) => fn_named(&m, name).locals[l.0 as usize].name.clone(),
            _ => panic!("{x:?}"),
        },
        k => panic!("{k:?}"),
    };
    assert_eq!(local("t.param", &value_of("t.param")), "h", "{d}");
    assert_eq!(local("t.called", &value_of("t.called")), "__f", "{d}");
    let called = &d[d.find("fn t.called(").unwrap()..];
    let (let_f, build) = (called.find("let __f").unwrap(), called.find("build __i").unwrap());
    assert!(let_f < build && called[..let_f].matches("t.pick(").count() == 0, "{called}");
    assert_eq!(called[..called.find("\n}\n").unwrap()].matches("t.pick(").count(), 1, "{called}");
    assert!(matches!(value_of("t.named").kind, ExprKind::Call { callee: Callee::Fn(_), .. }), "{d}");
}

/// A `_` parameter of the function lifted: bound to no name, its exits and
/// its end leave nothing undropped (the type of `from_fn` takes no `move`).
#[test]
fn a_lifted_function_of_a_wild_parameter_exits() {
    let src = format!(
        "{HEAD}pub fn f(k: U32) -> [U32; 3] {{\n  array.from_fn(fn(_: U32) -> U32 {{\n    if k > 1 {{\n      return k\n    }}\n    5\n  }})\n}}\n"
    );
    let m = core(&src);
    let g = fn_named(&m, "t.f.__fn_0");
    assert_eq!((g.params.len(), g.env), (2, 0), "{}", dump(&m));
    assert!(text(&src).contains("t.f.__fn_0(__i, k)"));
}

/// The parentheses around the argument mean nothing (§0.5.1): the form is
/// read through them, so an anonymous function in them is expanded or
/// lifted and a function item called by name, as without them. A block
/// around it is a value (not a parenthesis): called through, as before.
#[test]
fn the_form_is_read_through_parentheses() {
    let src = format!(
        "{HEAD}pub fn plain(k: U32) -> [U32; 2] {{\n  array.from_fn(((fn(i: U32) -> U32 {{ i + k }})))\n}}\n\n\
pub fn ret(k: U32) -> [U32; 2] {{\n  array.from_fn((fn(i: U32) -> U32 {{\n    if i == 1 {{\n      return k\n    }}\n    i\n  }}))\n}}\n\n\
pub fn named() -> [U32; 2] {{\n  array.from_fn((inc))\n}}\n\n\
pub fn block(k: U32) -> [U32; 2] {{\n  array.from_fn({{\n    fn(i: U32) -> U32 {{\n      if i == 1 {{\n        return k\n      }}\n      i\n    }}\n  }})\n}}\n"
    );
    let m = core(&src);
    let d = dump(&m);
    assert!(matches!(&builds(fn_named(&m, "t.plain"))[..], [(true, _)]), "{d}");
    let callee = |name: &str| {
        let [(false, v)] = &builds(fn_named(&m, name))[..] else { panic!("{name}: {d}") };
        match &v.kind {
            ExprKind::Call { callee: Callee::Fn(g), .. } => Some(m.fn_(*g).name.clone()),
            ExprKind::Call { callee: Callee::Value(_), .. } => None,
            k => panic!("{name}: {k:?}"),
        }
    };
    assert_eq!(callee("t.ret").as_deref(), Some("t.ret.__fn_0"), "{d}");
    assert_eq!(fn_named(&m, "t.ret.__fn_0").env, 0, "{d}");
    assert_eq!(callee("t.named").as_deref(), Some("t.inc"), "{d}");
    assert_eq!(callee("t.block"), None, "{d}");
}
