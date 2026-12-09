//! W8-09 U3b: an anonymous function that captures is a function of its own
//! whose captures are borrowed parameters after those written (decided 4,
//! the locals of sema as they are, `FnDef::env` of them), and its value a
//! `Closure` of that function and of the read of each local it captures
//! where it is made (decided 3): of an aggregate a place, passed by its
//! address, else a value (E2, `Mode::Borrow.by_address`).

use super::{core, text};
use crate::dump::dump;
use crate::ir::*;

const TAKES: &str = "use std.array\n\npub struct Q {\n  a: [U32; 3],\n  n: U32,\n}\n\n\
fn takeb(f: fn!(U32) -> U32, x: U32) -> U32 {\n  f.(x)\n}\n\n\
fn inc(x: U32) -> U32 {\n  x + 1\n}\n\n";

fn fn_named<'m>(m: &'m Module, name: &str) -> &'m FnDef {
    m.fns.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no `{name}` in\n{}", dump(m)))
}

/// The `Closure`s of the body of `f`, in the order of the walk.
fn closures(f: &FnDef) -> Vec<(FnId, Vec<Expr>)> {
    let mut out = Vec::new();
    crate::walk::walk_block(f.body.as_ref().unwrap(), &mut |e| {
        if let ExprKind::Closure { fn_, caps } = &e.kind {
            out.push((*fn_, caps.clone()));
        }
    });
    out
}

/// The names and modes of the parameters of `f`.
fn params(f: &FnDef) -> Vec<(&str, Mode)> {
    f.params.iter().map(|p| (f.locals[p.local.0 as usize].name.as_str(), p.mode)).collect()
}

/// Decided 4: the parameters written, then one borrowed parameter of each
/// capture, in the order of the first reads, the local of sema itself (of
/// the same number in both functions); `env` counts them. Decided 3, E2:
/// a capture is the read of its local, of its type, by its address when
/// an aggregate (an array, a struct), a scalar by its value.
#[test]
fn the_captures_are_borrowed_parameters_last_and_the_children_of_the_closure() {
    let src = format!(
        "{TAKES}pub fn h(k: U32, w: [U32; 3], q: Q) -> U32 {{\n  takeb(fn(i: U32) -> U32 {{ w[i] + q.n + k + w[0] }}, 1)\n}}\n"
    );
    let m = core(&src);
    let g = fn_named(&m, "t.h.__fn_0");
    let borrow = Mode::Borrow;
    assert_eq!(params(g), [("i", borrow), ("w", borrow), ("q", borrow), ("k", borrow)], "{}", dump(&m));
    assert_eq!(g.env, 3);
    let h = fn_named(&m, "t.h");
    let [(fn_, caps)] = &closures(h)[..] else { panic!("{}", dump(&m)) };
    assert_eq!(m.fn_(*fn_).name, "t.h.__fn_0");
    let read: Vec<(LocalId, bool)> = caps
        .iter()
        .map(|c| match c.kind {
            ExprKind::Local(l) => (l, Mode::Borrow.by_address(&m.tys, c.ty)),
            _ => panic!("a capture not of a local: {c:?}"),
        })
        .collect();
    let (k, w, q) = (h.params[0].local, h.params[1].local, h.params[2].local);
    assert_eq!(read, [(w, true), (q, true), (k, false)]);
    let in_g: Vec<LocalId> = g.params[1..].iter().map(|p| p.local).collect();
    assert_eq!(in_g, [w, q, k], "the locals of sema as they are");
    for (c, p) in caps.iter().zip(&g.params[1..]) {
        assert_eq!(c.ty, p.ty);
    }
}

/// Decided 3: an inner literal that captures what the outer one captures
/// reads it as the outer one's parameter; what the outer one declares or
/// takes, as its local.
#[test]
fn an_inner_closure_captures_the_parameters_of_the_outer_one() {
    let src = format!(
        "{TAKES}pub fn h(k: U32, w: [U32; 3]) -> U32 {{\n  \
takeb(fn(i: U32) -> U32 {{\n    let z: [U32; 3] = [i, i, i]\n    takeb(fn(j: U32) -> U32 {{ w[j] + k + i + z[j] }}, 2)\n  }}, 1)\n}}\n"
    );
    let m = core(&src);
    let outer = fn_named(&m, "t.h.__fn_0");
    let inner = fn_named(&m, "t.h.__fn_0.__fn_1");
    assert_eq!((outer.env, inner.env), (2, 4), "{}", dump(&m));
    let [(fn_, caps)] = &closures(outer)[..] else { panic!("{}", dump(&m)) };
    assert_eq!(m.fn_(*fn_).name, "t.h.__fn_0.__fn_1");
    let names: Vec<&str> = caps
        .iter()
        .map(|c| match c.kind {
            ExprKind::Local(l) => outer.locals[l.0 as usize].name.as_str(),
            _ => panic!("{c:?}"),
        })
        .collect();
    assert_eq!(names, ["w", "k", "i", "z"]);
    let of_outer: Vec<LocalId> = outer.params.iter().map(|p| p.local).collect();
    let roots: Vec<bool> = caps.iter().map(|c| c.place_root().is_some_and(|l| of_outer.contains(&l))).collect();
    assert_eq!(roots, [true, true, true, false], "the params of the outer one, and its `let`");
}

/// H1: a closure made in the body of a `from_fn` expanded in place that
/// captures the destination is a read of the values the `Build` makes from
/// (`paths::built_reads`): it is built in a temporary, then assigned.
#[test]
fn a_closure_in_a_build_that_captures_the_destination_builds_in_a_temporary() {
    let src = format!(
        "{TAKES}pub fn h(xs: [U32; 4]) -> [U32; 4] {{\n  var ys = xs\n  \
ys = array.from_fn(fn(i) {{ takeb(fn(j: U32) -> U32 {{ ys[3 - j] + i }}, i) }})\n  ys\n}}\n"
    );
    let d = text(&src);
    let h = &d[d.find("fn t.h(").unwrap()..];
    let h = &h[..h.find("\n}\n").unwrap()];
    assert!(h.contains("let __t: [U32; 4] = build __i < 4 call {"), "{h}");
    assert!(h.contains("closure t.h.__fn_1 [ys, i]") && h.contains("ys = __t"), "{h}");
}

/// H4 (decided 11): an array declared in an arm that the closure at the
/// arm's end captures, called after the arm, is `hoisted` to the
/// function's level (V-32 checks the root).
#[test]
fn an_array_of_an_arm_that_a_closure_captures_is_hoisted() {
    let src = format!(
        "{TAKES}pub fn h(c: Bool, x: U32) -> U32 {{\n  let k = x + 1\n  takeb(if c {{\n    let a: [U32; 3] = [1, 2, 3]\n    \
let s = x * 2\n    fn(i: U32) -> U32 {{ a[i] + s + k }}\n  }} else {{\n    inc\n  }}, x)\n}}\n"
    );
    let m = core(&src);
    let h = fn_named(&m, "t.h");
    let hoisted: Vec<&str> = h.hoisted.iter().map(|l| h.locals[l.0 as usize].name.as_str()).collect();
    assert_eq!(hoisted, ["a"], "a scalar is captured by its value: {}", dump(&m));
}

/// The arms of a merge of a `fn!` (decided 2): a closure that captures is
/// of the merge's type as it is, a named function converted once; an arm
/// that diverges (`return`, `panic`) is no conversion. The conversions of
/// the arms of an `if` and of a `panic` that U3a removed are not needed.
#[test]
fn the_arms_of_a_merge_of_closures_that_capture_need_no_other_conversion() {
    let src = format!(
        "{TAKES}pub enum M {{\n  Up,\n  Down,\n  Off,\n}}\n\npub fn go(c: Bool, m: M, k: U32) -> U32 {{\n  \
let a = takeb(if c {{ inc }} else {{ fn(v: U32) -> U32 {{ v * k }} }}, 1)\n  \
let b = takeb(match m {{\n    M.Up => fn(v: U32) -> U32 {{ v + k }},\n    M.Down => inc,\n    M.Off => panic(\"off\"),\n  }}, 2)\n  \
let d = takeb({{ fn(v: U32) -> U32 {{ v - k }} }}, 5)\n  \
let e = takeb(if c {{ return 7 }} else {{ fn(v: U32) -> U32 {{ v + k + 1 }} }}, 3)\n  \
let g = takeb(match m {{\n    M.Up => {{ fn(v: U32) -> U32 {{ v + k + 2 }} }},\n    M.Down => {{ return 9 }},\n    \
M.Off => if c {{ inc }} else {{ panic(\"no\") }},\n  }}, 4)\n  a + b + d + e + g\n}}\n"
    );
    let d = text(&src);
    let go = &d[d.find("fn t.go(").unwrap()..];
    let go = &go[..go.find("\n}\n").unwrap()];
    for k in 0..5 {
        assert!(go.contains(&format!("closure t.go.__fn_{k} [k]")), "{k}: {go}");
    }
    assert_eq!(go.matches("as_closure(fn t.inc)").count(), 3, "{go}");
    assert_eq!(go.matches("as_closure").count(), 3, "{go}");
}

/// E2's cost (decided 7): an aggregate captured by a closure given to a
/// `fn!` is passed by its address, no copy of it made (no local of it, no
/// record of `audit --memory`, `Module::moves`).
#[test]
fn an_aggregate_captured_is_not_copied() {
    let src = "pub struct Big {\n  a: [F32; 1024],\n  g: F32,\n}\n\n\
fn apply(f: fn!(U32) -> F32, i: U32) -> F32 {\n  f.(i)\n}\n\n\
pub fn sum(xs: [F32; 1024], b: Big, k: F32) -> F32 {\n  let ys: [F32; 1024] = [k; 1024]\n  \
apply(fn(i: U32) -> F32 { xs[i] + b.a[i] * b.g + ys[i] + k }, 3)\n}\n";
    let m = core(src);
    assert!(m.moves.is_empty(), "{:?}", m.moves);
    let d = dump(&m);
    let want = "fn t.sum(xs: [F32; 1024], b: t.Big, k: F32) -> F32 {\n  let ys: [F32; 1024] = [k; 1024]\n  \
t.apply(closure t.sum.__fn_0 [xs, b, ys, k], 3:U32)\n}\n";
    assert!(d.contains(want), "{d}");
}
