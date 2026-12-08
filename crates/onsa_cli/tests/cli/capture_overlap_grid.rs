//! The variables an anonymous function captures, in an argument or in the callee of a call (spec §5.2, the last
//! sentence of its overlap rules; S-1305; W8-22): each counts, whole, as a borrowed argument of that call, so an
//! `inout` of it or a change of it in another argument is E0702 whatever the order. The grid moved here from a
//! script of the break side (`c10.py` of W8-22/b): an anonymous function at 9 positions in an argument (plain, a
//! tail of an `if`, of a `match`, of a block, in parentheses, one inside another, on more lines, a tail in a
//! nested block) against 6 ways to write the variable (an `inout`, a nested `inout`, an assignment in a block, a
//! call in an `if` condition, the right of `&&`, a `!` method), before or after it (108, of which a fixed seed
//! takes 16), and at 6 positions in the callee against 4 ways (all 24); with the forms of other contexts (a
//! statement, a loop head, a condition, a receiver, an associated function, an index, a body with a guard, a
//! `while`, an `assert` or a `par`), and forms that pass. The check runs once on one package of all the
//! functions, in this process, with no file written (`check_input`, X-16).
//!
//! The expected value comes from §5.2: one E0702 in a function where the variable captured is written in the
//! same call, none where it is only read or not written in that call. Every function is otherwise valid.

use crate::test_support;

use test_support::sweep::*;

const PRE: &str = "pub struct S { a: [F32; 4], b: [F32; 4] }
pub struct Bx { v: [F32; 4], w: [F32; 4] }
impl Bx {
  pub fn upd(inout self, f: fn!(U32) -> F32) -> F32 {
    self.v[0] = 9.0
    f.(0)
  }
  pub fn get(self, f: fn!(U32) -> F32) -> F32 { f.(0) }
  pub fn helper(f: fn!(U32) -> F32, inout b: [F32; 4]) -> F32 {
    b[0] = 1.0
    f.(0)
  }
}
impl S {
  pub fn mk(f: fn!(U32) -> F32, inout b: [F32; 4]) -> F32 {
    b[0] = 1.0
    f.(0)
  }
}
pub struct G[T] { v: [T; 4] }
impl[T: Copy] G[T] {
  pub fn via(inout self, f: fn!(U32) -> T) -> T { f.(0) }
  pub fn sel(inout self) -> T { self.v[0] }
}
pub fn app(f: fn!(U32) -> F32, inout b: [F32; 4]) -> F32 {
  b[0] = 9.0
  f.(0)
}
pub fn app_r(inout b: [F32; 4], f: fn!(U32) -> F32) -> F32 {
  b[0] = 9.0
  f.(0)
}
pub fn app_c(f: fn!(U32) -> F32, inout c: Bool) -> F32 {
  c = false
  f.(0)
}
pub fn app_n(f: fn!(U32) -> F32, inout n: U32) -> F32 {
  n = 3
  f.(0)
}
pub fn apply2(f: fn!(U32) -> F32, ok: Bool) -> F32 { if ok { f.(0) } else { 0.0 } }
pub fn apply2r(ok: Bool, f: fn!(U32) -> F32) -> F32 { if ok { f.(0) } else { 0.0 } }
pub fn run1(f: fn!(U32) -> F32, n: U32) -> F32 { f.(n) }
pub fn bump(inout xs: [F32; 4]) -> Bool {
  xs[0] = 5.0
  true
}
pub fn over(f: fn!(U32) -> F32, inout b: [F32; 4]) -> [F32; 4] {
  b[0] = 1.0
  [f.(0), f.(1), f.(2), f.(3)]
}
pub fn idx(inout xs: [F32; 4]) -> U32 {
  xs[0] = 1.0
  1
}
";

/// The head of a function of the grid, `{N}` for its name.
const HEAD: &str = "pub fn {N}(g: Bool, o: Option[U32]) -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  ";

/// The positions of the anonymous function in an argument, `{C}` for it.
const POSITIONS: [&str; 9] = [
    "{C}",
    "if g { {C} } else { fn(i: U32) -> F32 { 0.0 } }",
    "if g { fn(i: U32) -> F32 { 0.0 } } else { {C} }",
    "match o { Some(_) => {C}, None => fn(i: U32) -> F32 { 0.0 } }",
    "{ {C} }",
    "({C})",
    "fn(i: U32) -> F32 { run1(fn(j: U32) -> F32 { xs[j] }, i) }",
    "fn(i: U32) -> F32 {\n    let a = 1.0\n    a + xs[i]\n  }",
    "{ if g { { {C} } } else { fn(i: U32) -> F32 { 0.0 } } }",
];

/// The ways to write `xs` in the same call, the function first and last (`{F}` for it).
const WRITES: [(&str, &str); 6] = [
    ("app({F}, inout xs)", "app_r(inout xs, {F})"),
    ("apply2({F}, bump(inout xs))", "apply2r(bump(inout xs), {F})"),
    ("apply2({F}, {\n    xs[0] = 5.0\n    true\n  })", "apply2r({\n    xs[0] = 5.0\n    true\n  }, {F})"),
    (
        "apply2({F}, if bump(inout xs) { true } else { false })",
        "apply2r(if bump(inout xs) { true } else { false }, {F})",
    ),
    ("apply2({F}, g && bump(inout xs))", "apply2r(g && bump(inout xs), {F})"),
    ("apply2({F}, {\n    xs.fill!(0.0)\n    true\n  })", "apply2r({\n    xs.fill!(0.0)\n    true\n  }, {F})"),
];

/// The positions of the anonymous function in the callee (`{C}` for it, `{Z}` for one that captures nothing).
const CALLEES: [&str; 6] = [
    "({C})",
    "(if g { {C} } else { {Z} })",
    "(if g { {Z} } else { {C} })",
    "(match o { Some(_) => {C}, None => {Z} })",
    "({ {C} })",
    "(({C}))",
];

/// The arguments of a callee that write `xs`, with the parameter its anonymous functions take.
const CALLEE_WRITES: [(&str, &str); 4] = [
    (".(bump(inout xs))", "b: Bool"),
    (".(inout xs)", "inout y: [F32; 4]"),
    (".({\n    xs[0] = 5.0\n    true\n  })", "b: Bool"),
    (".(if bump(inout xs) { true } else { false })", "b: Bool"),
];

/// The forms of other contexts (`{N}` for the name of the function): whether each is E0702, and its text.
const MORE: [(bool, &str); 22] = [
    (true, "pub fn {N}() {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  let _ = app(fn(i: U32) -> F32 { xs[i] }, inout xs)\n}"),
    (
        true,
        "pub fn {N}() -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  var s = 0.0\n  for v in over(fn(i: U32) -> F32 { xs[i] }, inout xs) { s = s + v }\n  s\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  if apply2(fn(i: U32) -> F32 { xs[i] }, bump(inout xs)) > 1.0 { 1.0 } else { 2.0 }\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  var n: U32 = 0\n  while apply2(fn(i: U32) -> F32 { xs[i] }, bump(inout xs)) > 1.0 { n = n + 1 }\n  F32.round_from(n)\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  let v = apply2(fn(i: U32) -> F32 { xs[i] }, bump(inout xs))\n  v\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  return apply2(fn(i: U32) -> F32 { xs[i] }, bump(inout xs))\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  1.0 + apply2(fn(i: U32) -> F32 { xs[i] }, bump(inout xs))\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var bs = [Bx { v: [1.0; 4], w: [1.0; 4] }, Bx { v: [1.0; 4], w: [1.0; 4] }]\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  bs[idx(inout xs)].upd!(fn(i: U32) -> F32 { xs[i] })\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var b = Bx { v: [1.0; 4], w: [2.0; 4] }\n  (b).upd!(fn(i: U32) -> F32 { b.v[i] })\n}",
    ),
    (true, "pub fn {N}() -> F32 {\n  var g = G { v: [1.0, 2.0, 3.0, 4.0] }\n  g.via!(fn(i: U32) -> F32 { g.v[i] })\n}"),
    (
        true,
        "pub fn {N}() -> F32 {\n  var g = G { v: [1.0, 2.0, 3.0, 4.0] }\n  apply2(fn(i: U32) -> F32 { g.v[i] }, g.sel!() > 0.0)\n}",
    ),
    (true, "pub fn {N}() -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  S.mk(fn(i: U32) -> F32 { xs[i] }, inout xs)\n}"),
    (
        true,
        "impl Bx {\n  pub fn {N}() -> F32 {\n    var xs = [1.0, 2.0, 3.0, 4.0]\n    Self.helper(fn(i: U32) -> F32 { xs[i] }, inout xs)\n  }\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  let ys: [[F32; 4]; 2] = [[1.0; 4], [2.0; 4]]\n  apply2r(ys[idx(inout xs)][0] > 1.0, fn(i: U32) -> F32 { xs[i] })\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var c = true\n  app_c(fn(i: U32) -> F32 { match i { 0 if c => 1.0, _ => 2.0 } }, inout c)\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var n: U32 = 2\n  app_n(fn(i: U32) -> F32 {\n    var q = 0.0\n    var r: U32 = 0\n    while r < n {\n      q = q + 1.0\n      r = r + 1\n    }\n    q\n  }, inout n)\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var c = true\n  app_c(fn(i: U32) -> F32 {\n    assert c\n    1.0\n  }, inout c)\n}",
    ),
    (
        true,
        "pub fn {N}() -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  app(fn(i: U32) -> F32 {\n    let r = par k in 0 ..< 4 { xs[k] }\n    r[0]\n  }, inout xs)\n}",
    ),
    (
        false,
        "pub fn {N}() -> F32 {\n  var b = Bx { v: [1.0; 4], w: [2.0; 4] }\n  (b).get(fn(i: U32) -> F32 { b.v[i] })\n}",
    ),
    (
        false,
        "pub fn {N}() -> F32 {\n  var b = Bx { v: [1.0; 4], w: [2.0; 4] }\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  b.upd!(fn(i: U32) -> F32 { xs[i] })\n}",
    ),
    (
        false,
        "pub fn {N}() -> F32 {\n  var bs = [Bx { v: [1.0; 4], w: [1.0; 4] }, Bx { v: [1.0; 4], w: [1.0; 4] }]\n  bs[0].get(fn(i: U32) -> F32 { bs[1].v[i] })\n}",
    ),
    (
        false,
        "pub fn {N}() -> F32 {\n  var xs = [1.0, 2.0, 3.0, 4.0]\n  var ys = [1.0, 2.0, 3.0, 4.0]\n  ys[1] = apply2(fn(i: U32) -> F32 { xs[i] }, true)\n  ys[0]\n}",
    ),
];

#[test]
fn a_captured_variable_written_in_its_call_is_e0702() {
    let mut cases: Vec<(bool, String)> = Vec::new();
    let mut grid = Vec::new();
    for p in POSITIONS {
        let f = p.replace("{C}", "fn(i: U32) -> F32 { xs[i] }");
        for (first, last) in WRITES {
            grid.extend([first, last].map(|w| format!("{HEAD}{}\n}}", w.replace("{F}", &f))));
        }
    }
    assert_eq!(grid.len(), 108, "every form of the grid written");
    Rng::new(1305).shuffle(&mut grid);
    cases.extend(grid.into_iter().take(16).map(|t| (true, t)));
    for c in CALLEES {
        for (w, param) in CALLEE_WRITES {
            let (f, z) = (format!("fn({param}) -> F32 {{ xs[0] }}"), format!("fn({param}) -> F32 {{ 0.0 }}"));
            cases.push((true, format!("{HEAD}{}{w}\n}}", c.replace("{C}", &f).replace("{Z}", &z))));
        }
    }
    cases.extend(MORE.iter().map(|&(e, t)| (e, t.to_string())));
    let (mut text, mut heads) = (PRE.to_string(), Vec::new());
    for (n, (_, t)) in cases.iter().enumerate() {
        heads.push(text.matches('\n').count() + 1);
        text.push_str(&t.replace("{N}", &format!("f{n}")));
        text.push('\n');
    }
    let c = check_input(&input_of("grid", &Texts::from([("main.onsa".to_string(), text)])));
    assert!(c.code == 0 || c.code == 1, "exit {}: {}", c.code, c.stderr);
    // The function of a line: the last that starts at or before it.
    let mut found = vec![0; cases.len()];
    for d in &c.diags {
        let f = heads.partition_point(|&h| h as u64 <= d.line);
        assert!(f > 0, "a diagnostic before the functions: {} {}", d.code, d.message);
        assert_eq!(d.code, "E0702", "f{}: {}", f - 1, d.message);
        found[f - 1] += 1;
    }
    let wrong: Vec<String> = (cases.iter().enumerate())
        .filter(|&(k, (e, _))| found[k] != usize::from(*e))
        .map(|(k, (e, t))| format!("f{k}: {} E0702, expected {}:\n{t}", found[k], usize::from(*e)))
        .collect();
    assert!(wrong.is_empty(), "{} of {}:\n{}", wrong.len(), cases.len(), wrong.join("\n"));
}
