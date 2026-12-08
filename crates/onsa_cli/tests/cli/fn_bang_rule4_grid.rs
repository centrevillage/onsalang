//! Rule 4 of §8.1 at every position where a function type is expected (W8-21 U3, S-1029): five values (a named
//! function, an anonymous function with no capture, one that captures, a parameter of the type `fn` and one of the
//! type `fn!`) at thirteen positions, all in one package, one function a cell, in a fixed order.
//!
//! The table is the spec's: a value that may capture (the anonymous function that captures, the `fn!` parameter) is
//! E0710 where a `fn` is expected (§5.3: "`fn!` の値と捕捉する無名関数を、印の無い `fn` を期待する位置（§8.1）に置くことも
//! E0710 である"), and so is the type argument it makes (`id(…)`, §4.5); every value is taken where a `fn!` is
//! expected (rule 4, "`fn` の値は `fn!` の位置で使える"). A plain `fn` parameter is first-class (§5.2) at every
//! position (W8-21 U4).
//!
//! The package is checked in this process, nothing is written to the disk.

use crate::test_support::sweep::check_input_out;
use crate::test_support::{code_of, diagnostics, doc_of, span_of};
use onsa_driver::PackageInput;

const HEAD: &str = "pub fn inc(x: U32) -> U32 {\n  x + 1\n}\n\
    pub fn id[T](x: T) -> T {\n  x\n}\n\
    pub struct Op {\n  f: fn(U32) -> U32,\n}\n\
    pub fn take_fn(f: fn(U32) -> U32) -> U32 {\n  f.(1)\n}\n\
    pub fn take_bang(f: fn!(U32) -> U32) -> U32 {\n  f.(1)\n}\n\
    pub fn take_move(move f: fn(U32) -> U32) -> U32 {\n  f.(1)\n}\n";

/// The values: their source, whether they may capture.
const VALUES: [(&str, bool); 5] = [
    ("inc", false),
    ("fn(x: U32) -> U32 { x + 1 }", false),
    ("fn(x: U32) -> U32 { x + k }", true),
    ("h", false),
    ("g", true),
];

/// The positions: the result type and the body with `V` for the value, whether a `fn!` is expected there.
const PLACES: [(&str, &str, bool); 13] = [
    ("U32", "take_fn(V)", false),
    ("U32", "take_bang(V)", true),
    ("U32", "take_move(V)", false),
    ("U32", "h2.(V)", false),
    ("U32", "h3.(V)", true),
    ("U32", "let f: fn(U32) -> U32 = V\n  f.(1)", false),
    ("fn(U32) -> U32", "V", false),
    ("Op", "Op { f: V }", false),
    ("U32", "var s: fn(U32) -> U32 = inc\n  s = V\n  s.(1)", false),
    ("U32", "let fs: [fn(U32) -> U32; 1] = [V]\n  fs[0].(1)", false),
    ("U32", "let o: Option[fn(U32) -> U32] = Some(V)\n  match o {\n    Some(f) => f.(1),\n    None => 0,\n  }", false),
    ("U32", "let f: fn(U32) -> U32 = if c { inc } else { V }\n  f.(1)", false),
    ("U32", "let _ = id(V)\n  1", false),
];

#[test]
fn rule_four_at_every_place_a_function_type_is_expected() {
    let mut text = HEAD.to_string();
    let mut starts = Vec::new();
    for (place, (ret, body, _)) in PLACES.iter().enumerate() {
        for (value, (v, _)) in VALUES.iter().enumerate() {
            starts.push((text.matches('\n').count() + 1, place, value));
            let params = "c: Bool, k: U32, h: fn(U32) -> U32, g: fn!(U32) -> U32, h2: fn(fn(U32) -> U32) -> U32, \
                          h3: fn(fn!(U32) -> U32) -> U32";
            text += &format!("pub fn c{place}_{value}({params}) -> {ret} {{\n  {}\n}}\n", body.replace('V', v));
        }
    }
    let out = check_input_out(&PackageInput::single_file("main.onsa", &text));
    assert!(out.code == 0 || out.code == 1, "the command ended with {}: {}", out.code, out.stderr);
    let doc = doc_of(&out);
    let mut got = vec![Vec::new(); starts.len()];
    for d in diagnostics(&doc) {
        let line = span_of(&d["span"]).line as usize;
        let k = starts.iter().rposition(|s| s.0 <= line).unwrap_or_else(|| panic!("a diagnostic in the head: {d}"));
        got[k].push(code_of(d));
    }
    let mut problems = Vec::new();
    for (k, &(_, place, value)) in starts.iter().enumerate() {
        let error = VALUES[value].1 && !PLACES[place].2;
        if got[k] != if error { vec!["E0710"] } else { vec![] } {
            problems.push(format!("{} at {}: {:?}", VALUES[value].0, PLACES[place].1, got[k]));
        }
    }
    assert!(problems.is_empty(), "{} problem(s):\n{}", problems.len(), problems.join("\n"));
}

/// The declarations the forms of [`no_capturing_value_gets_out`] use, which have no error.
const PATHS_HEAD: &str = "use std.array\n\
    pub fn inc(x: U32) -> U32 {\n  x + 1\n}\n\
    pub fn keep_t[T](x: T) -> T {\n  x\n}\n\
    pub fn pick2[T](a: T, b: T) -> T {\n  a\n}\n\
    pub fn hof(g: fn(U32) -> U32) -> U32 {\n  g.(1)\n}\n\
    pub fn hofb(g: fn!(U32) -> U32) -> U32 {\n  g.(1)\n}\n\
    pub fn hofb2(g: fn!(U32) -> fn(U32) -> U32) -> U32 {\n  g.(1).(2)\n}\n\
    pub fn hrt(g: rt fn!(U32) -> U32) -> U32 {\n  g.(1)\n}\n\
    pub fn keepf(f: fn(U32) -> U32) -> fn(U32) -> U32 {\n  f\n}\n\
    pub fn runb(f: fn(fn!(U32) -> U32) -> fn(U32) -> U32, k: U32) -> fn(U32) -> U32 {\n  \
      f.(fn(x: U32) -> U32 { x + k })\n}\n\
    pub fn mv(move f: fn(U32) -> U32) -> U32 {\n  f.(1)\n}\n\
    pub fn esc[T: ?Escape](x: T) -> U32 {\n  1\n}\n\
    pub fn app[T](f: fn(T) -> U32, x: T) -> U32 {\n  f.(x)\n}\n\
    pub struct W[T] {\n  v: T,\n}\n\
    impl[T] W[T] {\n  pub fn put(self, v: T) -> T {\n    v\n  }\n}\n\
    pub struct Wf {\n  f: fn(U32) -> U32,\n}\n\
    pub struct S0 {\n  n: U32,\n}\n\
    impl S0 {\n  pub fn id[T](self, v: T) -> T {\n    v\n  }\n}\n\
    type G = fn!(U32) -> U32\ntype GG = G\ntype F = fn(U32) -> U32\ntype FF = F\n\
    type Mk = fn(F) -> F\ntype Mk2 = fn(FF) -> FF\ntype MkB = fn(G) -> fn(U32) -> U32\n";

/// The forms: a function `t` (renamed one a form) and the codes it has. `CL` is an anonymous function that captures
/// `k`. Each error is one of the types stage, which stops a function at its first (§18.1).
const PATHS: [(&str, &[&str]); 47] = [
    // R-450 (§8.1 rule 4 at the argument of a value whose parameter is a plain `fn`), and through aliases.
    ("fn t(k: U32) -> fn(U32) -> U32 {\n  let r = keep_t::[fn(U32) -> U32]\n  r.(CL)\n}", &["E0710"]),
    (
        "fn t(k: U32) -> fn(U32) -> U32 {\n  let r: fn(fn(U32) -> U32) -> fn(U32) -> U32 = keep_t\n  r.(CL)\n}",
        &["E0710"],
    ),
    ("fn t(f: fn(fn(U32) -> U32) -> fn(U32) -> U32, k: U32) -> fn(U32) -> U32 {\n  f.(CL)\n}", &["E0710"]),
    ("fn t(f: Mk, k: U32) -> F {\n  f.(CL)\n}", &["E0710"]),
    ("fn t(f: Mk2, k: U32) -> FF {\n  f.(CL)\n}", &["E0710"]),
    ("fn t(g: GG) -> F {\n  g\n}", &["E0710"]),
    ("fn t(k: U32) -> FF {\n  fn(x) { x + k }\n}", &["E0710"]),
    // §8.1 rule 1: a function that keeps a `fn` is no function that takes a `fn!` (the parameter types are equal).
    ("fn t(k: U32) -> fn(U32) -> U32 {\n  runb(keepf, k)\n}", &["E0401"]),
    // §8.1 rule 3 alone: a `fn!` where an `rt fn!` is expected.
    ("fn t(g: fn!(U32) -> U32) -> U32 {\n  hrt(g)\n}", &["E0401"]),
    // §4.5: a type argument that is a `fn!` (written, an alias, inferred, joined in either order, §4.7).
    ("fn t(k: U32) -> U32 {\n  keep_t::[G](CL).(1)\n}", &["E0710"]),
    ("fn t(k: U32, c: Bool) -> U32 {\n  keep_t(if c { inc } else { CL }).(1)\n}", &["E0710"]),
    ("fn t(k: U32, c: Bool) -> U32 {\n  keep_t(if c { CL } else { inc }).(1)\n}", &["E0710"]),
    (
        "fn t(k: U32, c: Bool, d: Bool) -> U32 {\n  keep_t(if c { inc } else if d { inc } else { CL }).(1)\n}",
        &["E0710"],
    ),
    ("fn t(k: U32, c: U32) -> U32 {\n  keep_t(match c { 0 => inc, 1 => CL, _ => inc }).(1)\n}", &["E0710"]),
    ("fn t(k: U32, c: U32) -> U32 {\n  keep_t(match c { 0 => CL, _ => inc }).(1)\n}", &["E0710"]),
    ("fn t(g: fn!(U32) -> U32, c: Bool) -> U32 {\n  keep_t(if c { inc } else { g }).(1)\n}", &["E0710"]),
    ("fn t(k: U32) -> U32 {\n  pick2(inc, CL).(1)\n}", &["E0710"]),
    ("fn t(k: U32) -> U32 {\n  pick2(CL, inc).(1)\n}", &["E0710"]),
    ("fn t(k: U32, s: S0) -> U32 {\n  s.id(CL).(1)\n}", &["E0710"]),
    ("fn t(k: U32, w: W[fn(U32) -> U32]) -> U32 {\n  w.put(CL).(1)\n}", &["E0710"]),
    ("fn t(k: U32) -> U32 {\n  let o = Some(CL)\n  1\n}", &["E0710"]),
    (
        "fn t(k: U32, o: Option[fn(U32) -> U32]) -> Option[fn(U32) -> U32] {\n  if k > 1 { Some(CL) } else { o }\n}",
        &["E0710"],
    ),
    // §4.5: a `?Escape` type parameter takes no `fn!`, written or inferred.
    ("fn t(g: fn!(U32) -> U32) -> U32 {\n  esc::[fn!(U32) -> U32](g)\n}", &["E0710"]),
    ("fn t(k: U32) -> U32 {\n  esc(CL)\n}", &["E0710"]),
    // An anonymous function that returns one that captures, where a `fn` is expected.
    (
        "fn t(k: U32) -> fn(U32) -> fn(U32) -> U32 {\n  fn(a: U32) -> fn(U32) -> U32 { fn(x: U32) -> U32 { x + k + a } }\n}",
        &["E0710"],
    ),
    ("fn t(k: U32) -> U32 {\n  hofb2(fn(a: U32) -> fn(U32) -> U32 { fn(x: U32) -> U32 { x + k + a } })\n}", &["E0710"]),
    // `par` and `from_fn` that make an array of functions that capture.
    ("fn t(k: U32) -> [fn(U32) -> U32; 2] {\n  par i in 0 ..< 2 { CL }\n}", &["E0710"]),
    ("fn t(g: fn!(U32) -> U32) -> [fn(U32) -> U32; 2] {\n  par i in 0 ..< 2 { g }\n}", &["E0710"]),
    (
        "fn t(k: U32) -> [fn(U32) -> U32; 2] {\n  array.from_fn(fn(i: U32) -> fn(U32) -> U32 { fn(x: U32) -> U32 { x + k + i } })\n}",
        &["E0710"],
    ),
    // Kept in a tuple, a field, a variable, a `move` parameter (§5.3).
    ("fn t(g: fn!(U32) -> U32) -> (fn(U32) -> U32, U32) {\n  (g, 1)\n}", &["E0710"]),
    ("fn t(g: fn!(U32) -> U32, inout w: Wf) -> U32 {\n  w.f = g\n  1\n}", &["E0710"]),
    ("fn t(k: U32) -> U32 {\n  var h = inc\n  h = CL\n  h.(1)\n}", &["E0710"]),
    ("fn t(k: U32, c: Bool) -> U32 {\n  mv(if c { inc } else { CL })\n}", &["E0710"]),
    // A plain `fn` is first-class (§5.2, §5.3): returned, stored, bound, matched, captured, moved, a type argument.
    ("fn t(f: fn(U32) -> U32) -> fn(U32) -> U32 {\n  f\n}", &[]),
    ("fn t(f: fn(U32) -> U32) -> Wf {\n  Wf { f: f }\n}", &[]),
    ("fn t(f: fn(U32) -> U32) -> U32 {\n  let h = f\n  let h2: fn(U32) -> U32 = h\n  h2.(1)\n}", &[]),
    ("fn t(f: fn(U32) -> U32) -> U32 {\n  match f {\n    h => h.(1),\n  }\n}", &[]),
    ("fn t(f: fn(U32) -> U32) -> U32 {\n  hofb(fn(x: U32) -> U32 { f.(x) })\n}", &[]),
    ("fn t(f: fn(U32) -> U32) -> [U32; 4] {\n  par i in 0 ..< 4 { f.(i) }\n}", &[]),
    ("fn t(f: fn(U32) -> U32) -> U32 {\n  mv(f) + mv(f) + mv(inc) + mv(fn(x: U32) -> U32 { x })\n}", &[]),
    (
        "fn t(f: fn(U32) -> U32) -> U32 {\n  keep_t(f).(1) + keep_t(inc).(2) + keep_t(fn(x: U32) -> U32 { x }).(3)\n}",
        &[],
    ),
    ("fn t(f: fn(U32) -> U32, c: Bool) -> fn(U32) -> U32 {\n  if c { f } else { inc }\n}", &[]),
    // Where a `fn!` is expected, every function value (rule 4), through aliases too.
    ("fn t(f: fn(U32) -> U32) -> U32 {\n  hofb(f) + hofb(inc)\n}", &[]),
    ("fn t(g: G, f: F) -> U32 {\n  hofb(g) + hof(f) + g.(1)\n}", &[]),
    ("fn t(f: MkB, k: U32) -> fn(U32) -> U32 {\n  f.(CL)\n}", &[]),
    ("fn t(f: fn(U32) -> U32) -> U32 {\n  esc(f) + esc(inc) + app(hof, inc)\n}", &[]),
    ("fn t() -> fn(fn(U32) -> U32) -> U32 {\n  keep_t(hof)\n}", &[]),
];

/// W8-21 (S-1029, R-450): no value that may capture gets out of the call that has it. Each form of a way out (a
/// value of a function type kept through a type argument, an alias, a join, a nested anonymous function, `par`,
/// `from_fn`, a method) is an E0710 (§4.5, §5.3, §8.1 rule 4) or, for a function type whose parameter types
/// differ, the E0401 (§8.1 rules 1 and 3); a plain `fn` is first-class. All in one package, in a fixed order.
#[test]
fn no_capturing_value_gets_out() {
    let mut text = PATHS_HEAD.to_string();
    let mut starts = Vec::new();
    for (k, (form, _)) in PATHS.iter().enumerate() {
        starts.push(text.matches('\n').count() + 1);
        let form = form.replace("fn t(", &format!("fn t{k}(")).replace("CL", "fn(x: U32) -> U32 { x + k }");
        text += &format!("pub {form}\n");
    }
    let out = check_input_out(&PackageInput::single_file("main.onsa", &text));
    assert!(out.code == 0 || out.code == 1, "the command ended with {}: {}", out.code, out.stderr);
    let doc = doc_of(&out);
    let mut got = vec![Vec::new(); starts.len()];
    for d in diagnostics(&doc) {
        let line = span_of(&d["span"]).line as usize;
        let k = starts.iter().rposition(|&s| s <= line).unwrap_or_else(|| panic!("a diagnostic in the head: {d}"));
        got[k].push(code_of(d));
    }
    let problems: Vec<String> = (PATHS.iter().zip(&got))
        .filter(|((_, want), got)| got != want)
        .map(|((form, _), got)| format!("{form}: {got:?}"))
        .collect();
    assert!(problems.is_empty(), "{} problem(s):\n{}", problems.len(), problems.join("\n"));
}
