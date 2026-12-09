//! W8-09 U3a: an anonymous function of no capture is a function of its own
//! (decided 1), one of each literal and instance of the function it is in,
//! named `<that function>.__fn_<k>` (`k` the literals of the declaration
//! before it), lowered in a context of its own: its `return` and `?` leave
//! it (S-192), its `move _` parameter is dropped at the end and at its
//! exits. Its value is the function (`fn`), or a closure of no environment
//! where a `fn!` goes. One that captures, and one in the initializer of a
//! `const`, are an E0200.

use super::{core, core_err, text};
use crate::dump::dump;
use crate::ir::*;

const TAKES: &str = "fn ap(f: fn(U32) -> U32, x: U32) -> U32 {\n  f.(x)\n}\n\n\
fn apb(f: fn!(U32) -> U32, x: U32) -> U32 {\n  f.(x)\n}\n\n";

/// The text of the function `name` of the dump `d`, to its closing brace.
fn fn_text<'a>(d: &'a str, name: &str) -> &'a str {
    let at = d.find(&format!("fn {name}(")).unwrap_or_else(|| panic!("no `{name}` in\n{d}"));
    let len = d[at..].find("\n}\n").unwrap_or_else(|| panic!("no end of `{name}`"));
    &d[at..at + len]
}

/// The names of the functions made of anonymous functions, sorted.
fn made(m: &Module) -> Vec<&str> {
    let mut names: Vec<&str> = m.fns.iter().map(|f| f.name.as_str()).filter(|n| n.contains(".__fn_")).collect();
    names.sort();
    names
}

/// One function of each literal and instance: the instances of a generic
/// function each have theirs, a function called twice has one, an inner
/// literal is in the function of the outer one, `k` counts the literals of
/// the declaration before it (the inner ones too).
#[test]
fn a_literal_is_one_function_of_each_instance_named_by_its_place() {
    let src = format!(
        "{TAKES}fn id[T](x: T) -> T {{\n  let g = fn(v: U32) -> U32 {{ v + 1 }}\n  let _ = g.(1)\n  x\n}}\n\n\
pub fn h(n: U32) -> U32 {{\n  let a = ap(fn(v: U32) -> U32 {{ v * 2 }}, n)\n  \
let b = ap(fn(v: U32) -> U32 {{ ap(fn(w: U32) -> U32 {{ w + 3 }}, v) }}, n)\n  \
let c = ap(fn(v: U32) -> U32 {{ v }}, n)\n  a + b + c + id(n) + (id::[U8](1) as U32) + id(n)\n}}\n"
    );
    let m = core(&src);
    let names = made(&m);
    let want = ["t.h.__fn_0", "t.h.__fn_1", "t.h.__fn_1.__fn_2", "t.h.__fn_3", "t.id__U32.__fn_0", "t.id__U8.__fn_0"];
    assert_eq!(names, want, "{}", dump(&m));
    let g = m.fns.iter().find(|f| f.name == "t.h.__fn_1").unwrap();
    assert!(g.decl.is_some() && !g.wrapper && g.env == 0 && !g.fp_relaxed, "{g:?}");
    let d = dump(&m);
    assert!(fn_text(&d, "t.h.__fn_1").contains("t.ap(fn t.h.__fn_1.__fn_2, v"), "{d}");
}

/// The value of a literal is its function where a `fn` goes, a closure of
/// no environment where a `fn!` goes (V-32 refuses a `Closure` of none).
#[test]
fn a_literal_is_a_function_pointer_or_a_closure_of_no_environment_by_its_type() {
    let src = format!(
        "{TAKES}pub fn h(n: U32) -> U32 {{\n  ap(fn(v: U32) -> U32 {{ v * 2 }}, n) + apb(fn(v: U32) -> U32 {{ v + 1 }}, n)\n}}\n"
    );
    let m = core(&src);
    let d = dump(&m);
    let h = fn_text(&d, "t.h");
    assert!(h.contains("t.ap(fn t.h.__fn_0, n)") && h.contains("t.apb(as_closure(fn t.h.__fn_1), n)"), "{h}");
    let g = m.fns.iter().find(|f| f.name == "t.h.__fn_1").unwrap();
    assert_eq!((g.params.len(), g.ret), (1, Types::U32), "{d}");
}

/// The arms of a merge of a `fn!` of literals and named functions are
/// converted each: the tail of a block (an arm of an `if`), and an arm of a
/// `match` of no block; an arm that diverges is its `panic` of the merge's
/// type (sema types it so), and no conversion.
#[test]
fn the_arms_of_a_merge_of_literals_are_closures() {
    let src = format!(
        "{TAKES}fn inc(x: U32) -> U32 {{\n  x + 1\n}}\n\npub enum M {{\n  Up,\n  Down,\n}}\n\n\
pub fn go(c: Bool, m: M) -> U32 {{\n  let a = apb(if c {{ inc }} else {{ fn(v: U32) -> U32 {{ v * 2 }} }}, 1)\n  \
let b = apb(match m {{\n    M.Up => fn(v: U32) -> U32 {{ v * 4 }},\n    M.Down => inc,\n  }}, 2)\n  \
let d = apb(match m {{\n    M.Up => panic(\"up\"),\n    M.Down => {{ fn(v: U32) -> U32 {{ v }} }},\n  }}, 2)\n  \
a + b + d + apb({{ fn(v: U32) -> U32 {{ v * 9 }} }}, 5)\n}}\n"
    );
    let d = text(&src);
    let go = fn_text(&d, "t.go");
    assert_eq!(go.matches("as_closure(fn t.inc)").count(), 2, "{go}");
    for k in 0..4 {
        assert!(go.contains(&format!("as_closure(fn t.go.__fn_{k})")), "{k}: {go}");
    }
    assert!(go.contains("panic(\"up\")") && !go.contains("as_closure(panic"), "{go}");
}

/// S-192: a `return` and a `?` in a literal leave its function: they are
/// returns of it, and the function it is in has none; of an inner literal,
/// the inner function's.
#[test]
fn a_return_and_a_question_mark_leave_the_anonymous_function() {
    let src = "fn ap(f: fn(U32) -> Option[U32], x: U32) -> Option[U32] {\n  f.(x)\n}\n\n\
pub fn h(n: U32) -> Option[U32] {\n  ap(fn(v: U32) -> Option[U32] {\n    \
let w = ap(fn(u: U32) -> Option[U32] {\n      if u > 9 {\n        return None\n      }\n      Some(u)\n    }, v)?\n    \
if w > 3 {\n      return Some(0)\n    }\n    Some(w + 1)\n  }, n)\n}\n";
    let d = text(src);
    assert!(!fn_text(&d, "t.h").contains("return"), "{d}");
    let outer = fn_text(&d, "t.h.__fn_0");
    assert!(
        outer.contains("return std.core.Option__U32.None") && outer.contains("return std.core.Option__U32.Some(0:U32)"),
        "{outer}"
    );
    let inner = fn_text(&d, "t.h.__fn_0.__fn_1");
    assert_eq!(inner.matches("return").count(), 1, "{inner}");
}

/// §5.4, W8-04: a `move _` parameter of a literal owns its value with no
/// name, dropped at the end of its body, at a `return` and at a `?`.
#[test]
fn a_move_wild_parameter_of_a_literal_is_dropped_at_its_three_exits() {
    let src = "fn take(f: fn(move Buf[F32], U32) -> Option[U32] uses {Alloc}, x: U32) -> Option[U32] uses {Alloc} {\n  \
f.(Buf.zeroed(4), x)\n}\n\npub fn k(n: U32) -> Option[U32] uses {Alloc} {\n  \
take(fn(move _: Buf[F32], v: U32) -> Option[U32] uses {Alloc} {\n    \
let o: Option[U32] = if v == 0 { None } else { Some(v) }\n    let w = o?\n    if w > 3 {\n      return None\n    }\n    \
Some(w + 1)\n  }, n)\n}\n";
    let m = core(src);
    let d = dump(&m);
    let g = fn_text(&d, "t.k.__fn_0");
    assert!(g.starts_with("fn t.k.__fn_0(move _: Buf[F32], v: U32)"), "{g}");
    assert_eq!(g.matches("drop _").count(), 3, "{g}");
    assert!(g.contains("drop _\n      return std.core.Option__U32.None") && g.ends_with("drop _\n  __v"), "{g}");
}

/// One that captures is an E0200 until the environments (U3b); one in the
/// initializer of a `const` has no function to be in (W9-03): its E0200 is
/// of a `const` of bindings, at the literal.
#[test]
fn a_capturing_literal_and_one_in_a_const_are_e0200() {
    let src = format!("{TAKES}pub fn h(n: U32) -> U32 {{\n  apb(fn(v: U32) -> U32 {{ v + n }}, 1)\n}}\n");
    let diags = core_err(&src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].message.contains("anonymous functions that capture a local"), "{diags:?}");
    assert!(src[diags[0].span.start as usize..].starts_with("fn(v: U32) -> U32 { v + n }"), "{diags:?}");
    let src = format!("{TAKES}const K: U32 = ap(fn(v: U32) -> U32 {{ v }}, 1)\n\npub fn h() -> U32 {{\n  K\n}}\n");
    let diags = core_err(&src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].message.contains("a `const` initializer with local bindings"), "{diags:?}");
    assert!(src[diags[0].span.start as usize..].starts_with("fn(v: U32) -> U32 { v }"), "{diags:?}");
}

/// The calls of a value of owned operands of `gen_drop` (W8-09 U2a, b1),
/// each an expression of `U32` of `c`, `f`, `g2` and `gp`.
const CALLS: [&str; 10] = [
    "f.(mkb(), 1)",
    "f.(mkb(), opt(c, 1)?)",
    "getf(c).(mkb(), opt(c, 1)?)",
    "g2.(mkb(), mkb())",
    "g2.(mkb(), {\n    let _ = opt(c, 1)?\n    mkb()\n  })",
    "gp.(mkb(), opt(c, 2)?)",
    "mkh().f.(mkb(), opt(c, 1)?)",
    "h.f.(mkb(), opt(c, 1)?)",
    "f.(mkb(), f.(mkb(), opt(c, 1)?))",
    "getf(c).(mkb(), getf(c).(mkb(), opt(c, 1)?))",
];

/// The places of a call of [`CALLS`] in a body of `Option[U32]`.
const PLACES: [&str; 11] = [
    "  let r = {e}\n  Some(r)",
    "  let r = {e} + {e}\n  Some(r)",
    "  if {e} > 0 {\n    Some(1)\n  } else {\n    Some(2)\n  }",
    "  if c && {e} > 0 {\n    Some(1)\n  } else {\n    Some(2)\n  }",
    "  if opt(c, 1)? > 0 && {e} > 0 {\n    Some(1)\n  } else {\n    Some(2)\n  }",
    "  var i: U32 = 0\n  while i < 2 {\n    i = i + {e} + 1\n  }\n  Some(i)",
    "  var s: U32 = 0\n  for i in 0 ..< 2 {\n    s = s + {e} + i\n  }\n  Some(s)",
    "  match opt(c, {e}) {\n    Some(v) => Some(v),\n    None => None,\n  }",
    "  let r = peek_u({e}, {e})\n  Some(r)",
    "  return Some({e})",
    "  assert {e} == 0\n  Some(0)",
];

const GEN_DROP_HEAD: &str = "fn mkb() -> Buf[U32] uses {Alloc} {\n  Buf::[U32].zeroed(1)\n}\n\
fn takes(move b: Buf[U32], x: U32) -> U32 uses {Alloc} {\n  b[0] + x\n}\n\
fn takes2(move a: Buf[U32], move b: Buf[U32]) -> U32 uses {Alloc} {\n  a[0] + b[0]\n}\n\
fn peek(b: Buf[U32], x: U32) -> U32 {\n  b[0] + x\n}\n\
fn peek_u(a: U32, b: U32) -> U32 {\n  a + b\n}\n\
fn opt(c: Bool, v: U32) -> Option[U32] {\n  if c {\n    Some(v)\n  } else {\n    None\n  }\n}\n\
fn getf(c: Bool) -> fn(move Buf[U32], U32) -> U32 uses {Alloc} {\n  takes\n}\n\
pub struct H {\n  b: Buf[U32],\n  f: fn(move Buf[U32], U32) -> U32 uses {Alloc},\n}\n\
fn mkh() -> H uses {Alloc} {\n  H { b: mkb(), f: takes }\n}\n";

/// The parameters of a body of [`PLACES`].
const GEN_DROP_PARAMS: &str = "c: Bool, f: fn(move Buf[U32], U32) -> U32 uses {Alloc}, \
g2: fn(move Buf[U32], move Buf[U32]) -> U32 uses {Alloc}, gp: fn(Buf[U32], U32) -> U32";

/// `body` as the body of a function, and of an anonymous function of a
/// `move _` parameter first, whose exits drop it too.
fn gen_drop_sources(body: &str) -> [String; 2] {
    let call = "(true, takes, takes2, peek)";
    let named = format!(
        "fn t({GEN_DROP_PARAMS}) -> Option[U32] uses {{Alloc}} {{\n{body}\n}}\n\
pub fn go() -> Option[U32] uses {{Alloc}} {{\n  t{call}\n}}\n"
    );
    let ty = "fn(move Buf[U32], Bool, fn(move Buf[U32], U32) -> U32 uses {Alloc}, \
fn(move Buf[U32], move Buf[U32]) -> U32 uses {Alloc}, fn(Buf[U32], U32) -> U32) -> Option[U32] uses {Alloc}";
    let literal = format!(
        "fn run(cl: {ty}) -> Option[U32] uses {{Alloc}} {{\n  cl.(mkb(), true, takes, takes2, peek)\n}}\n\
pub fn go() -> Option[U32] uses {{Alloc}} {{\n  run(fn(move _: Buf[U32], {GEN_DROP_PARAMS}) -> Option[U32] uses {{Alloc}} {{\n{body}\n  }})\n}}\n"
    );
    [format!("{GEN_DROP_HEAD}{named}"), format!("{GEN_DROP_HEAD}{literal}")]
}

/// The net of `gen_drop` (W8-09 b1), eight of its 110 forms by a fixed seed:
/// calls of a value of owned operands at an early exit, in a function and
/// in an anonymous function of a `move _` parameter, check, lower and pass
/// the verifier (no internal error). The whole of it stays with the
/// breaking side.
#[test]
fn the_owned_operands_of_a_value_call_at_an_exit_lower_in_an_anonymous_function() {
    let mut x: u32 = 0x9e37_79b9;
    for _ in 0..8 {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        let (call, place) = (CALLS[(x % 10) as usize], PLACES[(x / 10 % 11) as usize]);
        let mut body = place.replace("{e}", call);
        if call.contains("h.f") && !call.contains("mkh") {
            body = format!("  let h = mkh()\n{body}");
        }
        for src in gen_drop_sources(&body) {
            let m = core(&src);
            assert!(m.fns.iter().any(|f| f.name == "t.go"), "{src}");
        }
    }
}

/// S-67: the attempts of the function a literal is in make its function
/// once (the table of them), whose E0200s are reported once. A literal is
/// of the unit of the declaration it is in (§18.1): a type that stops that
/// unit (a `Str` of an expression), in its body or in the literal's, stops
/// it with that one E0200, the forms of the others not reported.
#[test]
fn a_literal_is_made_once_over_the_attempts_and_not_lowered_in_a_stopped_unit() {
    let inner = "ap(fn(v: U32) -> U32 {\n    let _ = assert_near\n    v\n  }, 1)";
    let tail = "\nuse std.dsp.test.assert_near\n";
    let src = format!("{TAKES}pub fn h() -> U32 {{\n  let a = {inner}\n  let _ = assert_near\n  a\n}}\n{tail}");
    let diags = core_err(&src);
    assert_eq!(diags.len(), 2, "{diags:?}");
    let src = format!("{TAKES}pub fn h() -> U32 {{\n  let a = {inner}\n  a + \"abc\".len()\n}}\n{tail}");
    let diags = core_err(&src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].message.contains("Shared type `Str`"), "{diags:?}");
    let src = format!(
        "{TAKES}pub fn h() -> U32 {{\n  let _ = assert_near\n  ap(fn(v: U32) -> U32 {{ v + \"abc\".len() }}, 1)\n}}\n{tail}"
    );
    let diags = core_err(&src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(src[diags[0].span.start as usize..].starts_with("\"abc\""), "{diags:?}");
}
