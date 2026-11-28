//! W8-03 U7a1: the normal form of the order (`normalize.rs`), R1 and R3. A
//! function of a source is dumped lowered with the stage and without it
//! (`LowerOptions::skip_normalize`); the numbers of the locals (`@4`) are
//! left out of the text, so each temporary reads `__t` and each alias `__r`.

use super::{core, failure_text, package};
use crate::ir::*;
use crate::{LowerOptions, dump_item, lower_with};

/// `text` without the numbers of the locals (`__t@4` is `__t`).
fn plain(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '@' && chars.peek().is_some_and(|d| d.is_ascii_digit()) {
            while chars.next_if(|d| d.is_ascii_digit()).is_some() {}
        } else {
            out.push(c);
        }
    }
    out
}

/// The function `t.<name>` of `src` (after the functions of [`HEAD`]),
/// normalized and lowered without the stage.
fn both(src: &str, name: &str) -> (String, String) {
    let src = format!("{HEAD}{src}");
    let (sources, pkg) = package(&src);
    let a = onsa_sema::analyze(&pkg);
    assert!(a.diagnostics.is_empty(), "check diagnostics:\n{}", onsa_diag::to_text(&sources, &a.diagnostics));
    let dump = |skip_normalize| {
        let opts = LowerOptions { skip_normalize, ..Default::default() };
        let m = lower_with(&pkg, &a, &opts).unwrap_or_else(|f| panic!("{}", failure_text(&sources, &f)));
        plain(&dump_item(&m, &format!("t.{name}")))
    };
    (dump(false), dump(true))
}

/// That `text` holds `part`.
fn has(text: &str, part: &str) {
    assert!(text.contains(part), "`{part}` in:\n{text}");
}

const HEAD: &str = "pub struct P: PartialEq {
  a: U32,
  b: U32,
}
fn bump(inout k: U32) -> U32 {
  k = k + 10
  k
}
fn touch(inout p: P) -> U32 {
  p.a = p.a + 1
  p.a
}
fn first(p: P, n: U32) -> U32 {
  p.a + n
}
fn set_to(inout x: U32, v: U32) {
  x = v
}
fn half(x: U32) -> Option[U32] {
  if x % 2 == 0 { Some(x / 2) } else { None }
}
fn mkp(a: U32) -> P {
  P { a: a, b: a }
}
";

/// R1, N5: a block is flattened into the statements of the root, with its
/// names (`Scope::Inline`).
#[test]
fn a_block_is_flattened() {
    let (normal, before) =
        both("pub fn f(x: U32) -> U32 {\n  let y = {\n    let a = x + 1\n    a * 2\n  }\n  y\n}\n", "f");
    has(&before, "let y: U32 = {");
    has(&normal, "  let a: U32 = (x + 1:U32)\n  let y: U32 = (a * 2:U32)\n  y\n}");
}

/// R1: an `if`, a `switch` and a call that writes at an operand go to the
/// statements before, in order, their values to temporaries.
#[test]
fn an_if_a_switch_and_a_call_that_writes_go_to_statements() {
    let src = "pub fn f(x: U32, c: Bool) -> U32 {\n  var k = x\n  let y = bump(inout k) + (if c { 1 } else { 2 })\n  y + k\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = t.bump(inout k)\n  let __t: U32 = if c {");
    has(&normal, "  let y: U32 = (__t + __t)\n");
    let src = "pub fn f(x: U32) -> U32 {\n  var k = x\n  let y = k + (match half(x) {\n    Some(v) => bump(inout k) + v,\n    None => 2,\n  })\n  y\n}\n";
    let (normal, _) = both(src, "f");
    // `k` is read before the `switch` writes it (R3 (b)); the arm is a block
    // of its own, normalized as one.
    has(
        &normal,
        "  let __t: U32 = k\n  let __match: std.core.Option__U32 = t.half(x)\n  let __t: U32 = switch __match {",
    );
    has(&normal, "      let __t: U32 = t.bump(inout k)\n      (__t + v)\n");
    has(&normal, "  let y: U32 = (__t + __t)\n");
}

/// A `?` at an operand: the `switch` that may return goes out after the
/// operand before it, which writes.
#[test]
fn a_switch_that_returns_goes_out_after_the_operand_before() {
    let src = "pub fn f(x: U32) -> Option[U32] {\n  var k = x\n  Some(bump(inout k) + half(x)?)\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  let __t: U32 = t.bump(inout k)\n  let __try: std.core.Option__U32 = t.half(x)\n  let __t: U32 = switch __try {",
    );
    has(&normal, "  std.core.Option__U32.Some((__t + __t))\n}");
}

/// R3 (b): an earlier operand that reads the place a later one writes is
/// taken first; one of another root, or of another field (a projection,
/// `paths::disjoint`), is not.
#[test]
fn an_operand_is_taken_when_a_later_one_writes_what_it_reads() {
    let src = "pub fn f(x: U32) -> U32 {\n  var y = x\n  let r = y + bump(inout y)\n  let s = x + bump(inout y)\n  r + s\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = y\n  let __t: U32 = t.bump(inout y)\n  let r: U32 = (__t + __t)\n");
    has(&normal, "  let __t: U32 = t.bump(inout y)\n  let s: U32 = (x + __t)\n");
    let src = "pub fn f(p: P) -> U32 {\n  var v = p\n  let r = v.a + bump(inout v.b)\n  r\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = t.bump(inout v.1)\n  let r: U32 = (v.0 + __t)\n");
}

/// E2 (R3 (a)): an earlier element with an effect (the check of `xs[i]`)
/// is taken before a later one with effects, and not before a pure one
/// (P4), which goes out before it.
#[test]
fn an_operand_with_effects_is_taken_only_before_one_with_effects() {
    let src = "pub fn f(xs: [U32; 3], i: U32, c: Bool) -> U32 {\n  var k = i\n  let y = (xs[i], if c { bump(inout k) } else { 0 })\n  y.0 + k\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = xs[i]\n  let __t: U32 = if c {");
    let src = "pub fn f(xs: [U32; 3], i: U32, c: Bool) -> (U32, U32) {\n  (xs[i], if c { 1 } else { 2 })\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = if c {");
    has(&normal, "  (xs[i], __t)\n}");
}

/// W8-03's (C): a borrowed aggregate taken is an `Alias`, the place of an
/// `inout` argument an `Alias { write: true }`, never a copy; a place whose
/// value is read before a later operand writes it is copied (B10).
#[test]
fn what_is_taken_is_named_or_copied_by_its_role() {
    let src = "pub fn f(ps: [P; 3], i: U32) -> U32 {\n  var j = i\n  first(ps[j], bump(inout j))\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  alias __r: t.P = ps[j]\n  let __t: U32 = t.bump(inout j)\n  t.first(__r, __t)\n}");
    let src = "pub fn f(i: U32) -> U32 {\n  var xs: [U32; 30] = [0; 30]\n  var j = i\n  set_to(inout xs[j], bump(inout j))\n  xs[i]\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  alias inout __r: U32 = xs[j]\n  let __t: U32 = t.bump(inout j)\n  t.set_to(inout __r, __t)\n");
    // The base of a place consumed, before an index that writes, is named
    // to be read, not copied; of an `inout` argument, named to be written
    // (S-1275 (3)).
    let src = "fn eat(move v: U32) -> U32 {\n  v + 1\n}\npub fn f(i: U32) -> U32 {\n  var g: [[U32; 2]; 2] = [[1, 2], [3, 4]]\n  var j = i\n  eat(g[j][bump(inout j) % 2])\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  alias __r: [U32; 2] = g[j]\n  let __t: U32 = t.bump(inout j)\n  t.eat(move __r[known (__t % 2:U32)])\n",
    );
    let src = "pub fn f(i: U32) -> U32 {\n  var g: [[U32; 3]; 3] = [[0; 3]; 3]\n  var j = i\n  set_to(inout g[j][bump(inout j) % 3], 1)\n  g[0][0]\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  alias inout __r: [U32; 3] = g[j]\n  let __t: U32 = t.bump(inout j)\n  t.set_to(inout __r[known (__t % 3:U32)], 1:U32)\n",
    );
    let src = "pub fn f(p: P) -> Bool {\n  var q = p\n  q == P { a: touch(inout q), b: q.b }\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: t.P = q\n  let __t: U32 = t.touch(inout q)\n  __eq.t_P(__t, t.P { a: __t, b: q.1 })\n}");
}

/// A place taken before a child is copied when a later sibling of the child
/// writes it: an alias would be read after the write (V-21).
#[test]
fn what_a_later_sibling_writes_is_copied() {
    let src = "fn clobber(inout ps: [P; 2]) -> U32 {\n  ps[1] = P { a: 9, b: 9 }\n  0\n}\npub fn f(i: U32) -> U32 {\n  var k = i\n  var ps = [P { a: 1, b: 1 }, P { a: 2, b: 2 }]\n  let t = (ps[i], bump(inout k), clobber(inout ps))\n  t.0.a + t.1\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: t.P = ps[i]\n  let __t: U32 = t.bump(inout k)\n  let __t: U32 = t.clobber(inout ps)\n");
}

/// The place of an `inout` argument is used where the call is (N1): a later
/// argument that writes its root does not take it (the `tick` of `g2`
/// after the stage of the events, which writes all of `s`).
#[test]
fn the_place_of_an_inout_argument_is_not_taken_for_its_value() {
    let src = "flow pulse(y: U32 at sample) -> U32 at event {
  if y > 0 {
    Some(y)
  } else {
    None
  }
}
flow stamp(e: U32 at event) -> U32 at sample {
  let t = e + sample_tick()
  (t at sample) * 100 + sample_tick()
}
flow g2(x: U32 at (sample * 2)) -> U32 at sample {
  x[0] * 1000 + x[1]
}
pub flow f(y: U32 at sample) -> U32 at sample {
  g2~(stamp~(pulse~(y)).up~(2))
}
";
    let (normal, _) = both(src, "f.tick");
    assert!(!normal.contains("alias"), "{normal}");
    has(&normal, "t.g2.tick(inout s.1, __value)");
}

/// A `Logic` whose right operand writes goes out whole, after the earlier
/// operand that reads what it writes (its right operand is left, U7a3); one
/// whose right operand does not write stays, an `if` in it too.
#[test]
fn a_logic_whose_right_operand_writes_goes_out_whole() {
    let src = "pub fn f(x: U32, c: Bool) -> U32 {\n  var k = x\n  let b = (k, c && bump(inout k) > 3, c && k > 3)\n  if b.1 || b.2 { k } else { b.0 }\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  let __t: U32 = k\n  let __t: Bool = (c && (t.bump(inout k) > 3:U32))\n  let b: (U32, Bool, Bool) = (__t, __t, (c && (k > 3:U32)))\n",
    );
    let src = "pub fn f(x: U32, c: Bool) -> U32 {\n  let b = (x, c && (if c { x } else { 0 }) > 3)\n  if b.1 { b.0 } else { 0 }\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let b: (U32, Bool) = (x, (c && (if c {");
}

/// A write to a local a child declares is not seen by its siblings: it takes
/// none of them; a write to one declared before it is (its read is taken).
#[test]
fn a_write_to_a_local_declared_inside_is_not_seen_out_of_it() {
    let src = "pub fn f(xs: [U32; 3], i: U32, c: Bool) -> U32 {\n  let b = (xs[i], {\n    var a = 0\n    a = i\n    a\n  }, c && ({\n    var d = i\n    set_to(inout d, 3)\n    d > 2\n  }))\n  if b.2 { b.0 } else { b.1 }\n}\n";
    let (normal, _) = both(src, "f");
    // `xs[i]` is taken before the `&&` whose right operand has effects (R2).
    has(&normal, "  let a: U32 = 0:U32\n  a = i\n  let __t: U32 = xs[i]\n  let b: (U32, U32, Bool) = (__t, a, (c && {");
    let src = "pub fn f(x: U32, c: Bool) -> U32 {\n  var t = x\n  let p = (t, if c { bump(inout t) } else { 0 })\n  p.0 + p.1\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = t\n  let __t: U32 = if c {");
}

/// E1 (R2): a node of effects takes a child whose effects remain once it is
/// walked, at a root too; a base so taken is named (an `Alias`), not copied.
#[test]
fn a_node_of_effects_takes_a_child_whose_effects_remain() {
    let src = "pub fn f(p: P, x: U32, z: U32) -> U32 {\n  let v = first(p, 10 / z)\n  let w = x + 10 / z\n  v + w\n}\n";
    let (normal, before) = both(src, "f");
    has(&before, "  let v: U32 = t.first(p, (10:U32 / z))\n");
    has(&normal, "  let __t: U32 = (10:U32 / z)\n  let v: U32 = t.first(p, __t)\n");
    has(&normal, "  let __t: U32 = (10:U32 / z)\n  let w: U32 = (x + __t)\n  (v + w)\n}");
    let src =
        "pub fn f(xs: [U32; 4], g: [[U32; 3]; 3], i: U32, j: U32) -> U32 {\n  let a = xs[i - 1]\n  a + g[i][j]\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = (i - 1:U32)\n  let a: U32 = xs[__t]\n");
    has(&normal, "  alias __r: [U32; 3] = g[i]\n  let __t: U32 = __r[j]\n  (a + __t)\n}");
}

/// E2 (R2): before a child with effects, a pure node takes the earlier
/// children whose effects remain, scalars of a literal at a destination too.
#[test]
fn a_pure_node_takes_the_effects_before_a_child_with_effects() {
    let src =
        "pub fn f(xs: [U32; 4], ys: [U32; 4], i: U32, j: U32) -> U32 {\n  let b = (xs[i], ys[j])\n  b.0 + b.1\n}\n";
    let (normal, before) = both(src, "f");
    has(&before, "  let b: (U32, U32) = (xs[i], ys[j])\n");
    has(&normal, "  let __t: U32 = xs[i]\n  let b: (U32, U32) = (__t, ys[j])\n");
}

/// L1: what is counted is the effects left in the tree once it is walked:
/// an element whose call went to a temporary has none, and is not taken
/// (nor copied) before the next one.
#[test]
fn an_element_whose_effects_went_out_is_not_taken() {
    let src = "pub fn f(a: P, x: U32) -> U32 {\n  var k = x\n  let ps = [(a, bump(inout k)), (a, bump(inout k))]\n  ps[0].1 + ps[1].1 + k\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  let __t: U32 = t.bump(inout k)\n  let __t: U32 = t.bump(inout k)\n  let ps: [(t.P, U32); 2] = [(a, __t), (a, __t)]\n",
    );
    assert!(!normal.contains("let __t: (t.P, U32)"), "{normal}");
}

/// The hole 1 of the review of U7a2: an aggregate element of a literal at a
/// destination (of a `let`, of the end of a function) is not taken before a
/// later element with effects, only before one that puts statements out
/// (there, by R2: `a / b` goes out before the call, so `mkp(a)` before it).
#[test]
fn an_aggregate_element_at_a_destination_is_taken_only_before_statements() {
    let src = "pub struct Q {\n  x: P,\n  y: P,\n  n: U32,\n}\npub fn f(a: U32, b: U32) -> U32 {\n  let q = Q { x: mkp(a), y: mkp(b), n: 3 }\n  let r = [mkp(a), mkp(b)]\n  let s = (a / b, mkp(a))\n  q.n + r[0].a + s.0\n}\npub fn g(a: U32, b: U32) -> [P; 2] {\n  [mkp(a), mkp(b)]\n}\npub fn h(a: U32, b: U32) -> [P; 2] {\n  [mkp(a), mkp(a / b)]\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  let q: t.Q = t.Q { x: t.mkp(a), y: t.mkp(b), n: 3:U32 }\n  let r: [t.P; 2] = [t.mkp(a), t.mkp(b)]\n",
    );
    has(&normal, "  let __t: U32 = (a / b)\n  let s: (U32, t.P) = (__t, t.mkp(a))\n");
    let (normal, _) = both(src, "g");
    has(&normal, "  [t.mkp(a), t.mkp(b)]\n}");
    let (normal, _) = both(src, "h");
    has(&normal, "  let __t: t.P = t.mkp(a)\n  let __t: U32 = (a / b)\n  [__t, t.mkp(__t)]\n}");
    // Nested: a literal with two calls puts nothing out; one whose element
    // does takes the earlier elements, outer ones first.
    let src = "pub struct W {\n  big: P,\n  vs: [P; 2],\n}\npub fn f(a: U32, b: U32) -> U32 {\n  let w = W { big: mkp(a), vs: [mkp(a), mkp(b)] }\n  let v = W { big: mkp(a), vs: [mkp(b), mkp(a / b)] }\n  w.big.a + v.big.a\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let w: t.W = t.W { big: t.mkp(a), vs: [t.mkp(a), t.mkp(b)] }\n");
    has(
        &normal,
        "  let __t: t.P = t.mkp(a)\n  let __t: t.P = t.mkp(b)\n  let __t: U32 = (a / b)\n  let v: t.W = t.W { big: __t, vs: [__t, t.mkp(__t)] }\n",
    );
}

/// The hole 3 of the review of U7a2: the base of a place taken is named
/// whatever its type, a `Buf` too (a handle is not copied).
#[test]
fn a_base_taken_is_named_whatever_its_type() {
    let src = "pub fn f(n: U32, i0: U32) -> F32 uses {Alloc} {\n  var bs: [Buf[F32]; 2] = [Buf.zeroed(n), Buf.zeroed(n)]\n  var i = i0\n  bs[i - 1][bump(inout i) % n]\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = (i - 1:U32)\n  alias __r: Buf[F32] = bs[__t]\n  let __t: U32 = t.bump(inout i)\n");
    assert!(!normal.contains("let __t: Buf[F32] = bs"), "{normal}");
}

/// The H1 and M1 of the review of U7a2a (C1): an aggregate element at a
/// destination before a later child taken is taken with it, first (`ps[i]`
/// is checked before `xs[j]`); one after the last taken stays. A literal
/// that is an argument is no destination: its aggregate element is taken
/// as a scalar is, before the later element with effects.
#[test]
fn an_aggregate_element_at_a_destination_is_taken_before_a_later_child_taken() {
    let src = "fn peek(t: (P, U32)) -> U32 {\n  t.1\n}\npub fn f(ps: [P; 2], xs: [U32; 2], i: U32, j: U32, k: U32) -> U32 {\n  let t = (ps[i], xs[j], ps[k], xs[k])\n  let u = (ps[i], ps[j], xs[k])\n  t.1 + u.2 + peek((ps[i], xs[j]))\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  alias __r: t.P = ps[i]\n  let __t: U32 = xs[j]\n  let t: (t.P, U32, t.P, U32) = (__r, __t, ps[k], xs[k])\n",
    );
    has(&normal, "  let u: (t.P, t.P, U32) = (ps[i], ps[j], xs[k])\n");
    has(&normal, "  alias __r: t.P = ps[i]\n  let __t: (t.P, U32) = (__r, xs[j])\n");
}

/// The right operand of a `Logic`, not walked (U7a3), is counted: an earlier
/// sibling with effects is taken before a `&&` whose right operand has them.
#[test]
fn the_effects_of_the_right_operand_of_a_logic_are_counted() {
    let src = "pub fn f(xs: [U32; 4], i: U32, c: Bool) -> Bool {\n  let b = (xs[i], c && xs[i + 1] > 2)\n  b.1\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = xs[i]\n  let b: (U32, Bool) = (__t, (c && (xs[(i + 1:U32)] > 2:U32)))\n");
    // Its left operand before it, and the `&&` (walked, or not) before a
    // later sibling.
    let src = "pub fn f(xs: [U32; 4], i: U32, j: U32, c: Bool) -> Bool {\n  let a = xs[i] > 2 && xs[j] > 3\n  let b = (c && xs[i] > 2, xs[j])\n  let d = (xs[i] > 2 && xs[j] > 3, xs[0 + i])\n  a && b.0 && d.0\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: Bool = (xs[i] > 2:U32)\n  let a: Bool = (__t && (xs[j] > 3:U32))\n");
    has(&normal, "  let __t: Bool = (c && (xs[i] > 2:U32))\n  let b: (Bool, U32) = (__t, xs[j])\n");
    has(
        &normal,
        "  let __t: Bool = (xs[i] > 2:U32)\n  let __t: Bool = (__t && (xs[j] > 3:U32))\n  let __t: U32 = (0:U32 + i)\n  let d: (Bool, U32) = (__t, xs[__t])\n",
    );
}

/// G5: the indices of a place an `Alias` names are the children of one node
/// (a call that writes goes out of the index, R1).
#[test]
fn the_indices_of_the_place_of_an_alias_are_walked() {
    let src = "fn zero(inout xs: [Span[U8]; 2]) {\n  xs[0].fill!(0)\n}\npub fn f(inout ws: [[[U8; 2]; 2]; 2]) {\n  var i: U32 = 0\n  zero(inout ws[bump(inout i) % 2])\n}\n";
    let (normal, before) = both(src, "f");
    has(&before, "  alias inout __planar: [[U8; 2]; 2] = ws[known (t.bump(inout i) % 2:U32)]\n");
    has(&normal, "  let __t: U32 = t.bump(inout i)\n  alias inout __planar: [[U8; 2]; 2] = ws[known (__t % 2:U32)]\n");
}

/// Not yet normalized (U7a2b, U7a3): of two effects or more, the inside of
/// the right operand of `&&`, the condition of a `while` and the index of a
/// place assigned keep their forms.
#[test]
fn the_positions_left_for_later_keep_two_effects() {
    let src = "pub fn f(xs: [U32; 30], i: U32, j: U32, c: Bool) -> U32 {
  var ys: [U32; 30] = [0; 30]
  var k = i
  let a = c && xs[i] + xs[j] > 3
  while xs[k] + xs[j] < 20 {
    k = k + 1
  }
  ys[xs[i] + xs[j]] = 1
  if a { k } else { ys[1] }
}
";
    let (normal, before) = both(src, "f");
    assert_eq!(normal, before);
    has(&normal, "  ys[(xs[i] + xs[j])] = 1:U32\n");
}

/// Not yet normalized (U7a2, U7a3): the right operand of `&&`, the condition
/// of a `while` and the index of a place assigned keep their forms.
#[test]
fn the_positions_left_for_later_are_kept() {
    let src = "pub fn f(x: U32, c: Bool) -> U32 {
  var k = x
  var xs: [U32; 30] = [0; 30]
  let a = c && bump(inout k) > 3
  assert a || !a
  while bump(inout k) < 20 {
  }
  xs[bump(inout k) % 30] = 1
  k + xs[0]
}
";
    let (normal, before) = both(src, "f");
    assert_eq!(normal, before);
    has(&normal, "  let a: Bool = (c && (t.bump(inout k) > 3:U32))\n");
}

/// A block of `()` as a statement leaves its statements, and no `()` (the
/// lowering of the source flattens one itself, so the block is put in).
#[test]
fn a_block_statement_leaves_no_unit() {
    let src = "pub fn f(x: U32) -> U32 {\n  var k = x\n  k = k + 1\n  k\n}\n";
    let mut m = core(&format!("{HEAD}{src}"));
    let f = m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f");
    let body = f.body.as_mut().expect("a body");
    let assign = body.stmts.remove(1);
    let span = assign.span;
    let block = Expr::new(Types::UNIT, span, ExprKind::Block(Block { stmts: vec![assign], value: None }));
    body.stmts.insert(1, Stmt { span, kind: StmtKind::Expr(block) });
    crate::normalize::normalize(&m.tys, f);
    has(&plain(&dump_item(&m, "t.f")), "  let k: U32 = x\n  k = (k + 1:U32)\n  k\n}");
}

/// A flattened block that leaves (W8-03's (D)): the rest of its statement
/// and of the blocks it is inline in is not reached, up to the block that
/// opens (the arm), and is dropped; what follows the arm is kept.
#[test]
fn what_follows_a_block_that_leaves_is_dropped_up_to_the_arm() {
    let src = "pub fn f(x: U32, c: Bool) -> U32 {\n  var k = x\n  if c {\n    let y = k + 1\n    k = y\n  }\n  k\n}\n";
    let mut m = core(&format!("{HEAD}{src}"));
    let f = m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f");
    let param = f.params[0].local;
    let body = f.body.as_mut().expect("a body");
    let StmtKind::If(_, arm, _) = &mut body.stmts[1].kind else { panic!("an if: {:?}", body.stmts[1]) };
    let StmtKind::Let(_, Expr { kind: ExprKind::Binary { rhs, .. }, .. }) = &mut arm.stmts[0].kind else {
        panic!("a let of a sum: {:?}", arm.stmts[0])
    };
    // `k + { { return x } }`: a block that leaves, inline in another.
    let (ty, span) = (rhs.ty, rhs.span);
    let x = Expr::new(ty, span, ExprKind::Local(param));
    let leave = Block { stmts: vec![Stmt { span, kind: StmtKind::Return(Some(x)) }], value: None };
    let inner = Expr::new(ty, span, ExprKind::Block(leave));
    **rhs = Expr::new(ty, span, ExprKind::Block(Block { stmts: vec![], value: Some(Box::new(inner)) }));
    crate::normalize::normalize(&m.tys, f);
    let text = plain(&dump_item(&m, "t.f"));
    has(&text, "  if c {\n    return x\n  }\n  k\n}");
    assert!(!text.contains("let y") && !text.contains("k = y"), "{text}");
}

/// The condition of an `if` at an operand leaves: the `if` is not reached,
/// so no temporary holds it.
#[test]
fn an_if_whose_condition_leaves_is_not_held() {
    let src = "pub fn f(x: U32, c: Bool) -> U32 {\n  let y = x + (if c { 1 } else { 2 })\n  y\n}\n";
    let mut m = core(&format!("{HEAD}{src}"));
    let f = m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f");
    let param = f.params[0].local;
    let body = f.body.as_mut().expect("a body");
    // The `if` the stage put out (`let __t = if c …`) back at the operand.
    let StmtKind::Let(_, mut iff) = body.stmts.remove(0).kind else { panic!("a let: {:?}", body.stmts) };
    let StmtKind::Let(_, Expr { kind: ExprKind::Binary { rhs, .. }, .. }) = &mut body.stmts[0].kind else {
        panic!("a let of a sum: {:?}", body.stmts[0])
    };
    let ExprKind::IfExpr { cond, .. } = &mut iff.kind else { panic!("an if: {iff:?}") };
    let (ty, span) = (cond.ty, cond.span);
    let x = Expr::new(iff.ty, span, ExprKind::Local(param));
    let leave = Block { stmts: vec![Stmt { span, kind: StmtKind::Return(Some(x)) }], value: None };
    **cond = Expr::new(ty, span, ExprKind::Block(leave));
    **rhs = iff;
    crate::normalize::normalize(&m.tys, f);
    let text = plain(&dump_item(&m, "t.f"));
    has(&text, "{\n  return x\n}");
}
