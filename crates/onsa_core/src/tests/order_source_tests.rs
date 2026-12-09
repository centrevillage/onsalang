//! W8-03 U7a1: the normal form of the order (`order/`) on forms of a
//! source, R1 and R3. A function of a source is dumped lowered with the
//! stage and without it (`LowerOptions::skip_normalize`); the numbers of the
//! locals (`@4`) are left out of the text, so each temporary reads `__t` and
//! each alias `__r`.

use super::{core, failure_text, package};
use crate::ir::*;
use crate::{LowerOptions, dump_item, lower_with};

/// [`crate::order::normalize`] on the function `t.f` of `m` again, of a
/// Core made by hand: its body and the locals it adds.
fn normalize_f(m: &mut Module) {
    let i = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
    let (body, locals) = super::normalized_body(m, &m.fns[i]).unwrap_or_else(|h| panic!("{h}"));
    m.fns[i].body = body;
    m.fns[i].locals.extend(locals);
}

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
    // The literal read as a place goes to a `let` after the call it holds (N6).
    has(
        &normal,
        "  let __t: t.P = q\n  let __t: U32 = t.touch(inout q)\n  let __t: t.P = t.P { a: __t, b: q.1 }\n  __eq.N3_t.P(__t, __t)\n}",
    );
}

/// A place taken before a child is copied when a later sibling of the child
/// writes it: an alias would be read after the write (V-21). Named before
/// the child (its check first), it is copied before the sibling.
#[test]
fn what_a_later_sibling_writes_is_copied() {
    let src = "fn clobber(inout ps: [P; 2]) -> U32 {\n  ps[1] = P { a: 9, b: 9 }\n  0\n}\npub fn f(i: U32) -> U32 {\n  var k = i\n  var ps = [P { a: 1, b: 1 }, P { a: 2, b: 2 }]\n  let t = (ps[i], bump(inout k), clobber(inout ps))\n  t.0.a + t.1\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  alias __r: t.P = ps[i]\n  let __t: U32 = t.bump(inout k)\n  let __t: t.P = __r\n  let __t: U32 = t.clobber(inout ps)\n",
    );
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
    let (normal, _) = both(src, "f.__tick");
    assert!(!normal.contains("alias"), "{normal}");
    has(&normal, "t.g2.__tick(inout s.1, __value)");
}

/// A write to a local a child declares is not seen by its siblings: it takes
/// none of them; a write to one declared before it is (its read is taken).
#[test]
fn a_write_to_a_local_declared_inside_is_not_seen_out_of_it() {
    let src = "pub fn f(xs: [U32; 3], i: U32, c: Bool) -> U32 {\n  let b = (xs[i], {\n    var a = 0\n    a = i\n    a\n  }, c && ({\n    var d = i\n    set_to(inout d, 3)\n    d > 2\n  }))\n  if b.2 { b.0 } else { b.1 }\n}\n";
    let (normal, _) = both(src, "f");
    // `xs[i]` is taken before the `&&` whose right operand has effects (R2),
    // made an `if` (R4): `d` is written in its arm.
    has(
        &normal,
        "  let a: U32 = 0:U32\n  a = i\n  let __t: U32 = xs[i]\n  let __t: Bool = if c {\n    let d: U32 = i\n",
    );
    has(&normal, "  let b: (U32, U32, Bool) = (__t, a, __t)\n");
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
/// is checked before `xs[j]`), named, not copied; an element is a child as
/// a scalar is (D2 of W8-03), so `ps[k]` is named before the check of
/// `xs[k]`, and the last stays. A literal that is an argument is no
/// destination: its aggregate element is taken as a scalar is, before the
/// later element with effects, and the literal goes to a `let` whole.
#[test]
fn an_aggregate_element_at_a_destination_is_taken_before_a_later_child_taken() {
    let src = "fn peek(t: (P, U32)) -> U32 {\n  t.1\n}\npub fn f(ps: [P; 2], xs: [U32; 2], i: U32, j: U32, k: U32) -> U32 {\n  let t = (ps[i], xs[j], ps[k], xs[k])\n  let u = (ps[i], ps[j], xs[k])\n  t.1 + u.2 + peek((ps[i], xs[j]))\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  alias __r: t.P = ps[i]\n  let __t: U32 = xs[j]\n  alias __r: t.P = ps[k]\n  let t: (t.P, U32, t.P, U32) = (__r, __t, __r, xs[k])\n",
    );
    has(&normal, "  alias __r: t.P = ps[i]\n  alias __r: t.P = ps[j]\n  let u: (t.P, t.P, U32) = (__r, __r, xs[k])\n");
    has(&normal, "  alias __r: t.P = ps[i]\n  let __t: (t.P, U32) = (__r, xs[j])\n");
    assert!(!normal.contains("let __t: t.P"), "{normal}");
}

/// The right operand of a `Logic` is counted: an earlier sibling with
/// effects is taken before a `&&` whose right operand has them (an `if` once
/// it puts statements out, R4).
#[test]
fn the_effects_of_the_right_operand_of_a_logic_are_counted() {
    let src = "pub fn f(xs: [U32; 4], i: U32, c: Bool) -> Bool {\n  let b = (xs[i], c && xs[i + 1] > 2)\n  b.1\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  let __t: U32 = xs[i]\n  let __t: Bool = if c {\n    let __t: U32 = (i + 1:U32)\n    (xs[__t] > 2:U32)\n",
    );
    has(&normal, "  let b: (U32, Bool) = (__t, __t)\n");
    // Its left operand before it, and the `&&` before a later sibling.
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
    normalize_f(&mut m);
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
    normalize_f(&mut m);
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
    normalize_f(&mut m);
    let text = plain(&dump_item(&m, "t.f"));
    has(&text, "{\n  return x\n}");
}

/// W8-03 U7a2b: the types and functions of the assignments.
const ASSIGN: &str = "pub struct W {
  p: P,
  cells: [C; 3],
}
pub struct C {
  vals: [U32; 3],
}
fn bmk(inout k: U32, a: U32) -> P {
  k = k + 1
  P { a: a, b: a }
}
fn clobber(inout qs: [P; 3]) -> U32 {
  qs[0] = P { a: 7, b: 7 }
  1
}
";

/// The function `t.<name>` of `src` after [`ASSIGN`], normalized.
fn normal(src: &str, name: &str) -> String {
    both(&format!("{ASSIGN}{src}"), name).0
}

/// S-1264's P1 and P2: the value is taken first when its effects remain
/// and the place has a check; not when it is pure (it is made where it
/// goes), nor when the place is known in range (the `k + i` of the call is
/// taken by E1 only).
#[test]
fn the_value_is_taken_when_its_effects_remain_before_a_check() {
    let src = "pub fn f(i: U32, k: U32) -> U32 {
  var ps = [P { a: 1, b: 1 }; 3]
  ps[i] = mkp(k)
  ps[i] = P { a: k, b: 2 }
  for j in 0..<3 {
    ps[j] = mkp(k + j)
  }
  ps[0].a
}
";
    let normal = normal(src, "f");
    has(&normal, "  let __t: t.P = t.mkp(k)\n  ps[i] = __t\n  ps[i] = t.P { a: k, b: 2:U32 }\n");
    has(&normal, "    let __t: U32 = (k + j)\n    ps[known j] = t.mkp(__t)\n");
}

/// The supplement of S-1264 (§3.5): a pure value that reads what an index
/// writes is taken first (the old `k`); a value that writes what an index
/// reads too, of a place with no check or effects (`k % 30` reads the new
/// `k`), or with a check (`j` is read after `bmk` writes it).
#[test]
fn the_value_is_taken_when_an_index_writes_what_it_reads_or_reads_what_it_writes() {
    let src = "pub fn f(x: U32) -> U32 {
  var ys: [U32; 30] = [0; 30]
  var k = x
  ys[bump(inout k) % 30] = k
  ys[k % 30] = bump(inout k)
  var ps = [P { a: 1, b: 1 }; 3]
  var j = x % 3
  ps[j] = bmk(inout j, 3)
  ys[0] + ps[0].a
}
";
    let normal = normal(src, "f");
    has(&normal, "  let __t: U32 = k\n  let __t: U32 = t.bump(inout k)\n  ys[known (__t % 30:U32)] = __t\n");
    has(&normal, "  let __t: U32 = t.bump(inout k)\n  ys[known (k % 30:U32)] = __t\n");
    has(&normal, "  let __t: t.P = t.bmk(inout j, 3:U32)\n  ps[j] = __t\n");
}

/// W8-03's (D): a value taken that is a place of an aggregate is named, not
/// copied (of the root of the place too, which V-21 passes), unless an index
/// writes it; a form of statements goes to a `Let` (one with no effects
/// stays), a scalar too.
#[test]
fn a_value_taken_is_named_unless_an_index_writes_it() {
    let src = "pub fn f(x: U32, qs: [P; 3], c: Bool) -> U32 {
  var ps = [P { a: 1, b: 1 }; 3]
  var k = x
  ps[bump(inout k) % 3] = qs[k]
  var rs = [P { a: 1, b: 1 }; 3]
  ps[clobber(inout rs) + x] = rs[0]
  ps[x] = ps[k]
  ps[k] = if c { mkp(x) } else { qs[1] }
  ps[x] = if c { qs[0] } else { qs[1] }
  var ys: [U32; 4] = [0; 4]
  ys[x] = 100 / k
  ps[0].a + ys[0]
}
";
    let normal = normal(src, "f");
    has(&normal, "  alias __r: t.P = qs[k]\n  let __t: U32 = t.bump(inout k)\n  ps[known (__t % 3:U32)] = __r\n");
    has(
        &normal,
        "  let __t: t.P = rs[known 0:U32]\n  let __t: U32 = t.clobber(inout rs)\n  let __t: U32 = (__t + x)\n  ps[__t] = __t\n",
    );
    has(&normal, "  alias __r: t.P = ps[k]\n  ps[x] = __r\n");
    has(
        &normal,
        "  let __t: t.P = if c {\n    t.mkp(x)\n  } else {\n    qs[known 1:U32]\n  }\n  ps[k] = __t\n  ps[x] = if c {\n",
    );
    has(&normal, "  let __t: U32 = (100:U32 / k)\n  ys[x] = __t\n");
}

/// W8-03's (B), its (B-ii): a literal that reads the place assigned goes
/// through a `Let`, whatever its effects; one that does not is made where
/// it goes.
#[test]
fn a_literal_that_reads_the_place_assigned_goes_through_a_let() {
    let src = "pub fn f(inout w: W, x: U32) {\n  w.p = P { a: w.p.b, b: w.p.a }\n  w.p = P { a: x, b: w.cells[0].vals[1] }\n}\n";
    let normal = normal(src, "f");
    has(&normal, "  let __t: t.P = t.P { a: w.0.1, b: w.0.0 }\n  w.0 = __t\n");
    has(&normal, "  w.0 = t.P { a: x, b: w.1[known 0:U32].0[known 1:U32] }\n");
}

/// The place assigned, step by step: a prefix whose check remains before
/// a check is named (E1), through a field too; before an index that writes
/// (E2); and before an index that writes what an index of it reads (R3 (b),
/// R-534's side that writes: `k` is read before `bump`). An index whose
/// effects remain before the check is taken (E1).
#[test]
fn the_place_assigned_is_walked_step_by_step() {
    let src = "pub fn f(inout w: W, x: U32, i: U32, j: U32, xs: [U32; 4]) -> U32 {
  w.cells[i].vals[j] = x
  var g: [[U32; 3]; 3] = [[0; 3]; 3]
  var k = x
  g[k][bump(inout k) % 3] = 5
  g[i][bump(inout k) % 3] = 6
  g[k % 3][bump(inout k) % 3] = 7
  var ys: [U32; 30] = [0; 30]
  ys[xs[i] + xs[j]] = 1
  g[0][0] + ys[0]
}
";
    let normal = normal(src, "f");
    has(&normal, "  alias inout __r: [U32; 3] = w.1[i].0\n  __r[j] = x\n");
    has(
        &normal,
        "  alias inout __r: [U32; 3] = g[k]\n  let __t: U32 = t.bump(inout k)\n  __r[known (__t % 3:U32)] = 5:U32\n",
    );
    has(
        &normal,
        "  alias inout __r: [U32; 3] = g[i]\n  let __t: U32 = t.bump(inout k)\n  __r[known (__t % 3:U32)] = 6:U32\n",
    );
    has(
        &normal,
        "  alias inout __r: [U32; 3] = g[known (k % 3:U32)]\n  let __t: U32 = t.bump(inout k)\n  __r[known (__t % 3:U32)] = 7:U32\n",
    );
    has(&normal, "  let __t: U32 = xs[i]\n  let __t: U32 = xs[j]\n  let __t: U32 = (__t + __t)\n  ys[__t] = 1:U32\n");
}

/// G5: the place an `Alias` names is walked as the place assigned, step by
/// step: its prefix is named before an index that writes, written through
/// as the alias is.
#[test]
fn the_place_of_an_alias_is_walked_step_by_step() {
    let src = "fn zero(inout xs: [Span[U8]; 2]) {\n  xs[0].fill!(0)\n}\npub fn f(inout ws: [[[[U8; 2]; 2]; 2]; 2], i: U32) {\n  var k: U32 = i\n  zero(inout ws[k][bump(inout k) % 2])\n}\n";
    let (normal, before) = both(src, "f");
    has(&before, "  alias inout __planar: [[U8; 2]; 2] = ws[k][known (t.bump(inout k) % 2:U32)]\n");
    has(
        &normal,
        "  alias inout __r: [[[U8; 2]; 2]; 2] = ws[k]\n  let __t: U32 = t.bump(inout k)\n  alias inout __planar: [[U8; 2]; 2] = __r[known (__t % 2:U32)]\n",
    );
}

const VIEWS: &str = "fn fill1(inout xs: Span[U8]) {
  xs.fill!(1)
}
fn put12(inout xs: [Span[U8]; 2]) {
  xs[0].fill!(1)
  xs[1].fill!(2)
}
fn sum2(xs: [Span[U8]; 2]) -> U32 {
  (xs[0][0] as U32) + (xs[1][0] as U32)
}
";

/// What an `inout` argument writes through (`walk::written_kids`): under a
/// slice, a span and a planar literal, the base of a place is named to be
/// written; the range of a slice is read, its bases named to be read.
#[test]
fn the_base_under_a_view_of_an_inout_argument_is_written_through() {
    let src = "pub fn f(inout ws: [[[U8; 4]; 2]; 2], ns: [[U32; 2]; 2], i: U32, j: U32) {
  fill1(inout ws[i][j].slice(ns[i][j], 3))
}
pub fn g(inout ws: [[[U8; 2]; 2]; 2], inout vs: [[[U8; 2]; 2]; 2], i: U32, j: U32) {
  put12(inout [ws[i][j], vs[j][i]])
}
";
    let f = normal(&format!("{VIEWS}{src}"), "f");
    has(&f, "  alias inout __r: [[U8; 4]; 2] = ws[i]\n  let __t: Span[U8] = span(__r[j])\n");
    has(&f, "  alias __r: [U32; 2] = ns[i]\n  let __t: U32 = __r[j]\n");
    assert_eq!(f.matches("alias inout").count(), 1, "{f}");
    let g = normal(&format!("{VIEWS}{src}"), "g");
    has(&g, "  alias inout __r: [[U8; 2]; 2] = ws[i]\n  let __t: Span[U8] = span(__r[j])\n");
    has(&g, "  alias inout __r: [[U8; 2]; 2] = vs[j]\n");
    assert!(!g.contains("alias __r"), "{g}");
}

/// A planar argument of a place with an index is named once by the
/// lowering, written through when it is `inout` and read when borrowed
/// (R-433): one check of each index, not one an element.
#[test]
fn a_planar_argument_of_a_place_with_an_index_is_named_once() {
    let src = "pub fn f(inout ws: [[[[U8; 2]; 2]; 2]; 2], i: U32, j: U32) -> U32 {
  put12(inout ws[i][j])
  sum2(ws[j][i])
}
";
    let (normal, before) = both(&format!("{VIEWS}{src}"), "f");
    has(&before, "  alias inout __planar: [[U8; 2]; 2] = ws[i][j]\n");
    has(&before, "  alias __planar: [[U8; 2]; 2] = ws[j][i]\n");
    has(
        &normal,
        "  alias inout __r: [[[U8; 2]; 2]; 2] = ws[i]\n  alias inout __planar: [[U8; 2]; 2] = __r[j]\n  t.put12(inout [span(__planar[known 0:U32]), span(__planar[known 1:U32])])\n",
    );
    // The borrowed literal is read as a place, so it goes to a `let` (N6), its spans as they were.
    has(
        &normal,
        "  alias __r: [[[U8; 2]; 2]; 2] = ws[j]\n  alias __planar: [[U8; 2]; 2] = __r[i]\n  let __t: [Span[U8]; 2] = [span(__planar[known 0:U32]), span(__planar[known 1:U32])]\n  t.sum2(__t)\n",
    );
    assert_eq!(normal.matches("let __t").count(), 1, "{normal}");
}

/// S-1264's P1 and P4: the third condition of the value taken (it writes
/// what an index reads) is of what stays of it once walked. A child that
/// writes goes out by R1 first, and what stays reads its temporary: the
/// literal and the sum are made where they go, with no `Let` of their own.
#[test]
fn a_value_whose_child_writes_what_an_index_reads_is_not_taken_whole() {
    let src = "pub fn f() -> U32 {
  var ps: [P; 4] = [P { a: 0, b: 0 }; 4]
  var ys: [U32; 8] = [0; 8]
  var k: U32 = 0
  ps[k % 4] = P { a: bump(inout k), b: 1 }
  ys[k % 8] = 1 + bump(inout k)
  ys[1] + ps[1].a
}
";
    let normal = normal(src, "f");
    has(&normal, "  let __t: U32 = t.bump(inout k)\n  ps[known (k % 4:U32)] = t.P { a: __t, b: 1:U32 }\n");
    has(&normal, "  let __t: U32 = t.bump(inout k)\n  ys[known (k % 8:U32)] = (1:U32 + __t)\n");
    assert_eq!(normal.matches("let __t").count(), 2, "{normal}");
}

/// R3 (b) of the place assigned: once a prefix is named, the indices it read
/// are evaluated in its `Alias`, so a later index that writes what they read
/// names nothing more (one alias of `g[k]`).
#[test]
fn the_indices_of_a_prefix_named_are_not_read_again() {
    let src = "pub fn f(i: U32) -> U32 {
  var g: [[[U32; 3]; 3]; 3] = [[[0; 3]; 3]; 3]
  var k: U32 = i
  g[k][bump(inout k) % 3][bump(inout k) % 3] = 5
  g[0][1][2]
}
";
    let normal = normal(src, "f");
    has(&normal, "  alias inout __r: [[U32; 3]; 3] = g[k]\n  let __t: U32 = t.bump(inout k)\n");
    assert_eq!(normal.matches("alias").count(), 1, "{normal}");
}

/// S-1264's P1 with an index that acts (the H1 of the
/// review of U7a2b): the value whose effects remain is taken before an index
/// with an effect and no check (§3.5: `log(inout l, 2)` first, 221 at the
/// end), of another place too, and before an index that writes by an
/// assignment alone; a prefix whose check remains is named before such an
/// index; a prefix whose index is known but has an effect that remains is
/// named before a later check (`rem |= r`).
#[test]
fn the_value_and_a_prefix_are_taken_before_an_index_that_acts() {
    let src = "fn log(inout l: U32, d: U32) -> U32 {
  l = l * 10 + d
  d
}
pub fn f() -> U32 {
  var ys: [U32; 4] = [0; 4]
  var l: U32 = 0
  var m: U32 = 0
  ys[log(inout l, 1) % 4] = log(inout l, 2)
  ys[log(inout l, 1) % 4] = log(inout m, 2)
  var x: U32 = 0
  ys[({ x = 10
        0 }) % 4] = log(inout m, 3)
  ys[1] * 100 + l + x
}
pub fn h(i: U32, z: U32, j: U32, v: U32) -> U32 {
  var g: [[U32; 4]; 4] = [[0; 4]; 4]
  var x: U32 = 0
  g[i][({ x = 10
          0 }) % 4] = 7
  g[(10 / z) % 4][j] = v
  g[0][0] + x
}
";
    let f = normal(src, "f");
    has(
        &f,
        "  let __t: U32 = t.log(inout l, 2:U32)\n  let __t: U32 = t.log(inout l, 1:U32)\n  ys[known (__t % 4:U32)] = __t\n",
    );
    has(
        &f,
        "  let __t: U32 = t.log(inout m, 2:U32)\n  let __t: U32 = t.log(inout l, 1:U32)\n  ys[known (__t % 4:U32)] = __t\n",
    );
    has(&f, "  let __t: U32 = t.log(inout m, 3:U32)\n  x = 10:U32\n  ys[known (0:U32 % 4:U32)] = __t\n");
    let h = normal(src, "h");
    has(&h, "  alias inout __r: [U32; 4] = g[i]\n  x = 10:U32\n  __r[known (0:U32 % 4:U32)] = 7:U32\n");
    has(&h, "  alias inout __r: [U32; 4] = g[known ((10:U32 / z) % 4:U32)]\n  __r[j] = v\n");
}

/// A prefix whose index leaves (a Core made by hand: sema rejects the
/// source, E0503): what follows in the place is not reached, so nothing is
/// named after the `return`, and the value that leaves drops its place: a
/// value that is a place of an aggregate whose index leaves (`g[j] =
/// g[{ return x }]`) is not named either.
#[test]
fn a_place_whose_index_leaves_names_nothing_after_it() {
    let src = "pub fn f(x: U32, i: U32, j: U32) -> U32 {\n  var g: [[U32; 3]; 3] = [[0; 3]; 3]\n  g[0][0] = x\n  g[i][j]\n}\n";
    for case in 0..3 {
        let mut m = core(&format!("{HEAD}{src}"));
        let row = m.tys.intern(TyKind::Array(Types::U32, 3));
        let f = m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f");
        let id = |name: &str| LocalId(f.locals.iter().position(|l| l.name == name).expect("a local") as u32);
        let (g, x, j, span) = (id("g"), id("x"), id("j"), f.span);
        let local = |l: LocalId, ty| Expr::new(ty, span, ExprKind::Local(l));
        let leave = || {
            let stmts = vec![Stmt { span, kind: StmtKind::Return(Some(local(x, Types::U32))) }];
            Expr::new(Types::U32, span, ExprKind::Block(Block { stmts, value: None }))
        };
        let at = |b, i| Place::Index(Box::new(b), Box::new(i), span, Bounds::Checked);
        let p = match case {
            0 => at(at(Place::Local(g), leave()), local(j, Types::U32)),
            _ => at(at(Place::Local(g), local(x, Types::U32)), local(j, Types::U32)),
        };
        let (p, value) = match case {
            2 => {
                let (base, index) = (Box::new(local(g, f.locals[g.0 as usize].ty)), Box::new(leave()));
                let row_of = Expr::new(row, span, ExprKind::Index { base, index, bounds: Bounds::Checked });
                (at(Place::Local(g), local(j, Types::U32)), row_of)
            }
            1 => (p, leave()),
            _ => (p, local(x, Types::U32)),
        };
        let body = f.body.as_mut().expect("a body");
        body.stmts[1] = Stmt { span, kind: StmtKind::Assign(p, value) };
        normalize_f(&mut m);
        let text = plain(&dump_item(&m, "t.f"));
        has(&text, "  return x\n}");
        assert!(!text.contains("alias") && !text.contains("g[x]"), "{text}");
    }
}

/// R-538 (U7a2c): before a call, an earlier sibling is taken by the places
/// its callee writes (`writes.rs`), not the whole of its `inout` argument:
/// `v.b` and `q.p` read before a call that writes `v.a` and `q.n` stay in
/// the tree; `v.a` and `q.p` read before one that writes them (through a
/// callee of the callee too) are taken first, `q.p` copied.
#[test]
fn a_sibling_is_taken_by_what_the_callee_writes() {
    let src = "pub fn f(p: P) -> U32 {\n  var v = p\n  let r = v.b + touch(inout v)\n  let s = v.a + touch(inout v)\n  r + s\n}\n";
    let (normal, before) = both(src, "f");
    has(&before, "let r: U32 = (v.1 + t.touch(inout v))");
    has(&normal, "  let __t: U32 = t.touch(inout v)\n  let r: U32 = (v.1 + __t)\n");
    has(&normal, "  let __t: U32 = v.0\n  let __t: U32 = t.touch(inout v)\n  let s: U32 = (__t + __t)\n");
    let q = "pub struct Q {\n  p: P,\n  n: U32,\n}\nfn up(inout q: Q) -> U32 {\n  q.n = q.n + 1\n  q.n\n}\nfn up_p(inout q: Q) -> U32 {\n  touch(inout q.p)\n}\n";
    let g = "pub fn g(q0: Q) -> U32 {\n  var q = q0\n  let t = (q.p, up(inout q))\n  let u = (q.p, up_p(inout q))\n  t.0.a + t.1 + u.0.b + u.1\n}\n";
    let (normal, _) = both(&format!("{q}{g}"), "g");
    has(&normal, ": U32 = t.up(inout q)\n  let t: (t.P, U32) = (q.0, __t)\n");
    has(&normal, "  let __t: t.P = q.0\n  let __t: U32 = t.up_p(inout q)\n  let u: (t.P, U32) = (__t, __t)\n");
}

/// R-538: the `tick` of `struct_below` (`tests/spec/flow_semantics/
/// event_saved_values.onsa`) reads the state `s.1` of a struct in the first
/// argument of `pick`, before the event of a later argument (`ev_0(inout s,
/// …)`), which writes `s.2` alone: the state is read in place, not copied to
/// a temporary (the copy C made of it, `M onsa__t = s->w;`, comes of one).
#[test]
fn a_state_read_before_an_event_that_writes_another_is_not_copied() {
    let src = "pub struct M: Default {\n  vel: U32,\n  q: U32,\n}\nrt fn mk(v: U32) -> M {\n  M { vel: v, q: 0 }\n}\nrt fn pick(a: M, b: U32) -> U32 {\n  a.vel + b\n}\nflow gen(x: U32 at sample) -> U32 at event {\n  if x % 3 != 0 { Some(x) } else { None }\n}\nflow cnt(m: U32 at event) -> U32 at sample {\n  let c = prev~(^c) + m\n  c at sample\n}\npub flow struct_below(x: U32 at sample) -> U32 at sample {\n  let p = prev~(^d)\n  let w = mk(p)\n  let y = pick(w at sample, cnt~(gen~(x)))\n  let d = gen~(x)\n  y\n}\n";
    let (normal, before) = both(src, "struct_below.__tick");
    has(&before, "  let y: U32 = t.pick(s.1, {\n");
    has(&normal, "      t.struct_below.__ev_0(inout s, payload(__event, Some, 0))\n");
    has(&normal, "  let y: U32 = t.pick(s.1, y.cnt_0)\n");
    assert!(!normal.contains(": t.M = s.1"), "{normal}");
}

/// W8-03 C4b2 (R-543): the blocks of the chain of the base of a place are
/// flattened before its head, so the place is read whole, as the verifier
/// reads it: a later element that writes another field takes nothing (once
/// `w.p.a` was copied before `w.p.b` was written), and the place under two
/// blocks is named once, then copied before the later element writes it.
#[test]
fn a_place_whose_base_is_a_block_is_read_whole() {
    let w = "pub struct W {\n  p: P,\n  n: U32,\n}\n";
    let src = format!(
        "{w}pub fn f(w0: W) -> U32 {{\n  var w = w0\n  var k = 0\n  let t = [({{\n    k = 1\n    w.p\n  }}).a, {{\n    w.p.b = 5\n    2\n  }}]\n  t[0] + k\n}}\n"
    );
    let (normal, _) = both(&src, "f");
    has(&normal, "  k = 1:U32\n  w.0.1 = 5:U32\n  let t: [U32; 2] = [w.0.0, 2:U32]\n");
    let src = "pub fn f(c: U32, d: U32) -> U32 {\n  var grid = [[mkp(1), mkp(2)], [mkp(3), mkp(4)]]\n  var k = 0\n  var v = 0\n  let t = [({\n    k = 1\n    ({\n      v = 1\n      grid\n    })[c]\n  })[d], {\n    grid[0] = [mkp(5), mkp(6)]\n    mkp(3)\n  }]\n  t[0].a + k + v\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  k = 1:U32\n  v = 1:U32\n  alias __r: [t.P; 2] = grid[c]\n  let __t: t.P = __r[d]\n  grid[known 0:U32] = [t.mkp(5:U32), t.mkp(6:U32)]\n  let t: [t.P; 2] = [__t, t.mkp(3:U32)]\n",
    );
}

/// W8-03 C4b3 (R-544): a projection of a `__t` made of a value (the call
/// `mka(1)`) is named, though a later element writes its index (P': only
/// its `Let` writes it; the name reads the index); one of a view reads the
/// place it views, so it is copied before the later element writes it (a
/// name of it would read 9).
#[test]
fn a_projection_of_a_value_is_named_and_of_a_view_written_copied() {
    let mka = "fn mka(a: U32) -> [P; 2] {\n  [mkp(a), mkp(a)]\n}\n";
    let src = format!(
        "{mka}pub fn f(i: U32) -> U32 {{\n  var v = i\n  let t = [mka(1)[v], {{\n    v = 0\n    mkp(3)\n  }}]\n  t[0].a\n}}\n"
    );
    let (normal, _) = both(&src, "f");
    has(&normal, "  let __t: [t.P; 2] = t.mka(1:U32)\n  alias __r: t.P = __t[v]\n  v = 0:U32\n");
    let src = "pub fn f(c: U32) -> U32 {\n  var arr = [mkp(20), mkp(30)]\n  let t = [arr.slice(0, 2)[c], {\n    arr[0] = mkp(9)\n    mkp(3)\n  }]\n  t[0].a\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  let __t: t.P = __t[c]\n  arr[known 0:U32] = t.mkp(9:U32)\n  let t: [t.P; 2] = [__t, t.mkp(3:U32)]\n",
    );
    assert!(!normal.contains("alias"), "{normal}");
}

/// W8-03 C4b3 (R-544, the `h` family): the outer node of the projection of
/// a view reads the place it views (§5.2), so with its base named before the
/// index puts a statement out, the element is taken, a copy, before a later
/// element writes that place.
#[test]
fn the_projection_of_a_view_is_copied_before_its_place_is_written() {
    let src = "pub fn f(c: U32, v: U32) -> U32 {\n  var grid = [[mkp(20), mkp(30)], [mkp(40), mkp(50)]]\n  var k = 0\n  let t = [grid.slice(0, 2)[c][({\n    k = 2\n    v\n  }) % 2].a, {\n    grid[0] = [mkp(9), mkp(8)]\n    3\n  }]\n  t[0] + k\n}\n";
    let (normal, _) = both(src, "f");
    let copy = "  alias __r: [t.P; 2] = __t[c]\n  k = 2:U32\n  let __t: U32 = __r[known (v % 2:U32)].0\n  grid[known 0:U32] = ";
    has(&normal, copy);
}

/// W8-03 C4b3: the projection of the view of an `if` reads the place of each
/// arm: a later element that writes another place leaves it named; one that
/// writes the place of the second arm takes it, a copy, before the write.
#[test]
fn a_projection_of_the_view_of_an_if_reads_each_arm() {
    let f = |write: &str| {
        format!(
            "pub fn f(c: U32, p: Bool) -> U32 {{\n  var a = [[1, 2], [3, 4]]\n  var b = [[5, 6], [7, 8]]\n  var z = 0\n  let t = [(if p {{ a.slice(0, 2) }} else {{ b.slice(0, 2) }})[c], {{\n    {write}\n    [5, 5]\n  }}]\n  t[0][1] + z\n}}\n"
        )
    };
    let (normal, _) = both(&f("z = 1"), "f");
    has(&normal, "  alias __r: [U32; 2] = __t[c]\n  z = 1:U32\n");
    let (normal, _) = both(&f("b[0] = [9, 9]"), "f");
    has(&normal, "  let __t: [U32; 2] = __t[c]\n  b[known 0:U32] = [9:U32, 9:U32]\n");
}

/// W8-03 C4b3 (C4a's names kept): a projection of a value made (`mkg(k)`)
/// is named before a later operand writes (only its `Let` writes it, P'), and
/// so is one of a view whose place no later element writes: no row copied.
#[test]
fn a_projection_no_write_meets_is_named() {
    let rows = "fn mkrow(a: U32) -> [U32; 64] {\n  [a; 64]\n}\nfn mkg(a: U32) -> [[U32; 64]; 2] {\n  [mkrow(a), mkrow(a + 1)]\n}\nfn sum(xs: [U32; 64]) -> U32 {\n  xs[0] + xs[63]\n}\n";
    let src = format!("{rows}pub fn f(c: U32) -> U32 {{\n  var k = c\n  sum(mkg(k)[c]) +% bump(inout k)\n}}\n");
    let (normal, _) = both(&src, "f");
    has(&normal, "  alias __r: [U32; 64] = __t[c]\n  let __t: U32 = t.sum(__r)\n");
    let src = "pub fn f(c: U32, k: U32) -> U32 {\n  var bufs = [[0; 64], [1; 64]]\n  var other = [2; 64]\n  var v = k\n  let t = [bufs.slice(0, 2)[c], {\n    v = v +% 1\n    other\n  }]\n  t[0][3] +% t[1][4] +% v\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  alias __r: [U32; 64] = __t[c]\n  v = (v +% 1:U32)\n");
}

/// W8-03 C4b3: the read of the projection of a view is of its steps
/// (`ws.[I].0`), so a later element that writes another field (`.1`) leaves
/// it named; the base of a slice of a value made (`{ let __arr = mka(1);
/// span(__arr) }`) is flattened before the head reads `__arr`, which a write
/// of the index does not meet.
#[test]
fn the_read_of_a_view_is_of_its_steps() {
    let wa = "pub struct WA {\n  ps: [P; 2],\n  n: U32,\n}\n";
    let src = format!(
        "{wa}pub fn f(c: U32) -> U32 {{\n  var ws = [WA {{ ps: [mkp(1), mkp(2)], n: 1 }}, WA {{ ps: [mkp(3), mkp(4)], n: 2 }}]\n  let t = [ws.slice(0, 2)[c].ps, {{\n    ws[0].n = 5\n    [mkp(3), mkp(4)]\n  }}]\n  t[0][1].a + ws[0].n\n}}\n"
    );
    let (normal, _) = both(&src, "f");
    has(&normal, "  alias __r: [t.P; 2] = __t[c].0\n  ws[known 0:U32].1 = 5:U32\n");
    let mka = "fn mka(a: U32) -> [P; 2] {\n  [mkp(a), mkp(a)]\n}\n";
    let src = format!(
        "{mka}pub fn f(c: U32, i: U32) -> U32 {{\n  var v = i\n  let t = [mka(1).slice(0, 2)[c], {{\n    v = 0\n    mkp(3)\n  }}]\n  t[0].a + v\n}}\n"
    );
    let (normal, _) = both(&src, "f");
    has(
        &normal,
        "  let __arr: [t.P; 2] = t.mka(1:U32)\n  let __t: Span[t.P] = slice(span(__arr), 0:U32, 2:U32)\n  alias __r: t.P = __t[c]\n  v = 0:U32\n",
    );
}

/// W8-03 C4b3 (DST): an element of a literal assigned reads its place
/// through a view, so the literal is made in a `let` first (V-13).
#[test]
fn a_literal_that_reads_its_place_through_a_view_is_made_first() {
    let src = "pub fn f(c: U32) -> U32 {\n  var arr = [mkp(20), mkp(30)]\n  arr = [mkp(3), arr.slice(0, 2)[c]]\n  arr[0].a + arr[1].a\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: [t.P; 2] = [__t, __t[c]]\n  arr = __t\n");
}

/// W8-03 C4b3 (the review, middle 1): the base of a slice, its first
/// argument, is walked as a base though of `Role::Read`, and holds no read;
/// of an element of a planar parameter (`chans[i]`), before a later operand
/// that acts, it is taken to a `let` (a view, no aggregate), never named.
#[test]
fn the_base_of_a_slice_taken_goes_to_a_let() {
    let src = "pub fn f(inout chans: [Span[P]; 2], i: U32, c: U32) -> U32 {\n  var k = 0\n  let t = [chans[i].slice(bump(inout k) % 2, 2)[c], ({\n    chans[0][0] = mkp(9)\n    mkp(1)\n  })]\n  t[0].a\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  let __t: Span[t.P] = chans[i]\n  let __t: U32 = t.bump(inout k)\n  let __t: Span[t.P] = slice(__t, (__t % 2:U32), 2:U32)\n  let __t: t.P = __t[c]\n",
    );
}

/// W8-03 C4b2: a part of a literal at a destination moved out to the outer
/// one keeps the read of its place (`Rest::place`), so an aggregate element
/// taken before a later one that acts is named, not copied.
#[test]
fn a_part_moved_out_keeps_its_place() {
    let src = "pub fn f(c: U32, q: P) -> U32 {\n  var arr = [mkp(1), mkp(2)]\n  var v = 0\n  var gg = [[q, q], [q, q]]\n  gg = [[arr[c], q], [{\n    v = 1\n    mkp(2)\n  }, mkp(3)]]\n  gg[0][0].a + v\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  alias __r: t.P = arr[c]\n  v = 1:U32\n  gg = [[__r, q], [t.mkp(2:U32), t.mkp(3:U32)]]\n");
}

/// The M24 of the review of W8-03 C4b: the earlier children a write meets
/// are taken in their order, each once: `k` before `k + __t`, and no copy
/// of a copy.
#[test]
fn the_children_a_write_meets_are_taken_in_their_order() {
    let src = "fn tick(inout log: U32, d: U32) -> U32 {\n  log = log * 10 + d\n  log\n}\npub fn f(k0: U32) -> U32 {\n  var log: U32 = 0\n  var k = k0\n  let xs = [k, k + tick(inout log, 2), bump(inout k)]\n  xs[0] + xs[1] + xs[2] + log + k\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  let __t: U32 = k\n  let __t: U32 = (k + __t)\n  let __t: U32 = t.bump(inout k)\n  let xs: [U32; 3] = [__t, __t, __t]\n",
    );
    assert_eq!(normal.matches(": U32 = __t\n").count(), 0, "{normal}");
}

/// The X13 of the review of W8-03 C4b, the false side of (b'): the value
/// of an assignment writes `v`, which its place reads nowhere, so it stays.
#[test]
fn a_value_that_writes_what_the_place_does_not_read_stays() {
    let src = "pub fn f(i: U32) -> U32 {\n  var g: [[U32; 3]; 3] = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]\n  var k = i\n  var v = i\n  g[2][k % 3] = bump(inout v)\n  g[2][0] + v\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  g[known 2:U32][known (k % 3:U32)] = t.bump(inout v)\n");
}

/// The M-3 of the review of W8-03 C4b2: whether a child taken is copied is
/// of its own place (`Pending::met`), not of the others taken with it. Of
/// the two taken before the later element, the write of `grid[0]` meets the
/// place of the first, copied; the write of `v` only the index of the
/// second, which stays named.
#[test]
fn each_child_taken_is_copied_by_its_own_place() {
    let src = "pub fn f(c: U32, v0: U32) -> U32 {\n  var grid = [mkp(c), mkp(2)]\n  var arr = [mkp(3), mkp(4)]\n  var v = v0\n  let t = [grid[v % 2], arr[v % 2], ({\n    v = 1\n    grid[0] = mkp(7)\n    mkp(3)\n  })]\n  t[0].a + t[1].a + t[2].a + v\n}\n";
    let (normal, _) = both(src, "f");
    has(
        &normal,
        "  let __t: t.P = grid[known (v % 2:U32)]\n  alias __r: t.P = arr[known (v % 2:U32)]\n  v = 1:U32\n  grid[known 0:U32] = t.mkp(7:U32)\n  let t: [t.P; 3] = [__t, __r, t.mkp(3:U32)]\n",
    );
}

/// W8-03 C4d (the net of the forms no value shows, `tree.rs`): the value of
/// an arm of a form at a position of a tree is stored where it goes, so of
/// a literal there an element made apart is no effect (D2), and no term
/// takes it before a later element with effects: `mkc`'s check is of C
/// before the tree, as it is first.
#[test]
fn an_element_made_apart_in_the_arm_of_a_form_in_a_tree_stays() {
    let fns = "fn mkc(a: U32) -> P {\n  P { a: a + 1, b: a }\n}\nfn snd(t: (P, U32)) -> U32 {\n  t.1\n}\n";
    let f = "pub fn f(xs: [U32; 3], i: U32, c: Bool) -> U32 {\n  snd(if c { (mkc(i), xs[i]) } else { (mkc(2), 0) }) + 1\n}\n";
    let (normal, _) = both(&format!("{fns}{f}"), "f");
    has(&normal, "  let __t: (t.P, U32) = if c {\n    (t.mkc(i), xs[i])\n  } else {\n");
}

/// C4d (`Walk::shut`): what the right operand of a `Logic` leaves at the
/// root of its arm is of the arm. Its check of `xs[z]`, after a statement
/// that does not act, makes the `IfExpr` act, so the earlier element with
/// effects is taken before it.
#[test]
fn what_the_arm_of_a_logic_leaves_acts() {
    let src = "pub fn f(xs: [U32; 3], i: U32, j: U32, c: Bool) -> U32 {\n  let t = (xs[j], c && ({\n    let z = i +% 1\n    xs[z] > 0\n  }), 1)\n  t.0\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = xs[j]\n  let __t: Bool = if c {\n");
}

/// C4d (`Walk::recount`): the value of an assignment to a place with an
/// index is counted again at its head when it is a form, through its
/// blocks: the reads of its arms, let go by the statements they put out,
/// take it before the index that writes them. A value of no form, its
/// reads taken inside it or its block flattened before, is not, and stays.
#[test]
fn the_value_of_an_assignment_is_counted_again_when_it_is_a_form() {
    let pre = "  var xs: [U32; 30] = [0; 30]\n  var j = i\n  xs[bump(inout j) % 30] = ";
    let src = format!("pub fn f(i: U32) -> U32 {{\n{pre}(j +% bump(inout j))\n  xs[0]\n}}\n");
    let (normal, _) = both(&src, "f");
    has(&normal, "  let __t: U32 = t.bump(inout j)\n  xs[known (__t % 30:U32)] = (__t +% __t)\n");
    let form = "{\n    let w = 1\n    if c {\n      let z = j\n      z +% w\n    } else {\n      0\n    }\n  }";
    let src = format!("pub fn f(i: U32, c: Bool) -> U32 {{\n{pre}{form}\n  xs[0]\n}}\n");
    let (normal, _) = both(&src, "f");
    has(&normal, "    (z +% w)\n  } else {\n    0:U32\n  }\n  let __t: U32 = t.bump(inout j)\n");
    let src = format!("pub fn f(i: U32) -> U32 {{\n{pre}{{\n    let a = j\n    a +% 1\n  }}\n  xs[0]\n}}\n");
    let (normal, _) = both(&src, "f");
    has(&normal, "  let __t: U32 = t.bump(inout j)\n  xs[known (__t % 30:U32)] = (a +% 1:U32)\n");
}

/// C4d (DST, now `paths::built_reads`, W8-05 U3): of the literal assigned, the reads of its
/// parts not let go are read, not those of its place: an index of the place
/// that reads it, and a read a part copied before, hold no literal whole.
#[test]
fn a_literal_assigned_is_held_by_the_reads_its_parts_keep() {
    let src = "pub fn f(i: U32) -> U32 {\n  var g: [[U32; 2]; 2] = [[1, 2], [3, 4]]\n  g[g[0][0] % 2] = [i, 2]\n  g[0][0]\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  g[known (g[known 0:U32][known 0:U32] % 2:U32)] = [i, 2:U32]\n");
    let src = "pub fn f(x: U32) -> U32 {\n  var q = P { a: x, b: x }\n  q = P { a: q.a +% bump(inout q.a), b: 0 }\n  q.a\n}\n";
    let (normal, _) = both(src, "f");
    has(&normal, "  let __t: U32 = t.bump(inout q.0)\n  q = t.P { a: (__t +% __t), b: 0:U32 }\n");
}

/// N6 (W8-03 U8a): a child C reads as an lvalue (`walk::read_as_place`)
/// is a chain of a local or a constant, else it goes to a `let __t`
/// before: a call at the base of a projection, a literal borrowed, a slice
/// at the base of an index, a call at the scrutinee of a `switch` (the
/// lowering names one `__match`: made by hand). A chain through a payload
/// or of a constant, a literal of places given `inout` (§5.3) and the
/// values a panic shows are as they are.
#[test]
fn a_child_read_as_a_place_is_a_chain() {
    let named = [
        ("pub fn f(k: U32) -> U32 {\n  mkp(k).a\n}\n", "  let __t: t.P = t.mkp(k)\n  __t.0\n"),
        (
            "pub fn f(x: U32) -> U32 {\n  first(P { a: x, b: 1 }, 2)\n}\n",
            "  let __t: t.P = t.P { a: x, b: 1:U32 }\n  t.first(__t, 2:U32)\n",
        ),
        (
            "pub fn f(xs: [U32; 4], a: U32) -> U32 {\n  xs.slice(a, 2)[1]\n}\n",
            "  let __t: Span[U32] = slice(span(xs), a, 2:U32)\n  __t[1:U32]\n",
        ),
    ];
    for (src, want) in named {
        has(&both(src, "f").0, want);
    }
    let src = "pub fn f(x: U32) -> U32 {\n  match half(x) {\n    Some(_) => 1,\n    None => 0,\n  }\n}\n";
    let mut m = core(&format!("{HEAD}{src}"));
    let body = m.fns.iter_mut().find(|f| f.name == "t.f").and_then(|f| f.body.as_mut()).expect("t.f");
    let StmtKind::Let(_, call) = body.stmts.remove(0).kind else { panic!("the `let __match`: {body:?}") };
    let Some(ExprKind::Switch { scrutinee, .. }) = body.value.as_deref_mut().map(|v| &mut v.kind) else {
        panic!("a switch: {body:?}")
    };
    **scrutinee = call;
    normalize_f(&mut m);
    has(&plain(&dump_item(&m, "t.f")), "  let __t: std.core.Option__U32 = t.half(x)\n  switch __t {\n");
    let kept = [
        (
            "pub fn f(o: Option[P]) -> U32 {\n  match o {\n    Some(P { a: x, b: _ }) => x,\n    None => 0,\n  }\n}\n",
            "      let x: U32 = payload(o, Some, 0).0\n",
        ),
        ("const K: P = P { a: 1, b: 2 }\npub fn f() -> U32 {\n  K.a\n}\n", "  const t.K.0\n"),
        (
            &format!("{VIEWS}pub fn f(inout a: [U8; 2], inout b: [U8; 2]) {{\n  put12(inout [a, b])\n}}\n"),
            "  t.put12(inout [span(a), span(b)])\n",
        ),
        (
            "pub fn f(x: U32, y: U32) {\n  assert (x, y).0 == [x, y][1]\n}\n",
            "    panic(\"assert (x, y).0 == [x, y][1]\"; (x, y).0, [x, y][known 1:U32])\n",
        ),
    ];
    for (src, want) in kept {
        let normal = both(src, "f").0;
        has(&normal, want);
        // Of the panic, its condition is read in C: its bases go to a `let` each.
        let lets = if src.contains("assert") { 2 } else { 0 };
        assert_eq!(normal.matches("let __t").count(), lets, "{normal}");
    }
}

/// Under the values a panic shows nothing is taken out nor before another
/// (`Walk::observed`): they were evaluated once as the operands of the
/// condition and are of a form V-23 lets be evaluated again, and C writes
/// none of them, so a `let` there would be read by none (`-Wunused-variable`,
/// §13.4). The condition is normalized as any other tree.
#[test]
fn nothing_is_taken_out_of_the_values_a_panic_shows() {
    let src = "pub fn f(x: U32, y: U32, i: U32) -> U32 {\n  assert [x + 1, y][i - 1] == y + 1\n  x\n}\n";
    let normal = both(src, "f").0;
    let shown = "  if (!(__t == (y + 1:U32))) {\n    panic(\"assert [x + 1, y][i - 1] == y + 1\"; [(x + 1:U32), y][(i - 1:U32)], (y + 1:U32))\n  }\n";
    has(
        &normal,
        &format!(
            "  let __t: [U32; 2] = [(x + 1:U32), y]\n  let __t: U32 = (i - 1:U32)\n  let __t: U32 = __t[__t]\n{shown}"
        ),
    );
}
