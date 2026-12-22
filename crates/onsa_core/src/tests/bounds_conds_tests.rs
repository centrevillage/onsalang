//! The facts of the conditions on Core lowered from a source (W8-20 U1-2,
//! U3, S-1298 B): the form each fact comes from, and each that ends it or
//! does not come. Each form is of `n` indexes, all proved or all but one;
//! the stage and the verifier agree, and the verifier rejects them all
//! `Known` of one not proved (V-25, [`source`]).

use super::bounds_tests::{each_index, source};
use crate::ir::Bounds;
use crate::{Rule, verify};

/// The source of `pub fn f` of the body `body`, of the helpers.
fn src(body: &str) -> String {
    format!(
        "pub struct P {{ a: U32, b: U32 }}\nfn bump(inout x: U32) {{\n  x = x + 1\n}}\n\
         fn step(inout x: U32) -> Bool {{\n  x = x + 1\n  true\n}}\nfn n8() -> U32 {{\n  8\n}}\n\
         fn pos(v: U32) -> Bool {{\n  v > 0\n}}\n\
         pub fn f(xs: [U32; 8], i: U32, j: U32, n: U32, v: U32, p: P) -> U32 {{\n{body}\n}}\n"
    )
}

/// Whether the stage proves all the `n` indexes of `body` (one at most not).
fn proves(body: &str, n: usize) -> bool {
    source(&src(body), n)
}

fn dump(body: &str) -> String {
    crate::dump::dump_item(&crate::tests::core(&src(body)), "t.f")
}

/// Each form of a fact: the arms of an `if` (then, else, the arm past one
/// that leaves, `assert`), the right of `&&` and `||`, the body of a
/// `while`, a checked `+` of a literal on either side (A2), the end of a
/// `for`, a local of one `let`, the then arm that stays (m8, A5 of a write
/// of another key), an atom of a call (F8) and beside one (B6), a key of a
/// field and two atoms of one key met.
#[test]
fn each_form_of_a_condition_puts_its_facts() {
    let forms: &[(&str, usize)] = &[
        ("  if i < 8 { xs[i] } else { 0 }", 1),
        ("  if i >= 8 { 0 } else { xs[i] }", 1),
        ("  if 8 > i { xs[i] } else { 0 }", 1),
        ("  if i == 3 { xs[i] } else { 0 }", 1),
        ("  if !(i >= 8) { xs[i] } else { 0 }", 1),
        ("  if i >= 8 {\n    return 0\n  }\n  xs[i]", 1),
        ("  if i >= 8 {\n    panic(\"out\")\n  }\n  xs[i]", 1),
        ("  assert i < 8\n  xs[i]", 1),
        ("  if i < 8 && xs[i] > 0 { 1 } else { 0 }", 1),
        ("  if i >= 8 || xs[i] > 0 { 1 } else { 0 }", 1),
        ("  if !(i >= 8 || j >= 8) { xs[i] + xs[j] } else { 0 }", 2),
        ("  var k: U32 = 0\n  var s: U32 = 0\n  while k < 8 {\n    s = s + xs[k]\n    k = k + 1\n  }\n  s", 1),
        ("  if i + 1 < 8 { xs[i + 1] + xs[i] } else { 0 }", 2),
        ("  if 2 + i <= 8 { xs[i + 1] } else { 0 }", 1),
        ("  var s: U32 = 0\n  if n <= 8 {\n    for k in 0 ..< n {\n      s = s + xs[k]\n    }\n  }\n  s", 1),
        ("  if i < 8 {\n    let k = i\n    xs[k]\n  } else { 0 }", 1),
        ("  if i < 8 {\n  } else {\n    return 0\n  }\n  xs[i]", 1),
        ("  var k = i\n  var m = j\n  if k < 8 {\n    m = 0\n  } else {\n    return 0\n  }\n  xs[k] + m", 1),
        ("  if i < n8() { xs[i] } else { 0 }", 1),
        ("  if i < 8 && pos(v) { xs[i] } else { 0 }", 1),
        ("  if p.a < 8 { xs[p.a] } else { 0 }", 1),
        ("  var q = p\n  if q.a < 8 {\n    q.b = 3\n    xs[q.a]\n  } else { 0 }", 1),
        ("  if i >= 2 && i < 10 { xs[i - 2] } else { 0 }", 1),
        (
            "  var k = i\n  var s: U32 = 0\n  if k < 8 {\n    for _ in 0 ..< n {\n      s = s + xs[k]\n    }\n  }\n  s",
            1,
        ),
    ];
    for (body, n) in forms {
        assert!(proves(body, *n), "{body}");
    }
    // The dump of the form of an `assert`: the index is `[known`.
    let d = dump("  assert i < 8\n  xs[i]");
    assert!(d.contains("xs[known i]"), "{d}");
}

/// R-647 (B8): the stage keeps the check in the contradictory arm,
/// and V-25 accepts even an unproved index there, but nowhere beside it.
#[test]
fn only_the_contradictory_arm_does_not_run() {
    for body in [
        "  if i < 8 {\n    if i >= 8 { xs[i] } else { 0 }\n  } else { 0 }",
        "  if i < 8 && i >= 8 { xs[j] } else { 0 }",
        "  if i < 8 && i >= 8 && xs[j] == 0 { 1 } else { 0 }",
        "  while i < 8 && i >= 8 {\n    return xs[j]\n  }\n  0",
        "  if i >= 8 {\n    return 0\n  }\n  if i < 8 {\n    return 0\n  }\n  xs[j]",
        "  let k = if i < 8 && i >= 8 { i } else { panic(\"out\") }\n  xs[k]",
    ] {
        super::bounds_tests::kept(&crate::tests::core(&src(body)));
    }
    for body in [
        "  if i < 8 && i >= 8 { 0 } else { xs[j] }",
        "  var k = i\n  if i < 8 && i >= 8 {\n    k = 0\n  }\n  xs[j] + k",
        "  while i < 8 && i >= 8 {\n    break\n  }\n  xs[j]",
    ] {
        assert!(!proves(body, 1), "{body}");
    }
}

/// R-647: a missing value does not prove an index next to it.
#[test]
fn a_live_index_beside_a_missing_value_still_needs_a_proof() {
    let absent = "if i < 1 && i > 2 { 100 } else { return 0 }";
    for body in [
        format!("  if n < 2 {{ {absent} }} else {{ xs[j] }}"),
        format!("  let k = if n < 2 {{ {absent} }} else {{ 1 }}\n  xs[j] + k"),
        format!("  let k = {absent}\n  xs[j] + k"),
    ] {
        assert!(!proves(&body, 1), "{body}");
    }
    let switch = "pub enum E { A, B }\npub fn f(xs: [U32; 8], i: U32, e: E) -> U32 {
      let v = match e {
        E.A => {
          if i < 1 && i > 2 {} else { return 0 }
          let w = 100
          w
        },
        E.B => 1,
      }
      xs[v]
    }\n";
    assert!(source(switch, 1));
}

/// U3: the value of an arm of no statement has the facts of the condition
/// (q4, f3); not of an arm of a statement, nor of a value that writes.
#[test]
fn the_value_of_an_arm_of_an_if_has_its_facts() {
    assert!(proves("  let k = if i >= 7 { 0 } else { i + 1 }\n  xs[k]", 1));
    assert!(proves("  let k = if p.a < 8 { p.a } else { 0 }\n  xs[k]", 1));
    let d = dump("  let k = if i < 8 { i } else { 0 }\n  xs[k]");
    assert!(d.contains("xs[known k]"), "{d}");
    // The inner expression gives no value. Only the outer else reaches the index.
    assert!(proves(
        "  let k = if j < 10 { if i < 8 && i >= 8 { i } else { panic(\"out\") } } else { 1 }\n  xs[k - 1]",
        1
    ));
    assert!(!proves(
        "  let k = if j < 10 { if i < 8 && i >= 8 { i } else { panic(\"out\") } } else { 9 }\n  xs[k - 1]",
        1
    ));
    // A let can hide that the inner expression gives no value.
    assert!(proves(
        "  let k = if j < 10 {\n    let y = if i < 8 && i >= 8 { i } else { panic(\"out\") }\n    y\n  } else { 1 }\n  xs[k - 1]",
        1
    ));
    // The arm writes `m` before its value: the value of `m` is not that of the condition.
    assert!(!proves("  var m = i\n  let k = if m < 8 { bump(inout m)\n m } else { 0 }\n  xs[k]", 1));
}

/// The forms that end a fact or put none: a write between the guard and
/// the index (an assignment, an `inout` argument, the root whole, the
/// entry of a loop that writes it, of a loop in it, a write in the right
/// of `&&`), the other arm, a true `||` and a false `&&` (F1), a `+` of
/// no check (A2), a guard in a part not always evaluated (A1: an arm of an
/// `Exits` and of a `Switch`, the body of a `for` and of a `while`), the
/// then arm that writes its key (A5), a `while` that writes before it reads.
#[test]
fn a_write_or_a_part_not_always_evaluated_ends_a_fact() {
    let forms = [
        "  var k = i\n  if k < 8 {\n    k = k + 1\n    xs[k]\n  } else { 0 }",
        "  var k = i\n  if k < 8 {\n    bump(inout k)\n    xs[k]\n  } else { 0 }",
        "  var q = p\n  if q.a < 8 {\n    bump(inout q.a)\n    xs[q.a]\n  } else { 0 }",
        "  var q = p\n  if q.a < 8 {\n    q = P { a: j, b: 0 }\n    xs[q.a]\n  } else { 0 }",
        "  var k = i\n  var s: U32 = 0\n  if k < 8 {\n    for _ in 0 ..< n {\n      s = s + xs[k]\n      k = k + 1\n    }\n  }\n  s",
        "  var k = i\n  var s: U32 = 0\n  if k < 8 {\n    for _ in 0 ..< n {\n      s = s + xs[k]\n      for _ in 0 ..< n {\n        k = 0\n      }\n    }\n  }\n  s",
        "  var k = i\n  if k < 8 && step(inout k) { xs[k] } else { 0 }",
        "  if i < 8 { 0 } else { xs[i] }",
        "  if i < 8 || j < 8 { xs[i] } else { 0 }",
        "  if i >= 8 && j >= 8 { 0 } else { xs[i] }",
        "  if i != 8 { 0 } else { xs[i] }",
        "  if i +% 1 < 8 { xs[i] } else { 0 }",
        "  if i +| 1 < 8 { xs[i] } else { 0 }",
        "  let y = match i {\n    _ if i >= 8 => 0,\n    _ => 1,\n  }\n  y + xs[i]",
        "  match j % 2 {\n    0 => { assert i < 8 },\n    _ => {},\n  }\n  xs[i]",
        "  for _ in 0 ..< n {\n    assert i < 8\n  }\n  xs[i]",
        "  var k = j\n  while k < n {\n    assert i < 8\n    k = k + 1\n  }\n  xs[i]",
        "  var k = i\n  if k < 8 {\n    k = k + 4\n  } else {\n    return 0\n  }\n  xs[k]",
        "  var k: U32 = 0\n  var s: U32 = 0\n  while k < 8 {\n    k = k + 1\n    s = s + xs[k]\n  }\n  s",
    ];
    for body in forms {
        assert!(!proves(body, 1), "{body}");
    }
}

/// The source of `pub fn f` of spans of the body `body` (U2).
fn span_src(body: &str) -> String {
    format!(
        "use std.math.{{min}}\nfn touch(inout xs: Span[U32]) {{\n  xs.fill!(7)\n}}\n\
         pub fn f(inout xs: Span[U32], ys: Span[U32], v: [Span[U32]; 2], i: U32, a: U32) -> U32 {{\n\
         {body}\n}}\n"
    )
}

/// Whether the stage proves all the `n` indexes of `body` (one at most not).
fn spans(body: &str, n: usize) -> bool {
    source(&span_src(body), n)
}

/// U2: an index of a span below its length (memo 1.3): of a `for` to
/// `len` (l1, l8 and q2, of a write of an element, l4 of a `let` of the
/// span), of `i < len` (l2, both ways), of a `let n = len` or `min(len,
/// _)` (l3), of the right of `&&` (`write_to`), of a `slice` of literal
/// ends, under a condition or not (sl), of a `let` of an element of an
/// array of spans; C13: a whole `inout` span between (q5, of a `slice` of
/// it, and of a least length).
#[test]
fn an_index_below_the_length_of_its_span_is_proved() {
    let forms: &[(&str, usize)] = &[
        ("  var s: U32 = 0\n  for k in 0 ..< xs.len() {\n    s = s + xs[k]\n  }\n  s", 1),
        ("  for k in 0 ..< xs.len() {\n    xs[k] = xs[k] * 2\n  }\n  0", 2),
        ("  let zs = ys\n  var s: U32 = 0\n  for k in 0 ..< ys.len() {\n    s = s + zs[k]\n  }\n  s", 1),
        ("  if i < xs.len() { xs[i] } else { 0 }", 1),
        ("  if xs.len() > i { xs[i] } else { 0 }", 1),
        ("  if i + 1 <= xs.len() { xs[i] } else { 0 }", 1),
        ("  let n = xs.len()\n  if i < n { xs[i] } else { 0 }", 1),
        ("  var s: U32 = 0\n  let n = min(xs.len(), 8)\n  for k in 0 ..< n {\n    s = s + xs[k]\n  }\n  s", 1),
        ("  var k: U32 = 0\n  while k < a && k < xs.len() {\n    xs[k] = 1\n    k = k + 1\n  }\n  k", 1),
        ("  if ys.len() >= 4 {\n    let zs = ys.slice(1, 4)\n    zs[0] + zs[2]\n  } else { 0 }", 2),
        ("  let zs = ys.slice(1, 4)\n  zs[0] + zs[2]", 2),
        ("  let r = v[a % 2]\n  var s: U32 = 0\n  for k in 0 ..< r.len() {\n    s = s + r[k]\n  }\n  s", 2),
        ("  for k in 0 ..< xs.len() {\n    touch(inout xs)\n    xs[k] = 0\n  }\n  0", 1),
        ("  if xs.len() >= 4 {\n    touch(inout xs)\n    xs[3]\n  } else { 0 }", 1),
        ("  if i < xs.len() {\n    touch(inout xs)\n    touch(inout xs.slice(0, 1))\n    xs[i]\n  } else { 0 }", 1),
    ];
    for (body, n) in forms {
        assert!(spans(body, *n), "{body}");
    }
    let d = crate::dump::dump_item(&crate::tests::core(&span_src(forms[1].0)), "t.f");
    // The place first (§3.5): the alias of the place written and the read in the value, both known.
    assert!(d.contains("alias inout __r: U32 = xs[known k]") && d.matches(": U32 = xs[known k]").count() == 2, "{d}");
}

/// The forms of spans that keep their index: the length of another span,
/// at most the length (`<=`, a `for` to `..=`), a write of the index past
/// its relation, an index past the least length of a `slice` (of 3, at
/// 3) or of ends not known, an alias of a span (of an element of an array
/// of them the normal form names), C12 (the index a `+`).
#[test]
fn an_index_of_a_span_not_below_its_length_is_kept() {
    let forms = [
        "  var s: U32 = 0\n  for k in 0 ..< ys.len() {\n    s = s + xs[k]\n  }\n  s",
        "  if i <= xs.len() { xs[i] } else { 0 }",
        "  if xs.len() >= 4 { xs[4] } else { 0 }",
        "  var s: U32 = 0\n  for k in 0 ..= xs.len() {\n    s = s + xs[k]\n  }\n  s",
        "  var k = i\n  if k < xs.len() {\n    k = k + 1\n    xs[k]\n  } else { 0 }",
        "  let zs = ys.slice(1, 4)\n  zs[2] + zs[3]",
        "  let zs = ys.slice(a, 4)\n  zs[0]",
        "  var s: U32 = 0\n  for k in 0 ..< v[a % 2].len() {\n    s = s + v[a % 2][k]\n  }\n  s",
        "  if i + 1 < xs.len() { xs[i + 1] } else { 0 }",
    ];
    for body in forms {
        // Of an array of spans, of two indexes of it proved.
        let n = 1 + usize::from(body.contains("zs[3]")) + 2 * usize::from(body.contains("v[a"));
        assert!(!spans(body, n), "{body}");
    }
}

/// The source of `pub fn f` of spans of `U32`, `U8` and `U16` and of arrays
/// the elements of the spans index, of the body `body` (U2/f2).
fn elem_src(body: &str) -> String {
    format!(
        "pub fn f(xs: Span[U32], ys: Span[U8], zs: Span[U16], t: [U32; 4], inout u: [U32; 4]) -> U32 {{\n{body}\n}}\n"
    )
}

/// U2/f2: the length of a span is not the values of its elements. Of a
/// fact of `len(xs)`, an index of an element of `xs` (of a `let` of one, of
/// a `let` of the span, of a `for` to its length, of a place, of a span of
/// `U8` and `U16`) is not proved below the length of an array: the stage
/// keeps `t[..]` and `u[..]` (`xs[0]` may be `Known`), and the verifier
/// rejects each index the stage kept made `Known` (V-25).
#[test]
fn the_length_of_a_span_is_not_the_values_of_its_elements() {
    let forms = [
        "  var s: U32 = 0\n  if xs.len() == 2 {\n    s = t[xs[0]]\n  }\n  s",
        "  var s: U32 = 0\n  if xs.len() == 2 {\n    let c = xs[1]\n    s = t[c]\n  }\n  s",
        "  if xs.len() < 4 { t[xs[0]] } else { 0 }",
        "  if xs.len() == 2 {\n    let ws = xs\n    t[ws[1]]\n  } else { 0 }",
        "  var s: U32 = 0\n  if xs.len() <= 3 {\n    for k in 0 ..< xs.len() {\n      s = s + t[xs[k]]\n    }\n  }\n  s",
        "  if xs.len() == 2 {\n    u[xs[0]] = 1\n  }\n  0",
        "  if ys.len() == 2 { t[ys[0] as U32] } else { 0 }",
        "  if zs.len() < 4 { t[zs[0] as U32] } else { 0 }",
    ];
    for body in forms {
        let m = crate::tests::core(&elem_src(body));
        let d = crate::dump::dump_item(&m, "t.f");
        assert!(!d.contains("t[known") && !d.contains("u[known"), "{d}");
        let mut checked = 0;
        each_index(&mut m.clone(), &mut |b| checked += usize::from(*b != Bounds::Known));
        assert!(checked > 0, "{d}");
        for j in 0..checked {
            let (mut one, mut at) = (m.clone(), 0);
            each_index(&mut one, &mut |b| {
                if *b != Bounds::Known {
                    (*b, at) = (if at == j { Bounds::Known } else { *b }, at + 1);
                }
            });
            assert_eq!(verify(&one).map_err(|e| e.rule), Err(Rule::V25), "{j} of {d}");
        }
    }
}
