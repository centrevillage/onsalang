//! The facts of the conditions on Core lowered from a source (W8-20 U1-2,
//! U3, S-1298 B): the form each fact comes from, and each that ends it or
//! does not come. Each form is of `n` indexes, all proved or all but one;
//! the stage and the verifier agree, and the verifier rejects them all
//! `Known` of one not proved (V-25, [`source`]).

use super::bounds_tests::source;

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
/// field, two atoms of one key met, and the empty meet (B8: the fact before).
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
        ("  if i < 8 {\n    if i >= 8 { xs[i] } else { 0 }\n  } else { 0 }", 1),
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

/// U3: the value of an arm of no statement has the facts of the condition
/// (q4, f3); not of an arm of a statement, nor of a value that writes.
#[test]
fn the_value_of_an_arm_of_an_if_has_its_facts() {
    assert!(proves("  let k = if i >= 7 { 0 } else { i + 1 }\n  xs[k]", 1));
    assert!(proves("  let k = if p.a < 8 { p.a } else { 0 }\n  xs[k]", 1));
    let d = dump("  let k = if i < 8 { i } else { 0 }\n  xs[k]");
    assert!(d.contains("xs[known k]"), "{d}");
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
