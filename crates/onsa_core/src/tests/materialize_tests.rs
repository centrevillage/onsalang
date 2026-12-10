//! The lowering names a place read more than once (`lower/build.rs`,
//! W8-03 U7b1, R-435, S-1274): by each caller, whether the place is named
//! or kept, by a `let` (a scalar, a view) or an `alias` (an aggregate), and
//! of a place kept, the order of the bindings of its indices and of the
//! statement of the place before an index that is not pure. The Core of the
//! lowering, before the stage of the normal form.

const SRC: &str = "pub enum E {\n  A(U32),\n  B,\n}\n\
fn bump(inout k: U32) -> U32 {\n  k = k + 1\n  k\n}\n\
pub fn fs(g: [[U32; 2]; 2], i: U32) -> U32 {\n  var s: U32 = 0\n  for x in g[i] {\n    s = s + x\n  }\n  \
for x in g[1] {\n    s = s + x\n  }\n  s\n}\n\
pub fn fv(vs: [Span[F32]; 2], i: U32) -> F32 {\n  var s: F32 = 0.0\n  for x in vs[i] {\n    s = s + x\n  }\n  s\n}\n\
pub fn fm(g: [[U32; 2]; 2], i: U32) -> U32 {\n  var s: U32 = 0\n  for x in move g[i] {\n    s = s + x\n  }\n  s\n}\n\
pub fn fmb(g: [[[U32; 2]; 2]; 2], k0: U32) -> U32 {\n  var k = k0\n  var s: U32 = 0\n  \
for x in move g[k][bump(inout k)] {\n    s = s + x\n  }\n  s\n}\n\
pub fn fd(ps: [[(U32, U32); 2]; 2], i: U32) -> U32 {\n  var s: U32 = 0\n  for (a, b) in ps[i] {\n    \
s = s + a + b\n  }\n  s\n}\n\
pub fn sw(es: [E; 2], i: U32) -> U32 {\n  match es[i] {\n    E.A(a) => a,\n    E.B => 0,\n  }\n}\n\
pub fn swm(es: [E; 2], i: U32) -> U32 {\n  match move es[i] {\n    E.A(a) => a,\n    E.B => 0,\n  }\n}\n\
pub fn gs(xs: [U32; 2], i: U32) -> U32 {\n  var r: U32 = 0\n  match xs[i] {\n    0 => {\n      r = 1\n    },\n    \
_ => {\n      r = 2\n    },\n  }\n  r\n}\n\
pub fn ga(g: [[(U32, U32); 2]; 2], k0: U32) -> U32 {\n  var k = k0\n  var r: U32 = 0\n  \
match g[k][bump(inout k)] {\n    \
(0, b) => {\n      r = b\n    },\n    _ => {\n      r = 2\n    },\n  }\n  r\n}\n\
pub fn gp(g: [[(U32, U32); 2]; 2], k: U32) -> U32 {\n  var r: U32 = 0\n  match g[k][k % 2] {\n    \
(0, b) => {\n      r = b\n    },\n    _ => {\n      r = 2\n    },\n  }\n  r\n}\n\
pub fn lt(ps: [(U32, U32); 2], i: U32) -> U32 {\n  let (a, b) = ps[i]\n  a + b\n}\n\
pub fn tr(os: [Option[U32]; 2], i: U32) -> Option[U32] {\n  let v = os[i]?\n  Some(v)\n}\n";

/// The Core of the function `t.<name>` of [`SRC`], lowered and not normalized.
fn item(name: &str) -> String {
    thread_local!(static M: crate::ir::Module = crate::tests::core_unnormalized(SRC));
    M.with(|m| crate::dump::dump_item(m, &format!("t.{name}")))
}

/// Whether the lines `want` are lines of `d`, each after the one before
/// (a line of `d` contains it, its numbers `@N` dropped).
pub(super) fn in_order(d: &str, want: &[&str]) -> bool {
    let plain: Vec<String> = d.lines().map(|l| without_numbers(l.trim())).collect();
    let mut at = 0;
    want.iter().all(|w| match plain[at..].iter().position(|l| l.contains(w)) {
        Some(i) => {
            at += i + 1;
            true
        }
        None => false,
    })
}

fn without_numbers(l: &str) -> String {
    let mut out = String::new();
    let mut chars = l.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '@' && chars.peek().is_some_and(char::is_ascii_digit) {
            while chars.peek().is_some_and(char::is_ascii_digit) {
                chars.next();
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// A `for` over a place of an aggregate: named once by an alias before the
/// loop; at a literal index it needs none; of a view, a `let`; the elements
/// of a pattern of a tuple from an alias of the element (R-435, R-533).
#[test]
fn the_sequence_of_a_for_is_named_once() {
    let d = item("fs");
    assert!(in_order(&d, &["alias __seq: [U32; 2] = g[i]", "for __i in", "= __seq[known __i]"]), "{d}");
    assert!(without_numbers(&d).contains("= g[known 1:U32][known __i]") && d.matches("__seq").count() == 2, "{d}");
    let d = item("fv");
    assert!(in_order(&d, &["let __seq: Span[F32] = vs[i]", "for __i in 0:U32..len(__seq)"]), "{d}");
    let d = item("fd");
    let want = ["alias __seq: [(U32, U32); 2] = ps[i]", "alias __tuple: (U32, U32) = __seq[known __i]", "= __tuple.0"];
    assert!(in_order(&d, &want), "{d}");
}

/// The scrutinee of a `Switch` and of a `?` is named by an alias, of the
/// general path a scalar by a `let`; a pattern of a `let` reads an alias.
#[test]
fn a_scrutinee_and_a_pattern_of_a_let_read_a_name() {
    let d = item("sw");
    assert!(in_order(&d, &["alias __match: t.E = es[i]", "switch __match {", "payload(__match, A, 0)"]), "{d}");
    let d = item("tr");
    assert!(in_order(&d, &["alias __try: std.core.Option__U32 = os[i]", "switch __try {"]), "{d}");
    let d = item("gs");
    assert!(in_order(&d, &["let __match: U32 = xs[i]", "exits {", "(__match == 0:U32)"]), "{d}");
    let d = item("lt");
    assert!(in_order(&d, &["alias __tuple: (U32, U32) = ps[i]", "let a: U32 = __tuple.0", "= __tuple.1"]), "{d}");
}

/// A place kept (the sequence of an owned `for`): each index that is no
/// literal bound to a `__index` from the base, the place before one that is
/// not pure a statement first (S-1274); no alias.
#[test]
fn a_place_kept_binds_its_indices_from_the_base() {
    let d = item("fm");
    assert!(in_order(&d, &["let __index: U32 = i", "for __i in", "= g[__index][known __i]"]), "{d}");
    assert!(!d.contains("__seq"), "{d}");
    let d = item("fmb");
    let want = ["let __index: U32 = k", "g[__index]", "let __index: U32 = t.bump(inout k)", "for __i in"];
    assert!(in_order(&d, &want) && !d.contains("alias"), "{d}");
}

/// The scrutinee of the general path, an aggregate, and of a `move` of a
/// Copy value is named by an alias, its indices evaluated there in order:
/// its checks are made where it is evaluated, once, and no arm repeats
/// them (R-558); no `__index`.
#[test]
fn a_scrutinee_of_an_aggregate_is_named_by_an_alias() {
    let d = item("ga");
    let want = ["alias __match: (U32, U32) = g[k][t.bump(inout k)]", "exits {", "(__match.0 == 0:U32)"];
    assert!(in_order(&d, &want) && !d.contains("__index"), "{d}");
    let d = item("gp");
    let want = ["alias __match: (U32, U32) = g[k][known (k % 2:U32)]", "exits {", "(__match.0 == 0:U32)"];
    assert!(in_order(&d, &want) && !d.contains("__index"), "{d}");
    let d = item("swm");
    let want = ["alias __match: t.E = es[i]", "switch __match {", "payload(__match, A, 0)"];
    assert!(in_order(&d, &want) && !d.contains("__index"), "{d}");
}

/// The values an `assert` shows (W8-03 U7b2, N7): an operand of an effect
/// is put in a `let __shown`, and so is the left of a right of one when the
/// left may panic or the right writes (an `inout` argument); else the left
/// is read again, an aggregate too (no copy of `a`). Lowered, not normalized.
#[test]
fn an_assert_binds_its_left_where_the_right_may_change_it() {
    let src = "fn bump(inout k: U32) -> U32 {\n  k = k + 1\n  k\n}\n\
fn one() -> U32 {\n  1\n}\n\
fn big(x: U32) -> [U32; 2] {\n  [x, x]\n}\n\
pub fn sh(xs: [U32; 2], a: [U32; 2], i: U32) -> U32 {\n  var x = i\n  assert x == bump(inout x)\n  \
assert xs[i] == one()\n  assert a == big(2)\n  assert x == i\n  assert bump(inout x) == i\n  x\n}\n";
    let d = crate::dump::dump_item(&crate::tests::core_unnormalized(src), "t.sh");
    let want = [
        "let __shown: U32 = x",
        "let __shown: U32 = t.bump(inout x)",
        "let __shown: U32 = xs[i]",
        "let __shown: U32 = t.one()",
        "let __shown: [U32; 2] = t.big(2:U32)",
        "panic(\"assert a == big(2)\"; a, __shown)",
        "panic(\"assert x == i\"; x, i)",
        "let __shown: U32 = t.bump(inout x)",
        "panic(\"assert bump(inout x) == i\"; __shown, i)",
    ];
    assert!(in_order(&d, &want), "{d}");
    assert_eq!(d.matches("let __shown").count(), 6, "{d}");
}
