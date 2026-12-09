//! The generated order of aggregates (W8-10, R-119, S-135, §6.3, §6.4): one
//! `__ord.<T>` of a `U8` for each type, a list of early `Return`s (an array
//! in a `for`, an enum by its tags then a `switch`), and the four operators
//! comparing its value.

use super::{core, text};
use crate::verify::depth::deepest;

/// The text of the function named `name` in `d`, up to the next one.
fn fn_text<'a>(d: &'a str, name: &str) -> &'a str {
    let start = d.find(&format!("rt fn {name}(")).unwrap_or_else(|| panic!("no `{name}`:\n{d}"));
    let rest = &d[start..];
    let end = rest[1..].find("\nrt fn ").or_else(|| rest[1..].find("\nfn ")).map_or(rest.len(), |i| i + 2);
    &rest[..end]
}

/// The position of each of `parts` in `text`, which must be in that order.
fn assert_in_order(text: &str, parts: &[&str]) {
    let mut from = 0;
    for p in parts {
        let at = text[from..].find(p).unwrap_or_else(|| panic!("no `{p}` after {from}:\n{text}"));
        from += at + p.len();
    }
}

#[test]
fn a_struct_is_compared_field_by_field_with_early_returns() {
    let d = text("pub struct P: PartialOrd {\n  b: F32,\n  a: I8,\n}\npub fn f(p: P, q: P) -> Bool {\n  p < q\n}\n");
    assert!(d.contains("(__ord.N3_t.P(p, q) == 0:U8)"), "{d}");
    let body = fn_text(&d, "__ord.N3_t.P");
    assert!(body.starts_with("rt fn __ord.N3_t.P(a: t.P, b: t.P) -> U8 {"), "{body}");
    // The first field declared first: less, greater, equal, else unordered.
    assert_in_order(
        body,
        &[
            "let o@2: U8 = if (a.0 < b.0) {",
            "0:U8",
            "if (a.0 > b.0) {",
            "2:U8",
            "if (a.0 == b.0) {",
            "1:U8",
            "3:U8",
            "if (o@2 != 1:U8) {\n    return o@2\n  }",
            "let o@3: U8 = if (a.1 < b.1) {",
            "if (o@3 != 1:U8) {\n    return o@3\n  }\n  1:U8\n}",
        ],
    );
}

#[test]
fn an_array_is_compared_in_a_for_and_a_nested_type_calls_its_own() {
    let d = text("pub fn f(x: [(U8, I32); 3], y: [(U8, I32); 3]) -> Bool {\n  x > y\n}\n");
    assert!(d.contains("(__ord.A3_T2_U8_I32(x, y) == 2:U8)"), "{d}");
    let body = fn_text(&d, "__ord.A3_T2_U8_I32");
    assert_in_order(
        body,
        &[
            "for i in 0:U32..3:U32 {",
            "let o: U8 = __ord.T2_U8_I32(a[known i], b[known i])",
            "if (o != 1:U8) {\n      return o\n    }\n  }",
            "1:U8\n}",
        ],
    );
    assert!(d.contains("rt fn __ord.T2_U8_I32(a: (U8, I32), b: (U8, I32)) -> U8 {"), "{d}");
}

#[test]
fn an_enum_is_compared_by_its_tags_then_its_fields() {
    let d = text("pub enum E: Ord {\n  X(U8, I32),\n  Y,\n}\npub fn f(e: E, g: E) -> Bool {\n  e <= g\n}\n");
    assert!(d.contains("(__ord.N3_t.E(e, g) <= 1:U8)"), "{d}");
    let body = fn_text(&d, "__ord.N3_t.E");
    assert_in_order(
        body,
        &[
            "if (tag(a) < tag(b)) {\n    return 0:U8\n  }",
            "if (tag(a) > tag(b)) {\n    return 2:U8\n  }",
            "switch a {",
            "X => {",
            "if (payload(a, X, 0) < payload(b, X, 0)) {",
            "if (payload(a, X, 1) < payload(b, X, 1)) {",
            "1:U8\n    }",
            "Y => {\n      1:U8\n    }",
        ],
    );
}

/// `>=` reads the order once: equal or greater are the two values that are
/// at most 1 after 1 is taken away, wrapping (less is 255).
#[test]
fn greater_or_equal_reads_the_order_once() {
    let d = text("pub fn f(p: (I32, F32), q: (I32, F32)) -> Bool {\n  p >= q\n}\n");
    assert!(d.contains("((__ord.T2_I32_F32(p, q) -% 1:U8) <= 1:U8)"), "{d}");
}

/// The body of the order of 1000 fields is as deep as that of 2: a list of
/// statements, not a nest of `if`s (V-22).
#[test]
fn the_order_of_1000_fields_is_as_deep_as_that_of_2() {
    let depth = |n: usize| {
        let fields: String = (0..n).map(|i| format!("  a{i}: I32,\n")).collect();
        let src = format!("pub struct P: PartialOrd {{\n{fields}}}\npub fn lt(x: P, y: P) -> Bool {{\n  x < y\n}}\n");
        onsa_diag::stack::spawn("ord", move || deepest(&core(&src))).unwrap().join().unwrap()
    };
    assert_eq!(depth(1000), depth(2));
}

/// R-319: the `__eq` and `__ord` of a chain of 10000 declarations are made
/// from a list, not by a recursion as deep as the chain (on the thread of a
/// command, `onsa_diag::stack`), each once, in the order they are asked for.
#[test]
fn the_eq_and_ord_of_a_chain_of_ten_thousand_declarations_are_made() {
    let mut src = String::from("pub struct S0: PartialOrd {\n  x: U32,\n}\n");
    for i in 1..10000 {
        src.push_str(&format!("pub struct S{i}: PartialOrd {{\n  a: S{},\n  n: U32,\n}}\n", i - 1));
    }
    src.push_str("pub fn f(s: S9999, t: S9999) -> Bool {\n  (s == t) && (s < t)\n}\n");
    let m = onsa_diag::stack::spawn("chain", move || core(&src)).unwrap().join().unwrap();
    let names: Vec<&str> = m.fns.iter().map(|f| f.name.as_str()).filter(|n| n.starts_with("__")).collect();
    assert_eq!(names.len(), 20000);
    assert_eq!(names[..3], ["__eq.N7_t.S9999", "__eq.N7_t.S9998", "__eq.N7_t.S9997"]);
    assert_eq!(names[10000..10002], ["__ord.N7_t.S9999", "__ord.N7_t.S9998"]);
    assert!(m.fns.iter().all(|f| f.body.is_some()));
}
