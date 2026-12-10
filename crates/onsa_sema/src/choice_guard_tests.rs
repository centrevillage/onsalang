//! The E0504 of a guard that reads a name two alternatives of the arm's
//! pattern bind to different parts (§7, S-623, `body/choice_guard.rs`): the
//! examples of the decision, a choice in a choice, constants, the fields of a
//! struct, variants and literals that differ, a guard that reads no such
//! name, two names, and the arms of `match~`.

use onsa_diag::{Code, Diagnostic, FileId};

use crate::tests::check;

const DECLS: &str = "
enum E { A(I32), B(I32), C(I32, I32), D(I32, I32) }
struct P { a: I32, b: I32, c: I32 }
const K: I32 = 1
const L: I32 = 2
";

/// The diagnostics of the function `f` of the parameters below whose body
/// is `body`.
fn diags(body: &str) -> Vec<Diagnostic> {
    let params = "t: (I32, I32, I32), e: E, p: P, o: Option[(I32, I32)], q: ((I32, I32), (I32, I32)), w: (E, I32, I32)";
    let src = format!("{DECLS}\nfn f({params}) -> I32 {{\n  {body}\n}}\n");
    checked(&src)
}

/// The diagnostics of `src`, which parses with none.
fn checked(src: &str) -> Vec<Diagnostic> {
    let parsed = onsa_syntax::parse(FileId(0), src).diagnostics;
    assert!(parsed.is_empty(), "{src}: {parsed:?}");
    check(src).diagnostics
}

/// The text the E0504 of `body` is at, and its notes; `None` when `body`
/// has no diagnostic. Any other diagnostic fails.
fn e0504(body: &str) -> Option<(String, Vec<String>)> {
    let ds = diags(body);
    match ds.as_slice() {
        [] => None,
        [d] if d.code == Code::E0504 => {
            Some((d.found.clone().unwrap_or_default(), d.notes.iter().map(|n| n.message.clone()).collect()))
        }
        _ => panic!("{body}: {ds:?}"),
    }
}

fn reported(body: &str) -> String {
    e0504(body).unwrap_or_else(|| panic!("{body}: no E0504")).0
}

fn clean(body: &str) {
    assert!(e0504(body).is_none(), "{body}: an E0504");
}

#[test]
fn the_examples_of_the_decision() {
    // §7: two alternatives that match (1, 9, 0) bind `x` to its first and its second part.
    assert_eq!(reported("match t { (x, _, _) | (_, x, _) if x > 5 => x, _ => -1 }"), "x");
    // Variants that differ never match one value.
    clean("match e { E.A(x) | E.B(x) if x > 5 => x, _ => -1 }");
    // A choice in an alternative is opened: `1 | 2` against `3` never matches.
    clean("match t { (1 | 2, x, _) | (3, _, x) if x > 5 => x, _ => -1 }");
    // ... but `1 | 3` against `3` does.
    assert_eq!(reported("match t { (1 | 3, x, _) | (3, _, x) if x > 5 => x, _ => -1 }"), "x");
}

#[test]
fn the_note_shows_the_two_alternatives_and_the_rule() {
    let (_, notes) = e0504("match t { (x, _, _) | (_, x, _) if x > 5 => x, _ => -1 }").unwrap();
    assert_eq!(notes.len(), 3, "{notes:?}");
    assert!(notes[2].contains("an arm for each alternative"), "{notes:?}");
    let d = diags("match t { (x, _, _) | (_, x, _) if x > 5 => x, _ => -1 }").remove(0);
    assert!(d.fixes.is_empty());
}

#[test]
fn a_choice_inside_a_part_or_inside_an_alternative() {
    // The choice is inside a variant: the outer pattern has none.
    assert_eq!(reported("match o { Some((x, 0) | (0, x)) if x > 5 => x, _ => -1 }"), "x");
    // A choice in an alternative of a choice, whose alternatives bind `x` at one place.
    clean("match t { (0, x | x, _) | (1, _, x) if x > 5 => x, _ => -1 }");
    // Same place in each alternative of the outer choice, two places in the inner one.
    assert_eq!(reported("match q { ((x, 0) | (0, x), _) | ((x, 1), _) if x > 5 => x, _ => -1 }"), "x");
    // The outer alternatives never meet (`1` and `2`): the inner choice of the first one does.
    assert_eq!(reported("match q { ((x, 0) | (0, x), (1, _)) | ((x, 2), (2, _)) if x > 5 => x, _ => -1 }"), "x");
    // Inner choices at one place each, outer ones at places that differ: only the first part tells them apart.
    clean("match q { ((0, x) | (1, x), (2, _)) | ((0, _), (3, x)) if x > 5 => x, _ => -1 }");
    assert_eq!(reported("match q { ((0, x) | (1, x), (2, _)) | ((0, _), (2 | 3, x)) if x > 5 => x, _ => -1 }"), "x");
}

#[test]
fn the_value_of_a_constant_is_not_read() {
    // `K` is 1 and `L` is 2, but a constant is compared at run time: they may meet.
    assert_eq!(reported("match t { (K, x, _) | (L, _, x) if x > 5 => x, _ => -1 }"), "x");
    assert_eq!(reported("match t { (K, x, _) | (1, _, x) if x > 5 => x, _ => -1 }"), "x");
}

#[test]
fn the_fields_of_a_struct_are_matched_by_name() {
    assert_eq!(reported("match p { P { a: x, b: 0, c: _ } | P { b: 0, a: 0, c: x } if x > 5 => x, _ => -1 }"), "x");
    // The fields written in another order: `b` differs.
    clean("match p { P { a: x, b: 0, c: _ } | P { c: x, b: 1, a: _ } if x > 5 => x, _ => -1 }");
    // A field not written is a `_`: it meets `0`.
    assert_eq!(reported("match p { P { a: 0, b: x, _ } | P { c: x, _ } if x > 5 => x, _ => -1 }"), "x");
    clean("match p { P { a: 0, b: x, _ } | P { a: 1, c: x, _ } if x > 5 => x, _ => -1 }");
    // One field, at the same place in each alternative.
    clean("match p { P { a: x, b: 0, _ } | P { a: x, c: 0, _ } if x > 5 => x, _ => -1 }");
}

#[test]
fn variants_and_literals_that_differ() {
    // The same variant: its two places.
    assert_eq!(reported("match e { E.C(x, _) | E.C(_, x) if x > 5 => x, _ => -1 }"), "x");
    clean("match e { E.C(x, 0) | E.A(x) if x > 5 => x, _ => -1 }");
    // Two variants that bind `x` at different places, and variants in a part `x` is not in.
    clean("match e { E.C(x, _) | E.D(_, x) if x > 5 => x, _ => -1 }");
    clean("match w { (E.A(_), x, _) | (E.B(_), _, x) if x > 5 => x, _ => -1 }");
    assert_eq!(reported("match w { (E.A(_), x, _) | (E.A(0), _, x) if x > 5 => x, _ => -1 }"), "x");
    // Literals: the same value written two ways meets (`-0` is `0`).
    clean("match t { (0, x, _) | (1, _, x) if x > 5 => x, _ => -1 }");
    clean("match t { (-1, x, _) | (1, _, x) if x > 5 => x, _ => -1 }");
    assert_eq!(reported("match t { (-0, x, _) | (0, _, x) if x > 5 => x, _ => -1 }"), "x");
    assert_eq!(reported("match t { (0x10, x, _) | (16, _, x) if x > 5 => x, _ => -1 }"), "x");
    // The literals are in another part than the one that tells the two apart.
    assert_eq!(reported("match t { (0, x, 1) | (0, 2, x) if x > 5 => x, _ => -1 }"), "x");
    clean("match t { (0, x, 1) | (1, 2, x) if x > 5 => x, _ => -1 }");
}

#[test]
fn bool_and_char_literals() {
    let src = "
fn g(t: (Bool, I32, I32), c: (Char, I32, I32)) -> I32 {
  let a = match t { (true, x, _) | (false, _, x) if x > 5 => x, _ => -1 }
  let b = match c { ('a', x, _) | ('b', _, x) if x > 5 => x, _ => -1 }
  a + b
}
";
    assert!(checked(src).is_empty(), "{:?}", checked(src));
    let src = src.replace("('b', _, x)", "('a', _, x)");
    let ds = checked(&src);
    assert!(matches!(ds.as_slice(), [d] if d.code == Code::E0504), "{ds:?}");
}

#[test]
fn a_guard_that_reads_no_such_name() {
    clean("match t { (x, _, _) | (_, x, _) if true => x, _ => -1 }");
    // The guard reads a name bound outside the choice, or one bound at one place.
    clean("match q { ((x, 0) | (0, x), (y, _)) if y > 5 => x, _ => -1 }");
    clean("match q { ((x, 0) | (0, x), (y, 0) | (y, 1)) if y > 5 => x, _ => -1 }");
    // A name read in a function the guard makes is read too.
    assert_eq!(reported("match t { (x, _, _) | (_, x, _) if (fn() -> Bool { x > 0 }).() => x, _ => -1 }"), "x");
    // A choice that binds nothing.
    clean("match t { (1 | 2, _, _) if t.1 > 0 => 1, _ => -1 }");
}

#[test]
fn of_two_names_the_first_read_is_reported() {
    // `y` and `x` both are bound to two parts: the first read in the text is `y`.
    let body = "match q { ((x, 0) | (0, x), (y, 0) | (0, y)) if y > 0 && x > 5 => x, _ => -1 }";
    assert_eq!(reported(body), "y");
    let body = "match q { ((x, 0) | (0, x), (y, 0) | (0, y)) if x > 0 && y > 5 => x, _ => -1 }";
    assert_eq!(reported(body), "x");
    // A name read first that is fine does not stop the search.
    let body = "match q { ((x, 0) | (0, x), (y, 0) | (y, 1)) if y > 0 && x > 5 => x, _ => -1 }";
    assert_eq!(reported(body), "x");
    // The first read of the name: its span starts where the guard starts.
    let src = format!(
        "{DECLS}\nfn f(t: (I32, I32, I32)) -> I32 {{\n  match t {{ (x, _, _) | (_, x, _) if x > x * 2 => x, _ => -1 }}\n}}\n"
    );
    let ds = checked(&src);
    let at = src.find("if x").unwrap() + 3;
    assert_eq!(ds[0].span.start as usize, at);
}

#[test]
fn an_unreached_arm_is_reported_before() {
    // The arm is covered: E0503 before its guard is read (S-1321).
    let ds = diags("match t { _ => 0, (x, _, _) | (_, x, _) if x > 5 => x }");
    assert!(matches!(ds.as_slice(), [d] if d.code == Code::E0503), "{ds:?}");
}

#[test]
fn the_arms_of_match_tilde() {
    let src = "
flow f(a: I32 at sample, b: I32 at sample) -> I32 at sample {
  match~ (a, b) { (x, _) | (_, x) if x > 5 => prev~(x), _ => 0 }
}
";
    let ds = checked(src);
    assert!(matches!(ds.as_slice(), [d] if d.code == Code::E0504), "{ds:?}");
    let ds = checked(&src.replace("(_, x) if", "(x, 0) if"));
    assert!(ds.is_empty(), "{ds:?}");
}

#[test]
fn a_hole_of_a_string_reads_its_name() {
    // §2.4: `"{x}"` reads `x`; the E0504 is at the name in the hole, the first read.
    let src = "
fn f(p: (U32, U32)) -> U32 uses {Alloc} {
  match p { (x, _) | (_, x) if \"{x}\" == \"5\" && x > 1 => 1, _ => 0 }
}
";
    let ds = checked(src);
    assert!(matches!(ds.as_slice(), [d] if d.code == Code::E0504), "{ds:?}");
    assert_eq!(ds[0].span.start as usize, src.find("{x}").unwrap() + 1);
    let ds = checked(&src.replace(" && x > 1", ""));
    assert!(matches!(ds.as_slice(), [d] if d.code == Code::E0504), "{ds:?}");
}

#[test]
fn not_judged_against_a_value_of_a_type_that_failed() {
    // §18.1: the shapes of the alternatives against a value of no known type are not compared.
    let src = "
fn bad() -> Nope { 0 }
fn f() -> U32 {
  match bad() { (x, _) | (_, x, _) if x > 5 => 1, _ => 0 }
}
fn g() -> U32 {
  match bad() { (x, _) | x if x > 5 => 1, _ => 0 }
}
";
    let ds = checked(src);
    assert!(!ds.is_empty() && ds.iter().all(|d| d.code != Code::E0504), "{ds:?}");
}

/// `(P, t0) | (P, t1)` nested `n` times around `core`: the pattern doubles at each level.
fn doubled(n: usize, core: &str, tags: (&str, &str)) -> String {
    let mut p = core.to_string();
    for _ in 0..n {
        p = format!("({p}, {}) | ({p}, {})", tags.0, tags.1);
    }
    p
}

#[test]
fn a_doubled_nesting_is_answered_part_by_part() {
    // 12 levels (about 30 000 nodes): the alternatives differ by a literal beside the part that holds `x`, or bind
    // `x` at one place, and the check does not walk every pair of their nodes (its time is in the report of W8-06 U1).
    let ty = |n: usize, core: &str| (0..n).fold(core.to_string(), |t, _| format!("({t}, I32)"));
    let codes = |n: usize, core: &str, core_ty: &str, tags: (&str, &str)| {
        let (ty, pat) = (ty(n, core_ty), doubled(n, core, tags));
        let src = format!("fn f(p: {ty}) -> I32 {{\n  match p {{ {pat} if x > 5 => x, _ => -1 }}\n}}\n");
        checked(&src).iter().map(|d| d.code).collect::<Vec<_>>()
    };
    assert_eq!(codes(12, "(x, 0) | (x, 1)", "(I32, I32)", ("0", "1")), []);
    assert_eq!(codes(12, "(x, 0) | (x, 1)", "(I32, I32)", ("_", "_")), []);
    assert_eq!(codes(12, "(1, x, _) | (2, _, x)", "(I32, I32, I32)", ("0", "1")), []);
    assert_eq!(codes(12, "(x, 0) | (0, x)", "(I32, I32)", ("0", "1")), [Code::E0504]);
    assert_eq!(codes(12, "(1, x, _) | (1, _, x)", "(I32, I32, I32)", ("_", "_")), [Code::E0504]);
}
