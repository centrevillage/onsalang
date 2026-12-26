//! R-678 (S-1317): a note at the binding a diagnostic names is at the
//! pattern that binds it, with the parentheses around it.

use onsa_diag::Code;

use super::said;

const RUN: &str = "pub fn run(f: fn!(U32) -> U32) -> U32 { f.(1) }\n";

/// The code of each diagnostic of `body` and the texts its notes are at.
fn noted(body: &str) -> Vec<(Code, Vec<Option<String>>)> {
    let said = said(&format!("{RUN}{body}"));
    said.into_iter().map(|(c, _, _, _, n)| (c, n.into_iter().map(|(at, _)| at).collect())).collect()
}

#[test]
fn the_note_of_a_write_to_a_binding_in_parentheses_is_at_the_parentheses() {
    let body = "pub fn t(v: U32) -> U32 {\n  match v {\n    (x) => {\n      x = 1\n      x\n    }\n  }\n}\n";
    assert_eq!(noted(body), [(Code::E0701, vec![Some("(x)".to_string())])]);
}

#[test]
fn the_note_of_a_write_to_a_binding_of_a_choice_is_at_its_first_pattern() {
    let body = "pub fn t(v: (U32, U32)) -> U32 {\n  match v { ((x), 0) | (0, x) => { x = 1\n x }, _ => 0 }\n}\n";
    assert_eq!(noted(body), [(Code::E0701, vec![Some("(x)".to_string())])]);
}

#[test]
fn the_note_of_a_captured_write_to_a_binding_in_parentheses_is_at_the_parentheses() {
    let body = "pub fn t(v: U32) -> U32 {\n  match v {\n    (x) => run(fn(n: U32) -> U32 {\n      x = n\n      n\n    })\n  }\n}\n";
    assert_eq!(noted(body), [(Code::E0701, vec![Some("(x)".to_string())])]);
}

#[test]
fn the_note_of_an_affine_capture_of_a_binding_in_parentheses_is_at_the_parentheses() {
    let body = "pub fn t() -> U32 uses {Alloc} {\n  let (b) = mk()\n  run(fn(n: U32) -> U32 { n + len_of(b) })\n}\n";
    assert_eq!(noted(body), [(Code::E0712, vec![Some("(b)".to_string())])]);
}

#[test]
fn the_note_of_a_binding_in_parentheses_that_ends_with_its_block_is_at_the_parentheses() {
    let body = "pub fn t(c: Bool, y: Buf[F32]) -> U32 uses {Alloc} {\n  rd(if c {\n    let (b) = mk()\n    b\n  } else { y })\n}\n";
    assert_eq!(noted(body), [(Code::E0716, vec![Some("(b)".to_string())])]);
}
