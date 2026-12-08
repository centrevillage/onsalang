//! Rule 4 of §8.1 at every position where a function type is expected (W8-21 U3, S-1029): five values (a named
//! function, an anonymous function with no capture, one that captures, a parameter of the type `fn` and one of the
//! type `fn!`) at thirteen positions, all in one package, one function a cell, in a fixed order.
//!
//! The table is the spec's: a value that may capture (the anonymous function that captures, the `fn!` parameter) is
//! E0710 where a `fn` is expected (§5.3: "`fn!` の値と捕捉する無名関数を、印の無い `fn` を期待する位置（§8.1）に置くことも
//! E0710 である"), and so is the type argument it makes (`id(…)`, §4.5); every value is taken where a `fn!` is
//! expected (rule 4, "`fn` の値は `fn!` の位置で使える"). A plain `fn` parameter is first-class (§5.2), but until W8-21
//! U4 the modes stage still takes it as second-class out of a default-mode argument of a function type: those cells
//! are listed in `INTERIM` and asked to be that E0710 of the modes stage, so that U4 turns them to the spec's.
//!
//! The package is checked in this process, nothing is written to the disk.

use crate::test_support::sweep::check_input_out;
use crate::test_support::{code_of, diagnostics, doc_of, span_of, str_of};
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

/// The positions where the `fn` parameter `h` is still the E0710 of the modes stage (W8-21 U4 removes them): all
/// but a default-mode argument of a function type.
const INTERIM: [usize; 9] = [2, 5, 6, 7, 8, 9, 10, 11, 12];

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
        got[k].push((code_of(d).to_string(), str_of(d, "message").to_string()));
    }
    let mut problems = Vec::new();
    for (k, &(_, place, value)) in starts.iter().enumerate() {
        let interim = value == 3 && INTERIM.contains(&place);
        let error = VALUES[value].1 && !PLACES[place].2 || interim;
        let codes: Vec<&str> = got[k].iter().map(|(c, _)| c.as_str()).collect();
        let modes = got[k].iter().any(|(_, m)| m.contains("function-type parameter of the default mode"));
        if codes != if error { vec!["E0710"] } else { vec![] } || interim != modes {
            problems.push(format!("{} at {}: {:?}", VALUES[value].0, PLACES[place].1, got[k]));
        }
    }
    assert!(problems.is_empty(), "{} problem(s):\n{}", problems.len(), problems.join("\n"));
}
