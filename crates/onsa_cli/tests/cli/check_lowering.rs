//! `onsa check` reports the diagnostics of the lowering to Core (E0200, E0422, E0423, E0903) of the units that
//! pass the checks (spec §18.1 "Core への降下とビルド…の診断は、検査を全て通った単位にだけ出る", §4.4, §4.5, §10,
//! S-224, S-1362; W8-18 C2b, W9-12 B4b-1/t).
//!
//! What the spec fixes, and so what is checked here:
//! - a package with no diagnostic of the check but a lowering diagnostic (a function that uses `Str`, a
//!   generic function that grows its type argument, an `rt` cycle through a bound) makes `onsa check`
//!   exit with 1 (§18.2: "`check` の診断" is a problem found), in the text output and with `--json`.
//!   The diagnostic is one of the document of §18.1 (the text line is the one of `spec/tools.md` §4 with
//!   the values of the `span`) and is the one `onsa test` reports for the same input: the two commands
//!   do not have two readings of one cause (`check --json` and `test --json --filter <nothing>` have the
//!   same `diagnostics`; `test` stops at a diagnostic before it matches the filter, §18.2);
//! - a package with no diagnostic of either kind is a success, so a check that lowers does not make a
//!   diagnostic of a program that lowers;
//! - the file given to `check` in a package: only the diagnostics of that file (§15.1, S-636), the ones of
//!   the lowering too: an E0200 whose cause is written in another file is not printed for this one, a
//!   lowering diagnostic of this file is printed whatever another file has of its own;
//! - the lowering is run for the units that pass the checks whatever another unit has (§18.2 the row of
//!   `check`: "検査を全て通った単位の Core への降下の診断（§18.1）", S-1362, which replaced "(2) パッケージに検査の誤りが
//!   あれば降ろさない" of S-1337): a mistake of the check and the E0200 of another unit come together, in one file and in
//!   a package, and the unit that has the mistake has no diagnostic of the lowering of its own. A file with no diagnostic of its own
//!   while another file has one is a success (S-636), with a line that tells how many were left out (S-647).
//!   The commands that share this judgment, the evaluation diagnostics and `build` and `graph` are in `check_lowering_commands.rs`.
//!
//! Not written here: the case runner (`tests/spec` marks, the `unlowered` key), the E0423 of the limit of
//! 65536 instances (no input of a size that a test of the gate can have: §4.5), an internal error (101,
//! nothing on the standard output, S-182) that the lowering raises: no input of today's `check` ends in
//! 101 from the lowering (the saved inputs that end in 101 are in `exit_codes.rs`).

use crate::test_support::*;
use serde_json::Value;

const NOWHERE: &str = "zzqq-no-test-has-this-name";

/// A function with a parameter of the type `Str`, which this version does not lower (E0200).
const STR_FN: &str = "pub fn n(s: Str) -> U32 {\n  s.len()\n}\n";

/// A generic function whose recursion wraps its type argument at every call: the type of the instance
/// is deeper than the limit of 256 (§4.4), E0422 where the call makes the first type past it.
const GROW: &str = "@export\npub fn root() -> U32 {\n  g(1, 3)\n}\n\nfn g[T: Copy](x: T, n: U32) -> U32 {\n  if n == 0 {\n    return 0\n  }\n  g(Some(x), n - 1)\n}\n";

/// `Q1.default` calls `mk`, which calls `T.default()` of `Q1`: a cycle of `rt` functions that exists only
/// in the instance (§10; the check cannot see it), E0903 at the first call of the cycle written by hand.
const RT_CYCLE: &str = "pub struct Q1 {\n  n: I32,\n}\n\nimpl Default for Q1 {\n  rt fn default() -> Q1 {\n    let q: Q1 = mk()\n    q\n  }\n}\n\nrt fn mk[T: Default]() -> T {\n  T.default()\n}\n\n@export\npub fn root() -> U32 {\n  1\n}\n";

/// A function with a mistake of the check (E0401: a unary `-` on an unsigned integer, §3.2).
const CHECK_ERROR_FN: &str = "pub fn a(x: U32) -> U32 {\n  -x\n}\n";

/// The same function with the mistake mended (`0 -% x`).
const MENDED_FN: &str = "pub fn a(x: U32) -> U32 {\n  0 -% x\n}\n";

/// A generic function that writes a `Str` in its body: the cause of the E0200 of an instance is here,
/// and the instance is made by the call of another file.
const GENERIC_WITH_STR: &str = "pub fn gen[T: Copy](x: T) -> T {\n  let _ = \"hi\"\n  x\n}\n";

const CALLS_GENERIC: &str = "use b.{gen}\n\npub fn f() -> U32 {\n  gen(1)\n}\n";

fn json(args: &[&str]) -> (Out, Value) {
    let out = run(&std::env::temp_dir(), args);
    let doc = doc_of(&out);
    (out, doc)
}

/// The line (from 1) of the first line of `text` that contains `needle`.
fn line_of(text: &str, needle: &str) -> u64 {
    let i = text.lines().position(|l| l.contains(needle)).unwrap_or_else(|| panic!("no line with {needle:?}"));
    i as u64 + 1
}

fn only_codes(doc: &Value) -> Vec<(String, String)> {
    diagnostics(doc).iter().map(|d| (code_of(d).to_string(), span_of(&d["span"]).file)).collect()
}

fn pair(code: &str, file: &str) -> (String, String) {
    (code.to_string(), file.to_string())
}

/// One input of one file with one lowering diagnostic: `check` exits with 1 and prints it (JSON and text),
/// at a line in `lines`, and `test` reports the same diagnostics (§18.1, §18.2, `spec/tools.md` §4).
fn one_lowering_diagnostic(tag: &str, text: &str, code: &str, lines: std::ops::RangeInclusive<u64>) {
    let d = Dir::bare(tag);
    let path = d.file(&format!("{tag}.onsa"), text);

    let (out, doc) = json(&["check", "--json", &path]);
    assert_eq!(out.code, 1, "check --json: {}{}", out.stdout, out.stderr);
    let diags = diagnostics(&doc);
    assert_eq!(diags.len(), 1, "exactly one diagnostic: {doc}");
    assert_eq!(code_of(&diags[0]), code, "{doc}");
    let span = span_of(&diags[0]["span"]);
    assert_eq!(span.file, path, "a single file is named as it was passed: {doc}");
    assert!(lines.contains(&span.line), "the line of the diagnostic is in {lines:?}: {doc}");
    let first_line =
        format!("{}:{}:{}: error[{code}]: {}", span.file, span.line, span.col, str_of(&diags[0], "message"));

    let text_out = run(&std::env::temp_dir(), &["check", &path]);
    assert_eq!(text_out.code, 1, "check: {}{}", text_out.stdout, text_out.stderr);
    assert_eq!(
        text_out.stdout.lines().next(),
        Some(first_line.as_str()),
        "the text of the same diagnostic: {}",
        text_out.stdout
    );

    let (tested, tdoc) = json(&["test", "--json", "--filter", NOWHERE, &path]);
    assert_eq!(tested.code, 1, "test --json: {}{}", tested.stdout, tested.stderr);
    assert_eq!(diagnostics(&tdoc), diags, "check and test report one diagnostic for one cause");
}

/// §18.1, §18.2, S-224: an E0200 of the lowering (a type that this version does not lower, `Str`) is a
/// diagnostic of `check`.
#[test]
fn a_str_parameter_is_an_e0200_of_check() {
    // The type is written in the parameter, and the expression `s` has it too; the spec counts one E0200
    // for one type that cannot be lowered in a unit (§18.1), at either place.
    one_lowering_diagnostic("str_param", STR_FN, "E0200", 1..=2);
}

/// §4.4, §18.1: the limit of the type of an instance (E0422) is reported by `check`, at the call that
/// makes the first type past it, and it is the only diagnostic (the lowering stops there).
#[test]
fn a_growing_instance_is_an_e0422_of_check() {
    let call = line_of(GROW, "g(Some(x), n - 1)");
    one_lowering_diagnostic("grow", GROW, "E0422", call..=call);
}

/// §10, §18.1: a cycle of `rt` functions through the instance of a bound (E0903) is reported by `check` at
/// the first call of the cycle written by hand (in the order of the source).
#[test]
fn an_rt_cycle_through_a_bound_is_an_e0903_of_check() {
    let call = line_of(RT_CYCLE, "let q: Q1 = mk()");
    one_lowering_diagnostic("rt_cycle", RT_CYCLE, "E0903", call..=call);
}

/// §18.1: a package with no diagnostic of the check and none of the lowering is a success, with the
/// lowering run for instances of a generic in another module and an `rt` function.
#[test]
fn a_package_that_lowers_is_a_success() {
    let d = Dir::pkg("lowers");
    d.write(
        "util.onsa",
        "pub fn twice[T: Copy](x: T) -> (T, T) {\n  (x, x)\n}\n\npub rt fn inc(x: U32) -> U32 {\n  x + 1\n}\n",
    );
    d.write(
        "main.onsa",
        "use util.{twice, inc}\n\n@export\npub fn go() -> U32 {\n  let a = twice(1)\n  let x: F32 = 2.0\n  let b = twice(x)\n  let c = if b.0 > 1.0 { 1 } else { 0 }\n  inc(a.0) + inc(a.1) + c\n}\n",
    );
    let (out, doc) = json(&["check", "--json", &d.arg()]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(diagnostics(&doc).is_empty(), "{doc}");
}

/// §18.1, §18.2 (the row of `check`) and S-1362: with a mistake of the check in a unit, `check` reports it
/// and the E0200 of another unit that passes the checks, in one file (in the order of the line) and in a package
/// (in the order of the file), as `onsa test` does (§18.2). The two units do not read each other.
#[test]
fn a_mistake_of_the_check_does_not_hide_the_e0200_of_another_unit() {
    let d = Dir::bare("mixed_one_file");
    let one = d.file("mixed.onsa", &format!("{CHECK_ERROR_FN}\n{STR_FN}"));
    let (out, doc) = json(&["check", "--json", &one]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(only_codes(&doc), vec![pair("E0401", &one), pair("E0200", &one)], "{doc}");

    let p = Dir::pkg("mixed_package");
    p.write("a.onsa", CHECK_ERROR_FN);
    p.write("b.onsa", STR_FN);
    let (out, doc) = json(&["check", "--json", &p.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(only_codes(&doc), vec![pair("E0401", "a.onsa"), pair("E0200", "b.onsa")], "{doc}");
}

/// The same package after the mistake of the check is mended: the E0200 of the lowering stays alone.
#[test]
fn the_e0200_comes_after_the_mistake_of_the_check_is_mended() {
    let p = Dir::pkg("mended");
    p.write("a.onsa", MENDED_FN);
    p.write("b.onsa", STR_FN);
    let (out, doc) = json(&["check", "--json", &p.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(only_codes(&doc), vec![pair("E0200", "b.onsa")], "{doc}");
}

/// §15.1, S-636, §18.2 (the row of `check`), S-1362: the file `a.onsa` that is given has an E0200 of its
/// own, and `b.onsa` has a mistake of the check; the E0200 of `a.onsa` is printed (the unit passes the checks), for
/// `a.onsa` and for the package. The mistake of `b.onsa` is not printed for `a.onsa`, and is for `b.onsa` and for the
/// package.
#[test]
fn a_mistake_of_the_check_in_another_file_does_not_hide_the_e0200_of_the_given_file() {
    let p = Dir::pkg("focus_hidden");
    let a = p.file("a.onsa", STR_FN);
    let b = p.file("b.onsa", CHECK_ERROR_FN);

    let (out, doc) = json(&["check", "--json", &a]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(only_codes(&doc), vec![pair("E0200", "a.onsa")], "{doc}");

    let (out, doc) = json(&["check", "--json", &b]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(only_codes(&doc), vec![pair("E0401", "b.onsa")], "{doc}");

    let (out, doc) = json(&["check", "--json", &p.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(only_codes(&doc), vec![pair("E0200", "a.onsa"), pair("E0401", "b.onsa")], "{doc}");
}

/// §15.1, S-636 (c): an E0200 written in the given file is printed (the exit code is 1 for the diagnostic of
/// the file), and the one of another file is not; the package has both.
#[test]
fn the_e0200_of_the_given_file_alone_is_printed() {
    let p = Dir::pkg("focus_own");
    let a = p.file("a.onsa", "pub fn na(s: Str) -> U32 {\n  s.len()\n}\n");
    let b = p.file("b.onsa", "pub fn nb(s: Str) -> U32 {\n  s.len()\n}\n");

    let (out, doc) = json(&["check", "--json", &a]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(only_codes(&doc), vec![pair("E0200", "a.onsa")], "{doc}");

    let (out, doc) = json(&["check", "--json", &b]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(only_codes(&doc), vec![pair("E0200", "b.onsa")], "{doc}");

    let (out, doc) = json(&["check", "--json", &p.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(only_codes(&doc), vec![pair("E0200", "a.onsa"), pair("E0200", "b.onsa")], "{doc}");
}

/// §15.1, §18.1 (b): the call in `a.onsa` makes an instance of the generic of `b.onsa`, whose body has the
/// `Str`: the E0200 is at the source of the cause, in `b.onsa` ("原因のソースの位置"), so it is printed for
/// `b.onsa` and the package and not for `a.onsa`; and it is the diagnostic `test` reports.
// `check a.onsa` (no diagnostic of its own, one in another file) is a success (S-636), and the line on the standard error counts the E0200 (S-647).
#[test]
fn an_e0200_of_an_instance_is_printed_where_its_cause_is_written() {
    let p = Dir::pkg("focus_instance");
    let a = p.file("a.onsa", CALLS_GENERIC);
    let b = p.file("b.onsa", GENERIC_WITH_STR);

    let (out, doc) = json(&["check", "--json", &p.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(only_codes(&doc), vec![pair("E0200", "b.onsa")], "{doc}");
    let span = span_of(&diagnostics(&doc)[0]["span"]);
    assert_eq!(span.line, line_of(GENERIC_WITH_STR, "\"hi\""), "the place of the cause: {doc}");

    let (out, for_a) = json(&["check", "--json", &a]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let notice: Vec<&str> = out.stderr.lines().collect();
    assert!(notice.len() == 1 && notice[0].contains('1'), "one left out: {}", out.stderr);
    assert_eq!(
        only_codes(&for_a),
        Vec::<(String, String)>::new(),
        "not printed for the file whose call makes the instance: {for_a}"
    );

    let (out, for_b) = json(&["check", "--json", &b]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(diagnostics(&for_b), diagnostics(&doc), "printed for the file that has the cause");

    let (tested, tdoc) = json(&["test", "--json", "--filter", NOWHERE, &p.arg()]);
    assert_eq!(tested.code, 1, "{}{}", tested.stdout, tested.stderr);
    assert_eq!(diagnostics(&tdoc), diagnostics(&doc), "check and test report one diagnostic for one cause");
}
