//! `onsa test` evaluates every constant before selecting tests (§6.6, §15.2, §18.2).
//! Reversed bounds make `gen.u32` panic at the call (§11.8). In a constant initializer
//! this gives E0419 and an empty `tests` array. During a run it fails only the test
//! that calls it (§18.1). File selection is covered in `test_file_selection.rs`.
//!
//! The interpreter supports the generators, so these calls no longer exercise the
//! pre-run E0200 for an unsupported `std` function (§15.2).

use crate::test_support;

use serde_json::Value;
use test_support::*;

/// The line (from 1) of the line of `src` that ends with `tag`; exactly one.
fn line_of(src: &str, tag: &str) -> u64 {
    let hits: Vec<usize> =
        src.lines().enumerate().filter(|(_, l)| l.trim_end().ends_with(tag)).map(|(i, _)| i + 1).collect();
    assert_eq!(hits.len(), 1, "the tag {tag:?} is on one line of the source: {src}");
    hits[0] as u64
}

/// `(file, line)` of every diagnostic of `code` in the document.
fn positions(doc: &Value, code: &str) -> Vec<(String, u64)> {
    let mut v: Vec<(String, u64)> = diagnostics(doc)
        .iter()
        .filter(|x| str_of(x, "code") == code)
        .map(|x| {
            let s = span_of(&x["span"]);
            (s.file, s.line)
        })
        .collect();
    v.sort();
    v.dedup();
    v
}

fn codes(doc: &Value) -> Vec<String> {
    let mut v: Vec<String> = diagnostics(doc).iter().map(|x| str_of(x, "code").to_string()).collect();
    v.sort();
    v.dedup();
    v
}

/// A module with a function that uses a generator, tagged `use-a` at the use, and a test that
/// calls it.
const MODULE_A: &str = "use std.test.gen

pub fn digit(n: U32) -> U32 {
  let _ = gen.u32(n, 0)   // use-a
  n
}

test \"uses a generator\" {
  assert digit(1) == 1
}
";

const MODULE_B: &str = "test \"plain\" {
  assert true
}

test \"plain too\" {
  assert (1 + 1) == 2
}
";

/// The package of the reaching test (module `a`) and two plain tests (module `b`).
fn reaching_package(tag: &str) -> Dir {
    let d = Dir::pkg(tag);
    d.write("a.onsa", MODULE_A);
    d.write("b.onsa", MODULE_B);
    d
}

const PLAIN_LINES: [&str; 2] = ["test b \"plain\" ok", "test b \"plain too\" ok"];

// ---------------------------------------------------------------- a use that no test reaches

/// A function that uses a generator and that no test calls.
const UNREACHED_USE: &str = "use std.test.gen

pub fn digit(n: U32) -> U32 {
  let _ = gen.u32(0, n)
  n
}

fn also_unused() -> U32 {
  digit(2)
}

test \"plain a\" {
  assert true
}
";

/// §18.2: all tests pass alongside an unused function that calls a generator.
#[test]
fn a_use_that_no_test_reaches_is_not_e0200() {
    let d = Dir::pkg("unreached");
    d.write("a.onsa", UNREACHED_USE);
    d.write("b.onsa", MODULE_B);
    let root = d.arg();

    let out = run(d.root(), &["test", &root]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(!out.stdout.contains("E0200"), "{}", out.stdout);
    let mut want = vec!["test a \"plain a\" ok".to_string(), PLAIN_LINES[0].to_string(), PLAIN_LINES[1].to_string()];
    want.sort();
    assert_eq!(sorted_result_lines(&out), want, "{}", out.stdout);

    let (jout, doc) = test_json(d.root(), &[&root]);
    assert_eq!(jout.code, 0, "{}", jout.stdout);
    assert!(diagnostics(&doc).is_empty(), "{doc}");
    assert_eq!(
        identities(&doc),
        [
            ("a".to_string(), "plain a".to_string()),
            ("b".to_string(), "plain".to_string()),
            ("b".to_string(), "plain too".to_string())
        ]
    );
}

/// §18.2: a failed test gives exit code 1 and a result line alongside the unused function.
#[test]
fn a_failed_test_is_a_failure_and_not_an_e0200_when_the_use_is_not_reached() {
    let d = Dir::pkg("unreached_failed");
    d.write("a.onsa", &format!("{UNREACHED_USE}\ntest \"rings\" {{\n  assert 1 == 2\n}}\n"));
    let root = d.arg();
    let out = run(d.root(), &["test", &root]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert!(!out.stdout.contains("E0200"), "{}", out.stdout);
    assert!(result_lines(&out).iter().any(|l| l.starts_with("test a \"rings\" failed at a.onsa:")), "{}", out.stdout);
    let (_, doc) = test_json(d.root(), &[&root]);
    assert!(diagnostics(&doc).is_empty(), "{doc}");
    assert_eq!(str_of(record(&doc, "a", "rings"), "status"), "failed");
}

/// Both initializers call a generator with reversed bounds. Only PLAIN is read here.
const CONSTS: &str = "use std.test.{Gen, gen}

const NOBODY_READS: Gen[U32] = gen.u32(3, 0)   // unread
const OTHER: Gen[U32] = gen.u32(2, 1)   // other
const PLAIN: U32 = 2 + 3

test \"reads a plain const\" {
  assert PLAIN == 5
}
";

/// §6.6, §11.8, §18.1: both unread constants report E0419 at the calls that panic.
#[test]
fn unread_constants_report_panics_in_their_initializers() {
    let d = Dir::pkg("consts_unread");
    d.write("m.onsa", CONSTS);
    let root = d.arg();
    let (out, doc) = test_json(d.root(), &[&root]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let want = [("m.onsa".to_string(), line_of(CONSTS, "unread")), ("m.onsa".to_string(), line_of(CONSTS, "other"))];
    assert_eq!(positions(&doc, "E0419"), want, "{doc}");
    assert_eq!(codes(&doc), ["E0419"], "{doc}");
    assert!(tests_of(&doc).is_empty(), "{doc}");
    let plain = run(d.root(), &["test", &root]);
    assert_eq!(plain.code, 1, "{}{}", plain.stdout, plain.stderr);
    assert!(plain.stdout.contains("error[E0419]"), "{}", plain.stdout);
    assert!(result_lines(&plain).is_empty(), "no test runs: {}", plain.stdout);
}

/// Reading one of the two constants does not change either diagnostic (§6.6, §15.2).
#[test]
fn both_initializer_panics_are_reported_when_a_test_reads_one_constant() {
    let d = Dir::pkg("consts_read");
    d.write("m.onsa", &format!("{CONSTS}\ntest \"reads a const with a generator\" {{\n  let _ = OTHER\n}}\n"));
    let root = d.arg();
    let (out, doc) = test_json(d.root(), &[&root]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let want = [("m.onsa".to_string(), line_of(CONSTS, "unread")), ("m.onsa".to_string(), line_of(CONSTS, "other"))];
    assert_eq!(positions(&doc, "E0419"), want, "{doc}");
    assert_eq!(codes(&doc), ["E0419"], "{doc}");
    assert!(tests_of(&doc).is_empty(), "{doc}");
}

// ---------------------------------------------------------------- --filter chooses the entries

/// §11.8, §18.2: a filter selecting only module b succeeds. Including the test of
/// module a fails the run at its generator call, and every selected test runs.
#[test]
fn a_filter_makes_the_selected_tests_the_entries() {
    let d = reaching_package("filter_entries");
    let root = d.arg();
    let line = line_of(MODULE_A, "use-a");

    let only_b: &[(&str, &[&str])] = &[
        ("plain", &[PLAIN_LINES[0], PLAIN_LINES[1]]),
        ("plain too", &[PLAIN_LINES[1]]),
        ("b \"", &[PLAIN_LINES[0], PLAIN_LINES[1]]),
    ];
    for (filter, want_ok) in only_b {
        let out = run(d.root(), &["test", "--filter", filter, &root]);
        assert_eq!(out.code, 0, "--filter {filter:?}: {}{}", out.stdout, out.stderr);
        assert!(!out.stdout.contains("E0200"), "--filter {filter:?}: {}", out.stdout);
        let mut want: Vec<String> = want_ok.iter().map(|s| s.to_string()).collect();
        want.sort();
        assert_eq!(sorted_result_lines(&out), want, "--filter {filter:?}: {}", out.stdout);

        let (jout, doc) = test_json(d.root(), &["--filter", filter, &root]);
        assert_eq!(jout.code, 0, "--filter {filter:?}: {}", jout.stdout);
        assert!(diagnostics(&doc).is_empty(), "--filter {filter:?}: {doc}");
        assert!(tests_of(&doc).iter().all(|t| str_of(t, "module") == "b"), "--filter {filter:?}: {doc}");
    }

    let failed = format!("test a \"uses a generator\" failed at a.onsa:{line}:");
    for filter in ["uses a generator", "a \"uses", "", "uses", "s", "\""] {
        let out = run(d.root(), &["test", "--filter", filter, &root]);
        assert_eq!(out.code, 1, "--filter {filter:?}: {}{}", out.stdout, out.stderr);
        let lines = result_lines(&out);
        assert!(lines.first().is_some_and(|l| l.starts_with(&failed)), "{}", out.stdout);
        let all = matches!(filter, "" | "\"");
        assert_eq!(&lines[1..], if all { &PLAIN_LINES[..] } else { &[] }, "{}", out.stdout);
        let (jout, doc) = test_json(d.root(), &["--filter", filter, &root]);
        assert_eq!(jout.code, 1, "--filter {filter:?}");
        assert!(diagnostics(&doc).is_empty(), "{doc}");
        assert_eq!(tests_of(&doc).len(), if all { 3 } else { 1 }, "{doc}");
        let span = span_of(&failure_of(record(&doc, "a", "uses a generator"))["span"]);
        assert_eq!((span.file.as_str(), span.line), ("a.onsa", line), "{doc}");
    }
}

/// Each test reaches a different form. The two initializers for READ and LOW
/// are supplied separately to exercise the two stages of §18.2.
const FORMS: &str = "use std.test.gen

fn direct(n: U32) -> U32 {
  let _ = gen.u32(n, 0)   // use-direct
  n
}

fn leaf(n: U32) -> U32 {
  let _ = gen.u32(n, 0)   // use-chain
  n
}

fn mid(n: U32) -> U32 {
  leaf(n) + 1
}

fn top(n: U32) -> U32 {
  mid(n) + 1
}

const MIDDLE: U32 = LOW + 1
const HIGH: U32 = MIDDLE + 1

pub struct Dice {
  sides: U32,
}

impl Dice {
  pub fn roll(self) -> U32 {
    let _ = gen.u32(self.sides, 4)   // use-method
    self.sides
  }
}

test \"d-direct\" {
  assert direct(1) == 1
}

test \"c-chain\" {
  assert top(1) == 3
}

test \"k-const\" {
  assert READ == 3
}

test \"n-constchain\" {
  assert HIGH == 6
}

test \"m-method\" {
  assert Dice { sides: 6 }.roll() == 6
}

test \"p-plain\" {
  assert true
}
";

/// Filter, number of selected tests and calls that panic after successful evaluation.
const FORM_FILTERS: &[(&str, usize, &[&str])] = &[
    ("d-direct", 1, &["use-direct"]),
    ("c-chain", 1, &["use-chain"]),
    ("k-const", 1, &[]),
    ("n-constchain", 1, &[]),
    ("m-method", 1, &["use-method"]),
    ("p-plain", 1, &[]),
    ("chain", 2, &["use-chain"]),
    ("", 6, &["use-direct", "use-chain", "use-method"]),
];

/// §6.6, §18.2: both initializers fail before selection, even for a filter that matches nothing.
#[test]
fn const_errors_stop_the_command_before_test_selection() {
    let d = Dir::pkg("forms_const");
    let src = format!("{FORMS}\nconst READ: U32 = 10 / 0\nconst LOW: U32 = 20 / 0\n");
    d.write("m.onsa", &src);
    let root = d.arg();
    let want = [("m.onsa".to_string(), line_of(&src, "10 / 0")), ("m.onsa".to_string(), line_of(&src, "20 / 0"))];
    for filter in FORM_FILTERS.iter().map(|x| x.0).chain(["nomatch"]) {
        let (out, doc) = test_json(d.root(), &["--filter", filter, &root]);
        assert_eq!(out.code, 1, "{filter:?}: {}", out.stdout);
        assert_eq!(positions(&doc, "E0419"), want, "{filter:?}: {doc}");
        assert_eq!(codes(&doc), ["E0419"], "{filter:?}: {doc}");
        assert!(tests_of(&doc).is_empty(), "{filter:?}: {doc}");
    }
    let out = run(d.root(), &["test", "--filter", "p-plain", &root]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert!(result_lines(&out).is_empty(), "no test runs: {}", out.stdout);
}

/// §11.8, §18.1, §18.2: after evaluation only failures of selected tests are reported.
#[test]
fn only_selected_tests_report_panics_after_evaluation() {
    let d = Dir::pkg("forms");
    d.write("m.onsa", &format!("{FORMS}\nconst READ: U32 = 3\nconst LOW: U32 = 4\n"));
    for &(filter, count, tags) in FORM_FILTERS {
        let (out, doc) = test_json(d.root(), &["--filter", filter, &d.arg()]);
        assert_eq!(out.code, if tags.is_empty() { 0 } else { 1 }, "{filter:?}: {doc}");
        assert!(diagnostics(&doc).is_empty(), "{filter:?}: {doc}");
        assert_eq!(tests_of(&doc).len(), count, "{filter:?}: {doc}");
        let mut failures: Vec<_> = tests_of(&doc)
            .iter()
            .filter(|t| str_of(t, "status") == "failed")
            .map(|t| {
                let span = span_of(&failure_of(t)["span"]);
                (span.file, span.line)
            })
            .collect();
        failures.sort();
        let want: Vec<_> = tags.iter().map(|t| ("m.onsa".to_string(), line_of(FORMS, t))).collect();
        assert_eq!(failures, want, "{filter:?}: {doc}");
    }
}

// ---------------------------------------------------------------- the order of the stages

/// §18.2: a filter without a match is a usage error before any test runs.
#[test]
fn a_filter_without_a_match_comes_before_the_reach() {
    let d = reaching_package("nomatch_before_reach");
    let root = d.arg();
    for filter in ["nomatch", "Uses", "a  \"uses", "uses  a generator"] {
        for json in [false, true] {
            let mut args = vec!["test"];
            if json {
                args.push("--json");
            }
            args.extend(["--filter", filter, &root]);
            let out = run(d.root(), &args);
            assert_eq!(out.code, 2, "{args:?}: {}{}", out.stdout, out.stderr);
            assert_eq!(out.stdout, "", "{args:?}");
            assert!(!out.stderr.trim().is_empty(), "{args:?}");
        }
    }
}

/// §18.2: the check error in c stops the command before filtering or running tests.
#[test]
fn the_errors_of_the_check_come_before_the_reach() {
    let d = reaching_package("check_before_reach");
    d.write("c.onsa", "pub fn broken() -> I32 {\n  y\n}\n");
    let root = d.arg();
    for filter in [None, Some("uses a generator"), Some("nomatch"), Some("plain")] {
        let mut args = vec![];
        if let Some(f) = filter {
            args.extend(["--filter", f]);
        }
        args.push(&root);
        let (out, doc) = test_json(d.root(), &args);
        assert_eq!(out.code, 1, "{filter:?}: {}{}", out.stdout, out.stderr);
        assert_eq!(codes(&doc), ["E0302"], "{filter:?}: {doc}");
        assert_eq!(positions(&doc, "E0302"), [("c.onsa".to_string(), 2)], "{filter:?}: {doc}");
        assert!(tests_of(&doc).is_empty(), "{filter:?}: {doc}");
    }
}

/// Spec §18.2: the E0200 that does not depend on the target is on the whole package, whatever the
/// filter selects, and it comes before the match of the filter. Each source
/// is a feature this version does not provide for any target: a `target` declaration of the
/// package (§15.2) and a pattern on a `Str` (§7).
#[test]
fn an_e0200_that_does_not_depend_on_the_target_comes_before_the_filter_and_the_reach() {
    let cases: &[(&str, &str)] = &[
        ("target_decl", "target fn open() -> I32\n"),
        ("str_pattern", "fn pattern(s: Str) -> U32 {\n  match s {\n    \"abc\" => 1,\n    _ => 0,\n  }\n}\n"),
    ];
    for (tag, src) in cases {
        let d = reaching_package(tag);
        d.write("c.onsa", src);
        let root = d.arg();

        for filter in [None, Some("plain"), Some("uses a generator"), Some("nomatch")] {
            let mut args = vec![];
            if let Some(f) = filter {
                args.extend(["--filter", f]);
            }
            args.push(&root);
            let (out, doc) = test_json(d.root(), &args);
            assert_eq!(out.code, 1, "{tag} {filter:?}: {}{}", out.stdout, out.stderr);
            assert!(tests_of(&doc).is_empty(), "{tag} {filter:?}: {doc}");
            let e0200 = positions(&doc, "E0200");
            assert!(!e0200.is_empty() && e0200.iter().all(|(f, _)| f == "c.onsa"), "{tag} {filter:?}: {doc}");
        }
    }
}

// ---------------------------------------------------------------- onsa check

/// §11.8, §15.2: `onsa check` does not run the test that calls the generator.
#[test]
fn check_does_not_report_a_use_that_a_test_reaches() {
    let d = reaching_package("check_silent");
    let root = d.arg();
    let out = run(d.root(), &["check", &root]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(!out.stdout.contains("E0200"), "{}", out.stdout);
    let out = run(d.root(), &["check", "--json", &root]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(diagnostics(&doc_of(&out)).is_empty(), "{}", out.stdout);
}
