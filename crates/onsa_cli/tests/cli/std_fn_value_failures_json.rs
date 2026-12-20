//! The failure inside a `std` function that is called as a value (M5-01 U2/t; spec §6.1, §18.1; S-1304): the value of a
//! `target` declaration of `std` (`assert_near`, `check`) that is called with `.(` fails with the position of the declaration of
//! `std` as its `span` and the call `.(` as its `calls` (a function value has no position of its own in a test: the
//! call is the only position in the body that the test wrote). One run of one package holds both.

use crate::test_support;

use test_support::*;

const SRC: &str = r##"use std.dsp.test.assert_near
use std.test.{check, gen}

test "assert_near as a value fails" {
  let f = assert_near
  f.(1.0, 2.0, 0.1)
}

test "check as a value fails" {
  let c = check::[U32]
  c.(3, gen.u32(5, 5), fn(x: U32) -> Bool { false })
}
"##;

/// S-1304 (§18.1: "`span` は panic した式の位置"、"`calls` は …呼び出しの位置の並び"): `assert_near` as a value, called with `.(`,
/// fails (the difference 1.0 is over the tolerance 0.1) with `kind` `"assert"`, a `span` in the file of `std` that declares it
/// (`std/dsp/test.onsa`, §11.8; the line is not fixed) and one call, the `.(` of the body. `check` as a value fails the same way, with its counterexample
/// as `input` (`"5"`: the range has one point).
#[test]
fn a_failure_in_a_std_function_called_as_a_value_is_in_std_with_the_call_in_calls() {
    let d = Dir::pkg("std_fn_value_failures");
    d.write("m.onsa", SRC);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);

    let f = failure_of(record(&doc, "m", "assert_near as a value fails"));
    assert_eq!(str_of(f, "kind"), "assert", "{f}");
    assert_eq!(span_of(&f["span"]).file, "std/dsp/test.onsa", "{f}");
    assert_eq!(call_spans(f), vec![span("m.onsa", 6, 3, 6, 20)], "{f}");

    let f = failure_of(record(&doc, "m", "check as a value fails"));
    assert_eq!(str_of(f, "kind"), "assert", "{f}");
    assert!(span_of(&f["span"]).file.starts_with("std/"), "{f}");
    assert_eq!(str_of(f, "input"), "5", "{f}");
    assert_eq!(call_spans(f), vec![span("m.onsa", 11, 3, 11, 53)], "{f}");
}
