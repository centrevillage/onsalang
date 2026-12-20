//! The failure of `std.test.check` and of the generators in `onsa test --json`, and the `--seed` of `Random` (M5-01 U1/t; spec §11.8,
//! §18.1, §18.2; S-554, S-1262, S-269, S-245, S-552): the `kind`, the `span`, the `calls` and the `input` of a failure, the values
//! of a test that depend on its name and `--seed` only, and the usage mistakes of `--seed`. One run of one package holds every
//! shape of a failure, and the runs of the `--seed` forms are started together on threads (a package of two tests each), so the
//! file adds a few processes and not a few dozen. The value that a counterexample of a wide range has is not promised (§11.8:
//! the distribution is not), so the tests ask only for what the range fixes: the range of one point, the pair of one point,
//! and a value that is in the range.

use crate::test_support;

use serde_json::Value;
use std::thread;
use test_support::*;

const FAILURES: &str = r##"use std.test.{check, gen}

test "always false" {
  check(10, gen.u32(0, 9), fn(_) { false })
}

test "one point" {
  check(3, gen.u32(5, 5), fn(_) { false })
}

test "a pair" {
  check(3, gen.pair(gen.u32(5, 5), gen.f32(1.0, 1.0)), fn(_) { false })
}

test "an assert in the property" {
  check(3, gen.u32(5, 5), fn(x: U32) -> Bool {
    assert x == 6
    true
  })
}

test "an index out of range in the property" {
  check(3, gen.u32(3, 3), fn(i: U32) -> Bool {
    let xs: [U32; 3] = [1, 2, 3]
    xs[i] == 0
  })
}

test "zero cases" {
  check(0, gen.u32(0, 9), fn(_) { false })
}

test "a range with lo above hi" {
  let _ = gen.u32(9, 0)
}
"##;

fn failed<'a>(doc: &'a Value, name: &str) -> &'a Value {
    failure_of(record(doc, "m", name))
}

/// S-554 (3)(4), S-1262, §11.8, §18.1: a counterexample of `check` is a failure of `"assert"` at the call of `check` with no
/// `calls`, and it holds the value that was checked in `input` (a `Show` string, S-1262 4: the range of one point fixes it, so
/// `"5"` and `"(5, 1.0)"`). A failure in the property is at the position inside it, with the call of `check` in `calls`, and
/// its `kind` is the one of the failure (an `assert` is `"assert"`, an index out of range is `"panic"`) and not the one of
/// `check`; the failed `assert` has `left` and `right` (S-1261) and `input` is the value that the property had.
#[test]
fn a_failed_check_has_its_kind_its_positions_and_its_input() {
    let d = Dir::pkg("check_failures");
    d.write("m.onsa", FAILURES);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);

    // The range of 0 to 9 does not fix the value: the input is a number of the range.
    let f = failed(&doc, "always false");
    assert_eq!(str_of(f, "kind"), "assert", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 4, 3, 4, 44), "{f}");
    assert!(call_spans(f).is_empty(), "{f}");
    let n: u32 = str_of(f, "input").parse().unwrap_or_else(|_| panic!("input is a U32: {f}"));
    assert!(n <= 9, "{f}");

    let f = failed(&doc, "one point");
    assert_eq!(str_of(f, "kind"), "assert", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 8, 3, 8, 43), "{f}");
    assert!(call_spans(f).is_empty(), "{f}");
    assert_eq!(str_of(f, "input"), "5", "{f}");

    let f = failed(&doc, "a pair");
    assert_eq!(str_of(f, "kind"), "assert", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 12, 3, 12, 72), "{f}");
    assert!(call_spans(f).is_empty(), "{f}");
    assert_eq!(str_of(f, "input"), "(5, 1.0)", "{f}");

    let f = failed(&doc, "an assert in the property");
    assert_eq!(str_of(f, "kind"), "assert", "{f}");
    assert_eq!(str_of(f, "message"), "assert x == 6", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 17, 5, 17, 18), "{f}");
    let calls = call_spans(f);
    assert_eq!(calls.len(), 1, "{f}");
    assert_eq!((calls[0].line, calls[0].col), (16, 3), "{f}");
    assert_eq!(str_of(f, "left"), "5", "{f}");
    assert_eq!(str_of(f, "right"), "6", "{f}");
    assert_eq!(str_of(f, "input"), "5", "{f}");

    let f = failed(&doc, "an index out of range in the property");
    assert_eq!(str_of(f, "kind"), "panic", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 25, 5, 25, 10), "{f}");
    let calls = call_spans(f);
    assert_eq!(calls.len(), 1, "{f}");
    assert_eq!((calls[0].line, calls[0].col), (23, 3), "{f}");
    assert_eq!(str_of(f, "input"), "3", "{f}");

    // A count of 0 runs no case, so it passes.
    assert_eq!(str_of(record(&doc, "m", "zero cases"), "status"), "ok", "{doc}");

    // S-269 (2): a range with lo above hi panics at the call of the generator, a failure of `"panic"` that has no `input` (nothing
    // was drawn) and no `calls`.
    let f = failed(&doc, "a range with lo above hi");
    assert_eq!(str_of(f, "kind"), "panic", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 34, 11, 34, 24), "{f}");
    assert!(call_spans(f).is_empty(), "{f}");
    assert!(f.get("input").is_none(), "{f}");
}

/// spec/tools.md §4: the text shows the values that the failure has (`left`, `right` and `input` of the JSON) on indented lines
/// after the message. The form of a line is not promised; the tests hold the one form `<name>: <value>` (S-1261 G6).
#[test]
fn the_text_of_a_failed_check_shows_its_input() {
    let d = Dir::pkg("check_failures_text");
    d.write("m.onsa", FAILURES);
    let out = run(d.root(), &["test", &d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let values = |name: &str| -> Vec<String> {
        let head = format!("test m \"{name}\" failed at ");
        let mut lines = out.stdout.lines().skip_while(|l| !l.starts_with(&head));
        assert!(lines.next().is_some(), "{name}: {}", out.stdout);
        lines.take_while(|l| l.starts_with(' ')).map(|l| l.trim_start().to_string()).collect()
    };
    assert_eq!(values("one point"), ["input: 5"]);
    assert_eq!(values("a pair"), ["input: (5, 1.0)"]);
    assert_eq!(values("an assert in the property"), ["left: 5", "right: 6", "input: 5"]);
}

const CONVERSION: &str = "test \"a conversion out of range\" {\n  let x: F32 = -1.1\n  let _ = U8.trunc(x)\n}\n";

/// S-552, spec/tools.md §4, §6.3: the value in the message of a panic is the `Show` of the F32, the shortest decimal that reads
/// back, not the F64 that it widens to (`-1.100000023841858`). The words around it are the ones of the decision S-552
/// (the message is not promised by the spec, §18.1, but the number in it is).
#[test]
fn a_float_in_a_panic_message_is_the_shown_f32() {
    let d = Dir::pkg("trunc_message");
    d.write("m.onsa", CONVERSION);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let f = failure_of(record(&doc, "m", "a conversion out of range"));
    assert_eq!(str_of(f, "kind"), "panic", "{f}");
    assert_eq!(str_of(f, "message"), "-1.1 is out of range for U8", "{f}");
}

const RANDOM: &str = r##"use std.test.{check, gen}

test "first" {
  check(5, gen.u32(0, U32.MAX), fn(_) { true })
  check(5, gen.u32(0, U32.MAX), fn(_) { false })
}

test "second" {
  check(5, gen.u32(0, U32.MAX), fn(_) { false })
}
"##;

/// The document of the run `name`.
fn run_of<'a>(docs: &'a [(&str, Out, Value)], name: &str) -> &'a Value {
    &docs.iter().find(|(n, _, _)| *n == name).expect("a run").2
}

/// `(name, input)` of every record: the string that each failed test shows.
fn inputs(doc: &Value) -> Vec<(String, String)> {
    tests_of(doc).iter().map(|t| (str_of(t, "name").to_string(), str_of(failure_of(t), "input").to_string())).collect()
}

/// S-245 (1)(2)(3)(4), §11.8: the values of `Random` of a test come of its full name and of `--seed` only. So the input of a
/// test is the same whether the other tests ran before it or not (the run of every test and the run that `--filter`
/// selects one of; the first test passes a `check` before the one that fails, so it has drawn values), `--seed 0` is the run without `--seed`, `--seed 007` is `--seed 7` (a decimal of digits, the leading zeros
/// are the value 7), and `18446744073709551615` (the largest `U64`) is accepted. That two seeds give two values, or two tests
/// of two names two values, is not promised, so it is not asked.
#[test]
fn the_values_of_random_come_of_the_name_and_the_seed() {
    let d = Dir::pkg("check_random");
    d.write("m.onsa", RANDOM);
    let path = d.arg();
    let runs: Vec<(&str, Vec<&str>)> = vec![
        ("plain", vec![]),
        ("filter", vec!["--filter", "second"]),
        ("seed0", vec!["--seed", "0"]),
        ("seed007", vec!["--seed", "007"]),
        ("seed7", vec!["--seed", "7"]),
        ("largest", vec!["--seed", "18446744073709551615"]),
    ];
    let docs: Vec<(&str, Out, Value)> = thread::scope(|s| {
        let handles: Vec<_> = runs
            .iter()
            .map(|(name, extra)| {
                let (d, path) = (&d, &path);
                s.spawn(move || {
                    let mut args: Vec<&str> = extra.clone();
                    args.push(path);
                    let (out, doc) = test_json(d.root(), &args);
                    (*name, out, doc)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("a run")).collect()
    });
    for (name, out, _) in &docs {
        assert_eq!(out.code, 1, "{name}: {}{}", out.stdout, out.stderr);
    }

    assert_eq!(tests_of(run_of(&docs, "plain")).len(), 2);
    assert_eq!(tests_of(run_of(&docs, "filter")).len(), 1);
    let all = inputs(run_of(&docs, "plain"));
    let second = all.iter().find(|(n, _)| n == "second").expect("second");
    assert_eq!(inputs(run_of(&docs, "filter")), vec![second.clone()], "--filter changes the values of a test");

    assert_eq!(
        tests_of(run_of(&docs, "seed0")),
        tests_of(run_of(&docs, "plain")),
        "--seed 0 is the run without --seed"
    );
    assert_eq!(tests_of(run_of(&docs, "seed007")), tests_of(run_of(&docs, "seed7")), "--seed 007 is --seed 7");
    assert_eq!(tests_of(run_of(&docs, "largest")).len(), 2);
}

/// S-245 (4), §18.2: the value of `--seed` is a decimal of digits only that fits a `U64`; anything else is a mistake of the
/// usage, exit code 2, with nothing on the standard output (spec §18.2: with `--json` too). The package passes, so a
/// run that took the value would end with 0.
#[test]
fn a_seed_that_is_not_a_u64_in_digits_is_a_usage_error() {
    let d = Dir::pkg("check_bad_seed");
    d.write("m.onsa", "test \"passes\" {\n  assert true\n}\n");
    let path = d.arg();
    let forms: Vec<Vec<&str>> = vec![
        vec!["--seed", "+7"],
        vec!["--seed", "-1"],
        vec!["--seed", "0x10"],
        vec!["--seed", "1_000"],
        vec!["--seed", ""],
        vec!["--seed", "18446744073709551616"],
    ];
    let outs: Vec<(Vec<&str>, Out)> = thread::scope(|s| {
        let handles: Vec<_> = forms
            .iter()
            .map(|form| {
                let (d, path) = (&d, &path);
                s.spawn(move || {
                    let mut args: Vec<&str> = vec!["test", "--json"];
                    args.extend(form.iter().copied());
                    args.push(path);
                    (form.clone(), run(d.root(), &args))
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("a run")).collect()
    });
    for (form, out) in &outs {
        assert_eq!(out.code, 2, "{form:?}: {}{}", out.stdout, out.stderr);
        assert!(out.stdout.is_empty(), "{form:?}: {}", out.stdout);
        assert!(!out.stderr.is_empty(), "{form:?} says nothing");
    }
}

const RENDERED: &str = r##"use std.dsp.test.impulse
use std.test.{check, gen}

flow gain(x: F32 at sample, g: F32 at block) -> F32 at sample {
  x * g
}

flow bad(x: F32 at sample, n: U32 at block) -> F32 at sample {
  let k: U32 = n - 1
  x * F32.from(k)
}

fn after_render(g: F32) -> Bool uses {Alloc} {
  let o = gain.render(gain.Params { g: g }, impulse(4), 48000.0)
  let first: U32 = 0
  o.out[first] == 0.0
}

test "a counterexample after a render" {
  check(3, gen.f32(0.5, 0.5), after_render)
}

test "an assert after a render in the property" {
  check(3, gen.f32(0.5, 0.5), fn(g: F32) -> Bool {
    let o = gain.render(gain.Params { g: g }, impulse(4), 48000.0)
    let first: U32 = 0
    assert o.out[first] == 0.0
    true
  })
}

test "a panic of a flow in the property" {
  check(3, gen.u32(0, 0), fn(n: U32) -> Bool {
    let o = bad.render(bad.Params { n: n }, impulse(4), 48000.0)
    o.out.len() == 4
  })
}
"##;

/// S-1441 (1), §11.8, §18.1: a property of `check` may render a flow (`uses {Alloc}`), and the failures of such a property are the ones of
/// any other property. A property that is false after the render is a counterexample of `check`: `kind` is `"assert"`, the span is the
/// call of `check`, there are no `calls`, and `input` is the value the property had (`gen.f32(0.5, 0.5)` gives `0.5`). A failed `assert` after
/// the render is at the `assert` with the call of `check` in `calls`, and `left`, `right` and `input` are the shown values. A panic in the
/// flow that the property rendered (an overflow of `n - 1` for `n` of 0, in the block stage of `bad`) has its `kind` `"panic"` at the expression
/// in the flow, and `calls` holds the call of `render` in the property and then the call of `check` in the body of the test, from the inside out;
/// `input` is the value that `check` was running (`gen.u32(0, 0)` gives `0`).
#[test]
fn a_failed_check_that_renders_has_its_input_and_the_calls() {
    let d = Dir::pkg("check_render_failures");
    d.write("m.onsa", RENDERED);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);

    let f = failed(&doc, "a counterexample after a render");
    assert_eq!(str_of(f, "kind"), "assert", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 20, 3, 20, 44), "{f}");
    assert!(call_spans(f).is_empty(), "{f}");
    assert_eq!(str_of(f, "input"), "0.5", "{f}");

    let f = failed(&doc, "an assert after a render in the property");
    assert_eq!(str_of(f, "kind"), "assert", "{f}");
    assert_eq!(str_of(f, "message"), "assert o.out[first] == 0.0", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 27, 5, 27, 31), "{f}");
    let calls = call_spans(f);
    assert_eq!(calls.len(), 1, "{f}");
    assert_eq!((calls[0].line, calls[0].col), (24, 3), "{f}");
    assert_eq!(str_of(f, "left"), "0.5", "{f}");
    assert_eq!(str_of(f, "right"), "0.0", "{f}");
    assert_eq!(str_of(f, "input"), "0.5", "{f}");

    let f = failed(&doc, "a panic of a flow in the property");
    assert_eq!(str_of(f, "kind"), "panic", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 9, 16, 9, 21), "{f}");
    let calls = call_spans(f);
    assert_eq!(calls.len(), 2, "{f}");
    assert_eq!((calls[0].line, calls[0].col), (34, 13), "{f}");
    assert_eq!((calls[1].line, calls[1].col), (33, 3), "{f}");
    assert_eq!(str_of(f, "input"), "0", "{f}");
}
