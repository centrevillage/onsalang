//! The CLI of `onsa test --flows` (M5-06 U4/t; spec §11.6, §11.7, §11.8, §13.4, §15.2, §15.5, §18.1, §18.2, spec/tools.md §4;
//! S-308, S-573, S-1125, S-1435, and S-1450 where it is named). The tests are written from the spec only, before the flag exists.
//!
//! The flows are small (a state of at most one `prev~`, one or two inputs). What the spec does not promise is not asked: the number of the points,
//! their combinations, the length of a run, the values of the random points, the form of a line of a flow in the text (the
//! text of the flows is a gap of spec/tools.md §4, so the tests of the text hold only the weakest reading, marked GAP-TEXT),
//! and the words of a message. The position and the `kind` of a failure of a flow that has no expression of the writer (the point
//! is not finite, the number of events) are the provisional ones of S-1450 (3), and the sum of the summary line is the one of S-1450 (5);
//! the tests that hold them say so. The 7 tests start 20 children in all.

use crate::test_support::*;
use serde_json::Value;
use std::process::Command;

fn without_cc(d: &Dir, args: &[&str]) -> Out {
    let empty = Dir::bare("flows_no_tools");
    let o = Command::new(ONSA).current_dir(d.root()).args(args).env("PATH", empty.root()).output().unwrap();
    Out {
        code: code(&o),
        stdout: String::from_utf8(o.stdout).unwrap(),
        stderr: String::from_utf8_lossy(&o.stderr).into_owned(),
    }
}

/// A package of the manifest that every package of this file has (an `@export` flow needs no target for `onsa test`, §14.2) and the files.
fn pkg(name: &str, files: &[(&str, &str)]) -> Dir {
    let d = Dir::bare(name);
    d.write(
        "onsa.toml",
        &format!("[package]\nname = \"{name}\"\nedition = \"2026\"\n\n[export]\nprefix = \"{name}_\"\n"),
    );
    for (file, src) in files {
        d.write(file, src);
    }
    d
}

fn lines(r: &Out) -> Vec<&str> {
    r.stdout.lines().collect()
}

/// The exit code 2 of a usage mistake: nothing on the standard output (with `--json` too, §18.2), a sentence on the standard error.
fn assert_usage_error(name: &str, r: &Out) {
    assert_eq!(r.code, 2, "{name}: {}{}", r.stdout, r.stderr);
    assert!(r.stdout.is_empty(), "{name}: {}", r.stdout);
    assert!(!r.stderr.is_empty(), "{name} says nothing");
}

fn flows_of(doc: &Value) -> &Vec<Value> {
    doc["flows"].as_array().unwrap_or_else(|| panic!("flows is an array: {doc}"))
}

fn tests_in(doc: &Value) -> &Vec<Value> {
    doc["tests"].as_array().unwrap_or_else(|| panic!("tests is an array: {doc}"))
}

/// `(module, name, status)` of every record of `flows`, in the order of the document.
fn flow_keys(doc: &Value) -> Vec<(String, String, String)> {
    flows_of(doc)
        .iter()
        .map(|f| (str_of(f, "module").to_string(), str_of(f, "name").to_string(), str_of(f, "status").to_string()))
        .collect()
}

/// `(module, name)` of every record of `tests`, in the order of the document.
fn test_keys(doc: &Value) -> Vec<(String, String)> {
    tests_in(doc).iter().map(|t| (str_of(t, "module").to_string(), str_of(t, "name").to_string())).collect()
}

fn key(module: &str, name: &str) -> (String, String) {
    (module.to_string(), name.to_string())
}

fn flow_rec<'a>(doc: &'a Value, module: &str, name: &str) -> &'a Value {
    flows_of(doc)
        .iter()
        .find(|f| str_of(f, "module") == module && str_of(f, "name") == name)
        .unwrap_or_else(|| panic!("no record of the flow {module}.{name}: {doc}"))
}

/// The text of `input` of a failure. §18.1 gives `input` to a failure as a `Show` string for `check`; what a flow shows there (the values of the point, S-1450 (3))
/// is not fixed to a string or to an object, so the tests read the text of whatever is there.
fn input_text(f: &Value) -> String {
    match f.get("input") {
        Some(Value::String(s)) => s.clone(),
        Some(v) => v.to_string(),
        None => panic!("the failure has no input: {f}"),
    }
}

/// What every failure of a flow has: `message`, `span` in the file and `calls` (an array) (§18.1), and the point in `input` (S-1450 (3), the
/// provisional reading: §18.1 gives `input` to a failure of `check` only).
fn failure_fields(rec: &Value) -> &Value {
    assert_eq!(str_of(rec, "status"), "failed", "{rec}");
    let f = failure_of(rec);
    assert!(f["message"].as_str().is_some_and(|m| !m.is_empty()), "{f}");
    assert!(f["calls"].is_array(), "{f}");
    assert_eq!(str_of(&f["span"], "file"), "m.onsa", "{f}");
    assert!(!input_text(f).is_empty(), "{f}");
    f
}

const OK_SRC: &str = r##"@export
pub flow gain(
  x: F32 at sample,
  @param(min: 0.0, max: 2.0, default: 1.0)
  g: F32 at block,
) -> F32 at sample {
  x * g
}

@export
pub flow host_defaults(
  x: F32 at sample,
  @host(tempo) tempo: F64 at block,
  @host(beat) beat: F64 at block,
  @host(bar_start) bar: F64 at block,
  @host(sig_num) num: U16 at block,
  @host(sig_den) den: U16 at block,
) -> F32 at sample {
  let tbl: [F32; 2] = [1.0, 1.0]
  let same = tempo == 120.0 && beat == 0.0 && bar == 0.0 && num == 4 && den == 4
  let i: U32 = if same { 0 } else { 9 }
  x * tbl[i]
}

@export
pub flow rate_is_48k(x: F32 at sample) -> F32 at sample {
  let tbl: [F32; 2] = [1.0, 1.0]
  let i: U32 = if sample_rate() == 48000.0 { 0 } else { 9 }
  x * tbl[i]
}

@export
pub flow input_in_range(x: F32 at sample) -> F32 at sample {
  let tbl: [F32; 2] = [1.0, 1.0]
  let i: U32 = if x > 1.0 || x < -1.0 { 9 } else { 0 }
  x * tbl[i]
}

@export
pub flow smooth(
  x: F32 at sample,
  @param(min: 0.0, max: 0.9, default: 0.5)
  a: F32 at block,
) -> F32 at sample {
  let y: F32 = x * (1.0 - a) + prev~(^y) * a
  y
}

@export
pub flow stereo(x: [F32; 2] at sample) -> F32 at sample {
  let tbl: [F32; 2] = [1.0, 1.0]
  let bad = x[0] > 1.0 || x[0] < -1.0 || x[1] > 1.0 || x[1] < -1.0
  let i: U32 = if bad { 9 } else { 0 }
  x[0] * tbl[i]
}

@export
pub flow delay_time(x: F32 at sample, seconds: F32 at init) -> F32 at sample {
  x * (seconds + 1.0)
}

flow hidden_boom(x: F32 at sample, n: U32 at block) -> F32 at sample {
  let tbl: [F32; 2] = [0.0, 1.0]
  x * tbl[n + 9]
}

pub flow pub_boom(x: F32 at sample, n: U32 at block) -> F32 at sample {
  let tbl: [F32; 2] = [0.0, 1.0]
  x * tbl[n + 9]
}
"##;

/// §18.2, §11.7, S-1125 (6), S-308 (6): a package whose exported flows all pass. Exit code 0, no test (so `tests` is [] and is there), and `flows`
/// has a record for each flow that is checked or skipped, in the order of `(module, name)`: `ok` for the six, `skipped` with a `reason` for the one
/// with an `init` input (a skipped flow does not fail the run). A record of `ok` has no `failure` and no `reason`. The flows are made so that a point that is not
/// promised would fail: `host_defaults` panics unless the five `@host` inputs have their default (120.0, 0.0, 0.0, 4, 4), `rate_is_48k` unless
/// `sample_rate()` is 48000.0, `input_in_range` and `stereo` (a `[F32; 2]` `sample` input, which is not skipped) unless every value is in -1.0 to 1.0. The two flows that
/// would panic for any point (`hidden_boom` has no `@export`, `pub_boom` is only `pub`) are not checked: they are in no record and in no line. A run without the flag
/// has no `flows`. The text holds only the weakest reading (GAP-TEXT: tools.md §4 has no line for a flow): a line that is not a result of a test names each
/// checked flow by its path, no line names a flow that is not checked, no line of a test (none is written), and the summary line begins with the sum of the
/// checked flows (S-1450 (5): the tests and the flows are counted together, and `skipped` is not counted).
#[test]
fn a_package_of_passing_flows_is_reported_and_only_the_exported_are_checked() {
    let d = pkg("flows_ok", &[("m.onsa", OK_SRC)]);
    let path = d.arg();
    let text = run(d.root(), &["test", "--flows", &path]);
    let as_json = run(d.root(), &["test", "--flows", "--json", &path]);
    let plain = run(d.root(), &["test", "--json", &path]);
    for (name, r) in [("text", &text), ("json", &as_json), ("plain", &plain)] {
        assert_eq!(r.code, 0, "{name}: {}{}", r.stdout, r.stderr);
    }

    let checked = ["gain", "host_defaults", "input_in_range", "rate_is_48k", "smooth", "stereo"];
    let out = lines(&text);
    assert!(out.iter().all(|l| !l.starts_with("test ")), "a line of a test: {}", text.stdout);
    for name in checked {
        let path = format!("m.{name}");
        assert!(out.iter().any(|l| l.contains(&path)), "GAP-TEXT: no line names {path}: {}", text.stdout);
    }
    assert!(!text.stdout.contains("boom"), "a flow that is not exported is in the text: {}", text.stdout);
    assert!(out.last().is_some_and(|l| l.starts_with("6 passed, 0 failed")), "S-1450 (5): {}", text.stdout);

    let doc = doc_of(&as_json);
    assert_eq!(doc["diagnostics"], serde_json::json!([]), "{doc}");
    assert_eq!(tests_in(&doc).len(), 0, "{doc}");
    let want: Vec<(String, String, String)> = [
        ("delay_time", "skipped"),
        ("gain", "ok"),
        ("host_defaults", "ok"),
        ("input_in_range", "ok"),
        ("rate_is_48k", "ok"),
        ("smooth", "ok"),
        ("stereo", "ok"),
    ]
    .iter()
    .map(|(n, s)| ("m".to_string(), n.to_string(), s.to_string()))
    .collect();
    assert_eq!(flow_keys(&doc), want, "{doc}");
    for f in flows_of(&doc) {
        assert!(f.get("failure").is_none(), "{f}");
        if str_of(f, "status") == "ok" {
            assert!(f.get("reason").is_none(), "{f}");
        }
    }
    let skipped = flow_rec(&doc, "m", "delay_time");
    assert!(str_of(skipped, "reason").contains("seconds"), "the reason names the input: {skipped}");
    assert!(!as_json.stdout.contains("boom"), "a flow that is not exported is in the JSON: {}", as_json.stdout);

    // Without the flag the document is the one of today: there is no `flows`.
    let doc = doc_of(&plain);
    assert!(doc.get("flows").is_none(), "{doc}");
    assert_eq!(tests_in(&doc).len(), 0, "{doc}");
}

const FAIL_SRC: &str = r##"@export
pub flow fine(x: F32 at sample) -> F32 at sample {
  x
}

@export
pub flow inf_at_max(
  x: F32 at sample,
  @param(min: 0.0, max: 2.0, default: 1.0)
  g: F32 at block,
) -> F32 at sample {
  let bad: F32 = if g >= 2.0 { F32.INFINITY } else { 0.0 }
  x + bad
}

@export
pub flow panic_at_min(
  x: F32 at sample,
  @param(min: 1, max: 8, default: 4)
  n: U32 at block,
) -> F32 at sample {
  let tbl: [F32; 2] = [0.0, 1.0]
  let i: U32 = if n <= 1 { 9 } else { 0 }
  x * tbl[i]
}

@export
pub flow panic_on_true(
  x: F32 at sample,
  @param(default: false)
  on: Bool at block,
) -> F32 at sample {
  let tbl: [F32; 2] = [0.0, 1.0]
  let i: U32 = if on { 9 } else { 0 }
  x * tbl[i]
}

@export
pub flow diverge_on_impulse(
  x: F32 at sample,
  @param(min: 0.0, max: 2.0, default: 0.5)
  a: F32 at block,
) -> F32 at sample {
  let g: F32 = if a >= 2.0 { 1.0e30 } else { a * 0.5 }
  let y: F32 = x + prev~(^y) * g
  y
}

@export
pub flow panic_on_event(e: U32 at event) -> U32 at sample {
  let tbl: [U32; 2] = [1, 2]
  let v: U32 = tbl[e +| 2]
  v at sample
}
"##;

/// §18.2, §11.7, §11.8, §18.1, S-1125, S-1450 (3), S-1435: each flow below passes at the point of every `default` and fails only at an end that
/// the sweep must try (or on an event): `inf_at_max` has an infinity as the output only at `max` (2.0; `min` is 0.0 and `default` 1.0), `panic_at_min` indexes out of range
/// only at `min` (1; `default` is 4), `panic_on_true` only for `true` (the `default` is `false`; `Bool` has both values, S-1125 (1)), `diverge_on_impulse` has a feedback
/// of the gain 1.0e30 at `max` (the impulse makes 1.0, 1.0e30 and then an infinity; silence does not), and `panic_on_event` indexes out of range for every
/// event of its input (the saturating sum keeps the position the same for any value of the event, which the spec does not fix). `fine` passes.
/// The run fails (exit code 1) and each failed record has `message`, `calls`, the point in `input` and a `span` in `m.onsa`. A panic of the body is `kind` `"panic"` at the
/// expression that panicked (§18.1: the position of the expression, here `tbl[i]` and `tbl[e +| 2]`), and `input` shows the end that was tried (`true` and `1`).
/// A failure that has no expression of the writer (an output that is not finite) is `"assert"` at the name of the flow with no `calls` (S-1450 (3), a
/// provisional reading), and its `input` shows the `max` (`2.0`). The records are in the order of the names. The text: exit code 1, no line of a
/// test, the path of each failed flow is on a line (GAP-TEXT), and the summary begins with 1 passed and 5 failed (S-1450 (5)).
#[test]
fn each_kind_of_failure_of_a_flow_has_its_kind_its_position_and_its_point() {
    let d = pkg("flows_fail", &[("m.onsa", FAIL_SRC)]);
    let path = d.arg();
    let as_json = run(d.root(), &["test", "--flows", "--json", &path]);
    let text = run(d.root(), &["test", "--flows", &path]);
    assert_eq!(as_json.code, 1, "{}{}", as_json.stdout, as_json.stderr);
    assert_eq!(text.code, 1, "{}{}", text.stdout, text.stderr);

    let doc = doc_of(&as_json);
    assert_eq!(doc["diagnostics"], serde_json::json!([]), "{doc}");
    let want: Vec<(String, String, String)> = [
        ("diverge_on_impulse", "failed"),
        ("fine", "ok"),
        ("inf_at_max", "failed"),
        ("panic_at_min", "failed"),
        ("panic_on_event", "failed"),
        ("panic_on_true", "failed"),
    ]
    .iter()
    .map(|(n, s)| ("m".to_string(), n.to_string(), s.to_string()))
    .collect();
    assert_eq!(flow_keys(&doc), want, "{doc}");
    assert!(flow_rec(&doc, "m", "fine").get("failure").is_none(), "{doc}");

    // S-1450 (3): the output that is not finite and the feedback that diverges have no expression of the writer: `"assert"` at the name.
    let f = failure_fields(flow_rec(&doc, "m", "inf_at_max"));
    assert_eq!(str_of(f, "kind"), "assert", "S-1450 (3): {f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 7, 10, 7, 20), "S-1450 (3): {f}");
    assert!(call_spans(f).is_empty(), "S-1450 (3): {f}");
    assert!(input_text(f).contains("2.0"), "the point is the max: {f}");

    let f = failure_fields(flow_rec(&doc, "m", "diverge_on_impulse"));
    assert_eq!(str_of(f, "kind"), "assert", "S-1450 (3): {f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 39, 10, 39, 28), "S-1450 (3): {f}");
    assert!(call_spans(f).is_empty(), "S-1450 (3): {f}");
    assert!(input_text(f).contains("2.0"), "the point is the max: {f}");

    // §18.1: a panic of the body is "panic" at the expression. Not the lines of S-1450: the position is the one of the expression.
    let f = failure_fields(flow_rec(&doc, "m", "panic_at_min"));
    assert_eq!(str_of(f, "kind"), "panic", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 24, 7, 24, 13), "{f}");
    assert!(input_text(f).contains('1'), "the point is the min: {f}");

    let f = failure_fields(flow_rec(&doc, "m", "panic_on_true"));
    assert_eq!(str_of(f, "kind"), "panic", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 35, 7, 35, 13), "{f}");
    assert!(input_text(f).contains("true"), "the point is true: {f}");

    let f = failure_fields(flow_rec(&doc, "m", "panic_on_event"));
    assert_eq!(str_of(f, "kind"), "panic", "{f}");
    assert_eq!(span_of(&f["span"]), span("m.onsa", 52, 16, 52, 27), "{f}");

    let out = lines(&text);
    assert!(out.iter().all(|l| !l.starts_with("test ")), "a line of a test: {}", text.stdout);
    for name in ["inf_at_max", "panic_at_min", "panic_on_true", "diverge_on_impulse", "panic_on_event"] {
        let path = format!("m.{name}");
        assert!(out.iter().any(|l| l.contains(&path)), "GAP-TEXT: no line names {path}: {}", text.stdout);
    }
    assert!(out.last().is_some_and(|l| l.starts_with("1 passed, 5 failed")), "S-1450 (5): {}", text.stdout);
}

const SKIP_SRC: &str = r##"@export
pub flow with_init(x: F32 at sample, seconds: F32 at init) -> F32 at sample {
  x * (seconds + 1.0)
}

@export
pub flow int_sample(count: U32 at sample) -> F32 at sample {
  F32.from(count)
}

@export
pub flow bool_sample(x: F32 at sample, gate: Bool at sample) -> F32 at sample {
  if gate { x } else { 0.0 }
}

@export
pub flow mixed(gate: Bool at sample, gain: F32 at init, x: F32 at sample, n: U32 at sample) -> F32 at sample {
  if gate { x * gain } else { F32.from(n) }
}
"##;

/// §18.2, S-1125 (5), §18.1: a flow with an `init` input, with an integer `sample` input, and with a `Bool` `sample` input is not checked: its record is `skipped`
/// with a `reason` that names the input (`seconds`, `count`, `gate`), and it is not a failure. A package whose flows are all skipped ends with the exit code 0
/// (and has no `failure` anywhere), `tests` is [].
#[test]
fn flows_that_get_no_value_are_skipped_with_the_name_of_the_input_and_do_not_fail_the_run() {
    let d = pkg("flows_skipped", &[("m.onsa", SKIP_SRC)]);
    let r = run(d.root(), &["test", "--flows", "--json", &d.arg()]);
    assert_eq!(r.code, 0, "{}{}", r.stdout, r.stderr);
    let doc = doc_of(&r);
    assert_eq!(doc["diagnostics"], serde_json::json!([]), "{doc}");
    assert_eq!(tests_in(&doc).len(), 0, "{doc}");
    // S-1450 (8). Each reason names every offending input in declaration order.
    let want = [
        ("bool_sample", "`sample` input `gate` is not floating-point"),
        ("int_sample", "`sample` input `count` is not floating-point"),
        (
            "mixed",
            "`sample` input `gate` is not floating-point, `init` input `gain`, `sample` input `n` is not floating-point",
        ),
        ("with_init", "`init` input `seconds`"),
    ];
    assert_eq!(flow_keys(&doc), want.map(|(n, _)| ("m".to_string(), n.to_string(), "skipped".to_string())), "{doc}");

    // The text says so too, and counts none of them (S-1450 (5), (6)).
    let text = run(d.root(), &["test", "--flows", &d.arg()]);
    assert_eq!(text.code, 0, "{}{}", text.stdout, text.stderr);
    let out = lines(&text);
    for (i, (name, reason)) in want.iter().enumerate() {
        let f = flow_rec(&doc, "m", name);
        assert!(f.get("failure").is_none(), "{f}");
        assert_eq!(str_of(f, "reason"), *reason, "{f}");
        assert_eq!(out[i], format!("flow m.{name} skipped: {reason}"));
    }
    assert_eq!(out[want.len()..], ["0 passed, 0 failed"], "{}", text.stdout);
}

const SEL_M: &str = r##"@export
pub flow zeta(x: F32 at sample) -> F32 at sample {
  x
}

@export
pub flow alpha(x: F32 at sample) -> F32 at sample {
  x
}

test "alpha holds" {
  assert true
}

test "only a test" {
  assert true
}
"##;
const SEL_N: &str = r##"@export
pub flow nu(x: F32 at sample) -> F32 at sample {
  x
}

test "n test" {
  assert true
}
"##;

/// §18.2 (S-308 (5)): `--filter` and the file that is passed select the tests and the flows together. A flow is named by its path (`m.zeta`), a test by its
/// full name (`m "only a test"`). A text that only a test has runs that test and no flow; a text that only a flow has runs that flow and no test; a text that both
/// have (`alpha`: the flow `m.alpha` and the test `m "alpha holds"`) runs both; a text that nothing has is a usage mistake (exit code 2, nothing on the standard output).
/// The file `n.onsa` selects the tests and the flows of its module. Every selected thing passes (exit code 0), and what is not selected is in neither array.
#[test]
fn filter_and_the_file_select_the_tests_and_the_flows_together() {
    let d = pkg("flows_select", &[("m.onsa", SEL_M), ("n.onsa", SEL_N)]);
    let path = d.arg();
    let n_file = d.root().join("n.onsa").display().to_string();
    let by = |filter: &str| run(d.root(), &["test", "--flows", "--json", "--filter", filter, &path]);
    let only_test = by("only a test");
    let only_flow = by("m.zeta");
    let both = by("alpha");
    let neither = by("no such word anywhere");
    let one_file = run(d.root(), &["test", "--flows", "--json", &n_file]);

    for (name, r) in [("only a test", &only_test), ("only a flow", &only_flow), ("both", &both), ("a file", &one_file)]
    {
        assert_eq!(r.code, 0, "{name}: {}{}", r.stdout, r.stderr);
    }
    let doc = doc_of(&only_test);
    assert_eq!(test_keys(&doc), [key("m", "only a test")], "{doc}");
    assert!(flows_of(&doc).is_empty(), "{doc}");

    let doc = doc_of(&only_flow);
    assert!(tests_in(&doc).is_empty(), "{doc}");
    assert_eq!(flow_keys(&doc), [("m".to_string(), "zeta".to_string(), "ok".to_string())], "{doc}");

    let doc = doc_of(&both);
    assert_eq!(test_keys(&doc), [key("m", "alpha holds")], "{doc}");
    assert_eq!(flow_keys(&doc), [("m".to_string(), "alpha".to_string(), "ok".to_string())], "{doc}");

    assert_usage_error("nothing is selected", &neither);

    let doc = doc_of(&one_file);
    assert_eq!(test_keys(&doc), [key("n", "n test")], "{doc}");
    assert_eq!(flow_keys(&doc), [("n".to_string(), "nu".to_string(), "ok".to_string())], "{doc}");
}

const REACH_SRC: &str = r##"use std.dsp.test.assert_near

fn scale(rate: F32) -> F32 {
  assert_near(1.0, 1.0, 0.1)
  rate
}

@export
pub flow reaches(x: F32 at sample) -> F32 at sample {
  let k = scale(sample_rate())
  x * (k / k)
}

@export
pub flow reaches_too(x: F32 at sample) -> F32 at sample {
  let k = scale(sample_rate())
  x * (k / k)
}

@export
pub flow clean(x: F32 at sample) -> F32 at sample {
  x
}

test "quiet" {
  assert true
}
"##;

/// §15.2, §18.2, §18.1 (S-308 (2)): the entry of the C build of `--backends all` is the flows that `--flows` checks. `reaches` and `reaches_too`
/// call a function (`scale`) with an argument of the clock `init` (`sample_rate()`), and it calls `assert_near`, a `std` function that the C backend does not
/// give (a function that the interpreter gives). With the flags together the run stops at E0200 (exit code 1) before anything runs: `tests` is [] and is there, and
/// the one use is one diagnostic, though two flows reach it (§18.1: one E0200 for a use that many entries reach), at the line of the call, in the file, naming the
/// function. With `--filter` that selects only the flow that does not reach it, nothing reaches it: exit code 0, and `clean` is ok. Without `--backends`
/// the interpreter is the only target, and it gives `assert_near`: the flows and the test all pass.
#[test]
fn the_flows_that_are_checked_are_entries_of_the_reach_of_e0200() {
    let d = pkg("flows_reach", &[("m.onsa", REACH_SRC)]);
    let path = d.arg();
    let both = run(d.root(), &["test", "--flows", "--backends", "all", "--json", &path]);
    let filtered = run(d.root(), &["test", "--flows", "--backends", "all", "--json", "--filter", "m.clean", &path]);
    let interpreter = run(d.root(), &["test", "--flows", "--json", &path]);

    assert_eq!(both.code, 1, "{}{}", both.stdout, both.stderr);
    let doc = doc_of(&both);
    let diags = doc["diagnostics"].as_array().expect("diagnostics is an array");
    assert_eq!(diags.len(), 1, "one use, one diagnostic: {doc}");
    assert_eq!(str_of(&diags[0], "code"), "E0200", "{doc}");
    assert!(flows_of(&doc).is_empty(), "S-1450 (7): nothing ran, and flows is there: {doc}");
    assert_eq!(str_of(&diags[0]["span"], "file"), "m.onsa", "{doc}");
    assert_eq!(diags[0]["span"]["line"], 4, "the call of assert_near in scale: {doc}");
    assert!(str_of(&diags[0], "message").contains("assert_near"), "the feature is named: {doc}");
    assert!(tests_in(&doc).is_empty(), "nothing ran: {doc}");

    assert_eq!(filtered.code, 0, "{}{}", filtered.stdout, filtered.stderr);
    let doc = doc_of(&filtered);
    assert_eq!(doc["diagnostics"], serde_json::json!([]), "{doc}");
    assert_eq!(flow_keys(&doc), [("m".to_string(), "clean".to_string(), "ok".to_string())], "{doc}");

    assert_eq!(interpreter.code, 0, "{}{}", interpreter.stdout, interpreter.stderr);
    let doc = doc_of(&interpreter);
    assert_eq!(doc["diagnostics"], serde_json::json!([]), "{doc}");
    let want: Vec<(String, String, String)> = ["clean", "reaches", "reaches_too"]
        .iter()
        .map(|n| ("m".to_string(), n.to_string(), "ok".to_string()))
        .collect();
    assert_eq!(flow_keys(&doc), want, "{doc}");
    assert_eq!(test_keys(&doc), [key("m", "quiet")], "{doc}");
}

const BACKENDS_SRC: &str = r##"use std.dsp.test.impulse
use std.math.sin

@export
pub flow sinner(
  x: F32 at sample,
  @param(min: 0.0, max: 2.0, default: 1.0)
  f: F32 at block,
) -> F32 at sample {
  sin(x * f)
}

@export
pub flow ieee(
  x: F32 at sample,
  @param(min: 0.0, max: 2.0, default: 1.0)
  g: F32 at block,
) -> F32 at sample {
  x * g
}

@export
pub flow with_init(x: F32 at sample, seconds: F32 at init) -> F32 at sample {
  x * (seconds + 1.0)
}

test "renders ieee" {
  let o = ieee.render(ieee.Params { g: 0.5 }, impulse(4), 48000.0)
  assert o.out.len() == 4
}
"##;

/// §13.4, §18.2, spec/tools.md §4 (S-308 (1)(4), S-1445 (13), S-1450 (5)): `--flows --backends all` runs the flows that are checked in C too. The package has one test
/// (it renders `ieee` once), two flows that are checked (`sinner` calls `sin`, `ieee` does not) and one that is skipped (`with_init`). Everything passes (exit code 0). The
/// number that the summary carries is of the renders and of the flows that were compared: 1 render and 2 flows are 3 (the skipped one is not compared), after the sum of
/// the tests and the flows that were checked (3 passed, 0 failed; S-1450 (5)). The difference from the normal build (§13.4) is on a line of the flow that reaches a transcendental
/// function, before the summary line: since the form of a line of a flow is a gap (GAP-TEXT), the flow with `sin` has exactly one more line that names it than the flow without,
/// and no line follows the summary. A flow is compared only when there is something to compare: a run that selects only the skipped flow needs no `cc` (exit code 0 with an empty
/// `PATH`), and a run that has a flow to compare and no `cc` stops before anything runs with the exit code 2 and nothing on the standard output.
#[test]
fn flows_are_compared_in_c_and_counted_and_the_difference_is_before_the_summary() {
    let d = pkg("flows_backends", &[("m.onsa", BACKENDS_SRC)]);
    let path = d.arg();
    let compared = run(d.root(), &["test", "--flows", "--backends", "all", &path]);
    let no_cc = without_cc(&d, &["test", "--flows", "--backends", "all", "--json", &path]);
    let nothing = without_cc(&d, &["test", "--flows", "--backends", "all", "--json", "--filter", "m.with_init", &path]);

    assert_eq!(compared.code, 0, "{}{}", compared.stdout, compared.stderr);
    let out = lines(&compared);
    assert_eq!(out.iter().filter(|l| l.starts_with("test ")).count(), 1, "{}", compared.stdout);
    let (summary, before) = out.split_last().expect("a summary line");
    assert_eq!(*summary, "3 passed, 0 failed, 3 compared", "S-1445 (13), S-1450 (5): {}", compared.stdout);
    let named = |flow: &str| before.iter().filter(|l| l.contains(&format!("m.{flow}"))).count();
    assert_eq!(
        named("sinner"),
        named("ieee") + 1,
        "GAP-TEXT: the line of the difference of sinner: {}",
        compared.stdout
    );

    assert_usage_error("a flow to compare and no cc", &no_cc);

    assert_eq!(nothing.code, 0, "{}{}", nothing.stdout, nothing.stderr);
    let doc = doc_of(&nothing);
    assert_eq!(flow_keys(&doc), [("m".to_string(), "with_init".to_string(), "skipped".to_string())], "{doc}");
}

const SEED_SRC: &str = r##"@export
pub flow interior_only(
  x: F32 at sample,
  @param(min: 0.0, max: 100.0, default: 1.0)
  g: F32 at block,
) -> F32 at sample {
  let bad: F32 = if g > 2.0 && g < 100.0 { F32.INFINITY } else { 0.0 }
  x + bad
}
"##;

/// §11.8, §18.2, S-1435: the random points of `--flows` come of the path of the flow and of `--seed` only, so two runs with the same seed give the same output. The flow
/// `interior_only` passes at `default`, `min` and `max` and has an infinity as the output for the values strictly between 2.0 and 100.0, so only a random point of the range between fails
/// and the value of that point is in `input`. The run fails (exit code 1) both times and the two outputs are the same byte for byte, the JSON of the failure (the
/// `input`) included. That another seed gives another point is not promised, so it is not asked.
#[test]
fn the_same_seed_gives_the_same_random_points() {
    let d = pkg("flows_seed", &[("m.onsa", SEED_SRC)]);
    let path = d.arg();
    let first = run(d.root(), &["test", "--flows", "--json", "--seed", "7", &path]);
    let second = run(d.root(), &["test", "--flows", "--json", "--seed", "7", &path]);
    for (name, r) in [("first", &first), ("second", &second)] {
        assert_eq!(r.code, 1, "{name}: {}{}", r.stdout, r.stderr);
    }
    assert_eq!(first.stdout, second.stdout, "the same seed, the same output");
    let doc = doc_of(&first);
    let f = failure_fields(flow_rec(&doc, "m", "interior_only"));
    assert_eq!(str_of(f, "kind"), "assert", "S-1450 (3): {f}");
}

/// §18.2, S-573 (f2): the fixed events of an input of `midi.Message` have a note on, a note off, a control change and a pitch bend, and those of a
/// `transport.Event` have Start, Stop and Continue. Each flow indexes out of range at one of them; `is_program` is of a kind that no event has.
/// The call that a failure shows is an expression of the module, which fails again in a `test`.
#[test]
fn the_events_of_std_reach_each_kind() {
    let kinds = ["is_note_on", "is_note_off", "is_cc", "is_bend", "is_program"];
    let mut src = String::from("use std.midi\nuse std.transport\n");
    let mut flow = |ty: &str, judge: &str| {
        src += &format!(
            "\n@export\npub flow {judge}(e: {ty} at event) -> U32 at sample {{\n  let one: [U32; 1] = [0]\n  \
             let v = one[if {}.{judge}(e) {{ 1 }} else {{ 0 }}]\n  v at sample\n}}\n",
            ty.split('.').next().unwrap()
        );
    };
    kinds.iter().for_each(|k| flow("midi.Message", k));
    ["is_start", "is_stop", "is_continue"].iter().for_each(|k| flow("transport.Event", k));
    let d = pkg("flows_std_events", &[("m.onsa", &src)]);
    let out = run(d.root(), &["test", "--flows", &d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let ok: Vec<_> = out.stdout.lines().filter(|l| l.starts_with("flow ") && l.ends_with(" ok")).collect();
    assert_eq!(ok, ["flow m.is_program ok"], "{}", out.stdout);
    assert!(out.stdout.contains("1 passed, 7 failed"), "{}", out.stdout);
    assert!(out.stdout.contains("is_cc.Event.e(65, midi.Message.cc(0, 1, 127))"), "{}", out.stdout);
    let calls: Vec<_> =
        out.stdout.lines().filter_map(|l| Some(&l[l.find("is_").filter(|_| l.contains("input: "))?..])).collect();
    assert_eq!(calls.len(), 7, "{}", out.stdout);
    for (i, c) in calls.iter().enumerate() {
        src += &format!("\ntest \"call {i}\" {{\n  let o = {c}\n  assert o.out.len() == 131\n}}\n");
    }
    let d = pkg("flows_std_events_again", &[("m.onsa", &src)]);
    let again = run(d.root(), &["test", &d.arg()]);
    assert!(again.stdout.contains("0 passed, 7 failed"), "{}{}", again.stdout, again.stderr);
    assert_eq!(again.stdout.matches("index 1 out of range").count(), 7, "{}", again.stdout);
}
