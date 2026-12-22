//! The usage of `onsa test --backends all` (M5-05 U4b/t; spec §13.4, §15.2, §15.5, §18.1, §18.2, spec/tools.md §4; S-308, S-1431,
//! S-162, S-1441, S-1445). Failure reports with edited C are tested in onsa_driver::backends.

use crate::test_support::*;
use serde_json::json;
use std::process::Command;

fn without_cc(d: &Dir, args: &[&str]) -> Out {
    let empty = Dir::bare("no_tools");
    let o = Command::new(ONSA).current_dir(d.root()).args(args).env("PATH", empty.root()).output().unwrap();
    Out {
        code: code(&o),
        stdout: String::from_utf8(o.stdout).unwrap(),
        stderr: String::from_utf8_lossy(&o.stderr).into_owned(),
    }
}

fn lines(r: &Out) -> Vec<&str> {
    r.stdout.lines().collect()
}

/// Exit code 2, nothing on the standard output (with `--json` too, §18.2), a sentence on the standard error.
fn assert_usage_error(name: &str, r: &Out) {
    assert_eq!(r.code, 2, "{name}: {}{}", r.stdout, r.stderr);
    assert!(r.stdout.is_empty(), "{name}: {}", r.stdout);
    assert!(!r.stderr.is_empty(), "{name} says nothing");
}

const MANIFEST: &str = "[package]\nname = \"backends_pkg\"\nedition = \"2026\"\n";

/// A flow of IEEE operations only (no transcendental function, no `@fp(relaxed)`), and three tests: 0, 1 and 2 calls of `render`.
const M_SRC: &str = r##"use std.dsp.test.impulse

pub flow gain(x: F32 at sample, g: F32 at param) -> F32 at sample {
  x * g
}

test "no render" {
  let a: U32 = 2
  assert a + 3 == 5
}

test "renders one" {
  let o = gain.render(gain.Params { g: 0.5 }, impulse(4), 48000.0)
  assert o.out.len() == 4
}

test "renders two" {
  let a = gain.render(gain.Params { g: 0.5 }, impulse(4), 48000.0)
  let b = gain.render(gain.Params { g: 2.0 }, impulse(8), 48000.0)
  assert a.out.len() == 4
  assert b.out.len() == 8
}
"##;

/// A second module of the package: two tests, one call of `render` of the flow of `m`.
const N_SRC: &str = r##"use std.dsp.test.impulse
use m.gain

test "n none" {
  assert true
}

test "n renders" {
  let o = gain.render(gain.Params { g: 0.25 }, impulse(2), 48000.0)
  assert o.out.len() == 2
}
"##;

/// §13.4, §18.2, spec/tools.md §4, S-308 (1), S-1445 (1): the package of 5 tests and 4 calls of `render` (3 in `m`, 1 in `n`).
/// With `--backends all` every test passes (exit code 0), the summary line carries the number of the `render` calls that were
/// compared (", 4 compared"), and the result lines are the ones of a run without the flag. `--filter` and the file that is
/// passed (§18.2) select the tests, so the count is the one of the selected tests only. The flows have no transcendental
/// function and no `@fp(relaxed)`, so no line of a difference is written. The JSON (§18.1) has the `tests` of the same
/// records, no `failure`, and `diagnostics` of []; a field for the count is not promised, so none is asked. A run without the
/// flag has the summary of today. The forms are in the order of the synopsis of §18.2 (`--filter` before `--backends`, `--seed`
/// after, the path last).
#[test]
fn a_matching_package_passes_and_counts_what_it_compared() {
    let d = Dir::bare("backends_match");
    d.write("onsa.toml", MANIFEST);
    d.write("m.onsa", M_SRC);
    d.write("n.onsa", N_SRC);
    let root = d.root();
    let pkg = d.arg();
    let n_file = root.join("n.onsa").display().to_string();
    let runs = [
        run(root, &["test", "--backends", "all", "--seed", "7", &pkg]),
        run(root, &["test", "--json", "--backends", "all", &pkg]),
        run(root, &["test", "--filter", "two", "--backends", "all", &pkg]),
        run(root, &["test", "--backends", "all", &n_file]),
        run(root, &["test", &pkg]),
    ];
    let [all, as_json, filtered, one_file, plain] = &runs[..] else { unreachable!() };
    for (name, r) in [("all", all), ("json", as_json), ("filter", filtered), ("file", one_file), ("plain", plain)] {
        assert_eq!(r.code, 0, "{name}: {}{}", r.stdout, r.stderr);
    }

    let results = [
        r#"test m "no render" ok"#,
        r#"test m "renders one" ok"#,
        r#"test m "renders two" ok"#,
        r#"test n "n none" ok"#,
        r#"test n "n renders" ok"#,
    ];
    // 3 calls in m and 1 in n: the count is of the calls (4), not of the tests (5) and not of the flows (1).
    let mut expected: Vec<&str> = results.to_vec();
    expected.push("5 passed, 0 failed, 4 compared");
    assert_eq!(lines(all), expected, "{}", all.stdout);

    // §18.2: `--filter` selects the tests whose full name has the text: `m "renders two"` alone, with its 2 calls.
    assert_eq!(lines(filtered), [results[2], "1 passed, 0 failed, 2 compared"], "{}", filtered.stdout);
    // §18.2: a file of the package selects the tests of its module: the 2 tests of `n`, with the 1 call that the flow of `m` gets.
    assert_eq!(lines(one_file), [results[3], results[4], "2 passed, 0 failed, 1 compared"], "{}", one_file.stdout);

    // A run without the flag has the lines and the summary of today: no count.
    let mut today: Vec<&str> = results.to_vec();
    today.push("5 passed, 0 failed");
    assert_eq!(lines(plain), today, "{}", plain.stdout);

    // §18.1: the JSON of the run with the flag. The records are the ones of a run without the flag (module, name, status).
    let doc = doc_of(as_json);
    assert_eq!(doc["diagnostics"], json!([]), "{doc}");
    let got: Vec<(&str, &str, &str)> = doc["tests"]
        .as_array()
        .expect("tests is an array")
        .iter()
        .map(|t| {
            assert!(t.get("failure").is_none(), "{t}");
            (
                t["module"].as_str().unwrap_or("?"),
                t["name"].as_str().unwrap_or("?"),
                t["status"].as_str().unwrap_or("?"),
            )
        })
        .collect();
    let want = [
        ("m", "no render", "ok"),
        ("m", "renders one", "ok"),
        ("m", "renders two", "ok"),
        ("n", "n none", "ok"),
        ("n", "n renders", "ok"),
    ];
    assert_eq!(got, want, "{doc}");
}

/// §18.2, S-308 (4), S-1445: a run that has nothing to compare needs no `cc`. The test that is selected calls no `render`, so the
/// child has a `PATH` of an empty directory and the exit code is still 0, and the summary says that 0 were compared (the form
/// of §4 of the tools: ", K compared" follows when the flag is given). The other tests of the package (which call `render`) are not
/// selected, so they are not compared.
#[test]
fn nothing_to_compare_needs_no_cc() {
    let d = Dir::bare("backends_nothing");
    d.write("onsa.toml", MANIFEST);
    d.write("m.onsa", M_SRC);
    d.write("n.onsa", N_SRC);
    let r = &without_cc(&d, &["test", "--filter", "no render", "--backends", "all", &d.arg()]);
    assert_eq!(r.code, 0, "{}{}", r.stdout, r.stderr);
    assert_eq!(lines(r), [r#"test m "no render" ok"#, "1 passed, 0 failed, 0 compared"], "{}", r.stdout);
}

#[test]
fn relative_tmpdir_works_for_cc() {
    let d = Dir::pkg("backends_tmp");
    d.write("d.onsa", D_SRC);
    std::fs::create_dir(d.root().join("tmp")).unwrap();
    let out = Command::new(ONSA)
        .current_dir(d.root())
        .args(["test", "--filter", "sin first", "--backends", "all"])
        .env("TMPDIR", "tmp")
        .output()
        .unwrap();
    assert_eq!(code(&out), 0, "{out:?}");
    assert!(out.stdout.ends_with(b"1 passed, 0 failed, 1 compared\n"), "{out:?}");
}

/// The assertion stops the test before the render. Only the initial launch can detect the unusable host.
#[cfg(unix)]
#[test]
fn an_unexecutable_host_stops_before_tests() {
    use std::os::unix::fs::PermissionsExt;
    let d = Dir::pkg("backends_launch");
    d.write(
        "m.onsa",
        r#"flow gain(x: F32 at sample) -> F32 at sample { x }
test "before" {
  assert false
  let _ = gain.render([1.0], 48000.0)
}"#,
    );
    d.write(
        "cc",
        r#"#!/bin/sh
while [ "$#" -gt 0 ]; do
  if [ "$1" = -o ]; then : > "$2"; exit; fi
  shift
done
exit 1
"#,
    );
    std::fs::set_permissions(d.root().join("cc"), std::fs::Permissions::from_mode(0o755)).unwrap();
    let out = Command::new(ONSA)
        .current_dir(d.root())
        .args(["test", "--backends", "all"])
        .env("PATH", d.root())
        .output()
        .unwrap();
    assert_eq!(code(&out), 2, "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot run /"), "{out:?}");
}

/// §18.2, §15.5, S-308 (3)(4)(5): the mistakes of usage stop before any test runs, with the exit code 2 and nothing on the
/// standard output (the runs have `--json`: §18.2 says that a 2 without a diagnostic writes no JSON either, so a test that ran
/// would show). The package passes, so a run that took the form would end with 0. The four forms: a value that is not `all`;
/// no value; a package that has `render` to compare and a child without `cc` (the empty `PATH`); and a target of `strict-ftz` whose
/// platform is of the other architecture than the host (the test of too small a value differs, §15.5) with the flag. The same
/// target without the flag is not a mistake (it would run), so the stop is of the pair.
#[test]
fn a_usage_mistake_of_the_flag_stops_before_any_test_runs() {
    let foreign = if cfg!(target_arch = "aarch64") { "x86_64-unknown-linux-gnu" } else { "aarch64-unknown-linux-gnu" };
    let d = Dir::bare("backends_usage");
    d.write(
        "onsa.toml",
        &format!(
            "{MANIFEST}\n[targets.ftz_foreign]\nkind = \"source\"\nlang = \"c\"\nplatform = \"{foreign}\"\nfp = \"strict-ftz\"\n"
        ),
    );
    d.write("m.onsa", M_SRC);
    let pkg = d.arg();
    let runs = [
        run(d.root(), &["test", "--json", "--backends", "none", &pkg]),
        // No path and no value: the package is the one above the working directory (§15.1), and nothing follows the flag.
        run(d.root(), &["test", "--json", "--backends"]),
        without_cc(&d, &["test", "--json", "--backends", "all", &pkg]),
        run(d.root(), &["test", "--json", "--backends", "all", "--target", "ftz_foreign", &pkg]),
    ];
    for (name, r) in
        ["a value that is not all", "no value", "no cc", "strict-ftz of another architecture"].iter().zip(&runs)
    {
        assert_usage_error(name, r);
    }
}

/// A flow of each kind that §13.4 has the normal build (the primitives of the environment, the relaxation) run too: `sinner` calls
/// `sin` (two tests call its `render`), `relaxo` is `@fp(relaxed)`, `outer` reaches `sin` through a call of the flow `leafy`
/// (which no test renders), `ieee` has neither. The names of the flows are not in the name of a test.
const D_SRC: &str = r##"use std.dsp.test.impulse
use std.math.sin

flow sinner(x: F32 at sample, f: F32 at param) -> F32 at sample {
  sin(x * f)
}

flow leafy(x: F32 at sample, f: F32 at param) -> F32 at sample {
  sin(x + f)
}

@fp(relaxed) flow relaxo(x: F32 at sample, g: F32 at param) -> F32 at sample {
  x * g + x
}

flow ieee(x: F32 at sample, g: F32 at param) -> F32 at sample {
  x * g
}

flow outer(x: F32 at sample, f: F32 at param) -> F32 at sample {
  let y = leafy~(x, f)
  y + x
}

test "t sin first" {
  let o = sinner.render(sinner.Params { f: 1.0 }, impulse(8), 48000.0)
  assert o.out.len() == 8
}

test "t sin second" {
  let o = sinner.render(sinner.Params { f: 2.0 }, impulse(4), 48000.0)
  assert o.out.len() == 4
}

test "t relaxed" {
  let o = relaxo.render(relaxo.Params { g: 0.5 }, impulse(8), 48000.0)
  assert o.out.len() == 8
}

test "t plain" {
  let o = ieee.render(ieee.Params { g: 0.5 }, impulse(8), 48000.0)
  assert o.out.len() == 8
}

test "t through a call" {
  let o = outer.render(outer.Params { f: 1.0 }, impulse(8), 48000.0)
  assert o.out.len() == 8
}

test "t none" {
  assert true
}
"##;

/// §13.4, spec/tools.md §4, S-1431 (the note of 271), S-162: a flow that reaches a primitive of a transcendental function, or
/// `@fp(relaxed)`, is run in the normal build too, and its difference from the interpreter is shown on one line for the flow, before
/// the summary line. The form of the line is not promised, so only the name of the flow and the position are read: `sinner` (rendered
/// by two tests: one line, not two), `relaxo` and `outer` (it reaches `sin` through `leafy`) each have exactly one line that is
/// not a result line and not the summary; `ieee` has none. Whether `leafy`, which is called and not rendered, has a line is not
/// asked. Every test passes (the output is finite where the interpreter's is, and the normal build does not panic), exit code 0.
/// The difference is not in the JSON (§13.4): the JSON has the 6 records and none of the names of the flows.
#[test]
fn a_flow_of_a_transcendental_function_or_of_relaxed_shows_a_line_of_difference() {
    let d = Dir::bare("backends_diff");
    d.write("onsa.toml", MANIFEST);
    d.write("d.onsa", D_SRC);
    let pkg = d.arg();
    let runs = [
        // Count the C lines alone. With all, relaxed also has a WASM line.
        run(d.root(), &["test", "--backends", "c", &pkg]),
        run(d.root(), &["test", "--json", "--backends", "all", &pkg]),
    ];
    let [text, as_json] = &runs[..] else { unreachable!() };
    assert_eq!(text.code, 0, "{}{}", text.stdout, text.stderr);
    assert_eq!(as_json.code, 0, "{}{}", as_json.stdout, as_json.stderr);

    let ls = lines(text);
    assert_eq!(ls.last().copied(), Some("6 passed, 0 failed, 5 compared"), "{}", text.stdout);
    let results: Vec<&&str> = ls.iter().filter(|l| l.starts_with("test ")).collect();
    assert_eq!(results.len(), 6, "{}", text.stdout);
    assert!(results.iter().all(|l| l.ends_with(" ok")), "{}", text.stdout);
    let before_summary = &ls[..ls.len() - 1];
    let others: Vec<(usize, &str)> =
        before_summary.iter().enumerate().filter(|(_, l)| !l.starts_with("test ")).map(|(i, l)| (i, *l)).collect();
    let mut at = Vec::new();
    for flow in ["sinner", "relaxo", "outer"] {
        let hits: Vec<usize> = others.iter().filter(|(_, l)| l.contains(flow)).map(|(i, _)| *i).collect();
        assert_eq!(hits.len(), 1, "{flow}: one line of difference, found {hits:?}: {}", text.stdout);
        at.push(hits[0]);
    }
    at.sort();
    at.dedup();
    assert_eq!(at.len(), 3, "a line for each flow: {}", text.stdout);
    assert!(!ls.iter().any(|l| l.contains("ieee")), "a flow with neither has no line: {}", text.stdout);

    let doc = doc_of(as_json);
    assert_eq!(doc["diagnostics"], json!([]), "{doc}");
    let tests = doc["tests"].as_array().expect("tests is an array");
    assert_eq!(tests.len(), 6, "{doc}");
    assert!(tests.iter().all(|t| t["status"] == "ok" && t.get("failure").is_none()), "{doc}");
    for flow in ["sinner", "relaxo", "outer", "leafy", "ieee"] {
        assert!(!as_json.stdout.contains(flow), "{flow} is in the JSON: {}", as_json.stdout);
    }
}
