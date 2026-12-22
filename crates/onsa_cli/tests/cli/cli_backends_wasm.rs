//! `onsa test --backends all|c|wasm` (M6-05 U1/t; spec §13.4, §15.5, §18.1, §18.2; S-1489, S-308). Written from the text of
//! the spec only. What `cli_backends.rs` covers for `all` (the count, `--filter`, the file, the lines of difference, a value
//! that is no backend, no value, no `cc`) is not repeated. Failure reports (`kind = "backend"`) need a backend whose
//! output differs and are not reachable from the command.

use crate::test_support::*;
use serde_json::{Value, json};
use std::process::Command;

const VALUES: [&str; 3] = ["all", "c", "wasm"];

const MANIFEST: &str = "[package]\nname = \"backends_wasm\"\nedition = \"2026\"\n";

/// An exported flow of IEEE operations only and three tests with 0, 1 and 2 calls of `render`.
const M_SRC: &str = r##"use std.dsp.test.impulse

@export
pub flow gain(x: F32 at sample, @param(min: 0.0, max: 2.0, default: 1.0) g: F32 at param) -> F32 at sample {
  x * g
}

test "empty" {
  assert 2 + 3 == 5
}

test "one" {
  let o = gain.render(gain.Params { g: 0.5 }, impulse(4), 48000.0)
  assert o.out[0] == 0.5
}

test "two" {
  let a = gain.render(gain.Params { g: 0.5 }, impulse(4), 48000.0)
  let b = gain.render(gain.Params { g: 2.0 }, impulse(8), 48000.0)
  assert a.out.len() == 4
  assert b.out.len() == 8
}
"##;

/// A test that fails before its `render`: a run that starts the tests ends with 1 and writes their results, so the exit code
/// 2 with nothing on the standard output shows that the run stopped before them.
const FAILS_FIRST: &str = r##"flow gain(x: F32 at sample) -> F32 at sample { x }

test "before" {
  assert false
  let _ = gain.render([1.0], 48000.0)
}
"##;

/// Exit code 2, nothing on the standard output (with `--json` too, §18.2), a sentence on the standard error.
fn assert_usage_error(name: &str, r: &Out) {
    assert_eq!(r.code, 2, "{name}: {}{}", r.stdout, r.stderr);
    assert!(r.stdout.is_empty(), "{name}: {}", r.stdout);
    assert!(!r.stderr.is_empty(), "{name} says nothing");
}

fn assert_lines(name: &str, r: &Out, want: &[&str]) {
    assert_eq!(r.code, 0, "{name}: {}{}", r.stdout, r.stderr);
    assert_eq!(r.stdout.lines().collect::<Vec<_>>(), want, "{name}: {}", r.stderr);
}

fn package(tag: &str, manifest: &str, src: &str) -> Dir {
    let d = Dir::bare(tag);
    d.write("onsa.toml", manifest);
    d.write("m.onsa", src);
    d
}

/// §13.4, §18.2, S-1489 (1): each of the three values runs, and the number that was compared is the number of the calls of
/// `render` and of the flows that `--flows` checks, whatever the number of the backends is. `--filter` selects tests
/// and flows together (the text of a flow is its path, `m.gain`). The JSON (§18.1) has the records of a run without the
/// flag, the `flows` array with `--flows`, and no `failure`.
#[test]
fn every_value_runs_and_counts_renders_and_flows_once() {
    let d = package("bw_values", MANIFEST, M_SRC);
    let pkg = d.arg();
    let ok = |n: &str| format!("test m \"{n}\" ok");
    let (empty, one, two) = (ok("empty"), ok("one"), ok("two"));
    for v in VALUES {
        let text = run(d.root(), &["test", "--flows", "--backends", v, &pkg]);
        assert_lines(v, &text, &[&empty, &one, &two, "flow m.gain ok", "4 passed, 0 failed, 4 compared"]);

        let filtered = run(d.root(), &["test", "--filter", "two", "--backends", v, &pkg]);
        assert_lines(v, &filtered, &[&two, "1 passed, 0 failed, 2 compared"]);

        let flow_only = run(d.root(), &["test", "--flows", "--filter", "gain", "--backends", v, &pkg]);
        assert_lines(v, &flow_only, &["flow m.gain ok", "1 passed, 0 failed, 1 compared"]);
    }

    let (out, doc) = test_json(d.root(), &["--flows", "--backends", "wasm", &pkg]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert_eq!(doc["diagnostics"], json!([]), "{doc}");
    let records = |key: &str| -> Vec<(String, String, String)> {
        array_of(&doc, key)
            .iter()
            .map(|t: &Value| {
                assert!(t.get("failure").is_none(), "{t}");
                (str_of(t, "module").into(), str_of(t, "name").into(), str_of(t, "status").into())
            })
            .collect()
    };
    let rec = |n: &str| ("m".to_string(), n.to_string(), "ok".to_string());
    assert_eq!(records("tests"), [rec("empty"), rec("one"), rec("two")], "{doc}");
    assert_eq!(records("flows"), [rec("gain")], "{doc}");
}

/// S-1489 (1)(3): the values are `all`, `c` and `wasm`, one at a time: another word, a list, an empty text, another case
/// of the letters and the flag twice are mistakes of usage.
#[test]
fn a_value_that_is_not_one_of_the_three_is_a_usage_error() {
    let d = package("bw_bad_value", MANIFEST, FAILS_FIRST);
    let pkg = d.arg();
    let forms: [&[&str]; 10] = [
        &["--backends", "js"],
        &["--backends", "c,wasm"],
        &["--backends", "wasm,c"],
        &["--backends", ""],
        &["--backends", "ALL"],
        &["--backends", "C"],
        &["--backends", "Wasm"],
        &["--backends", "all", "--backends", "all"],
        &["--backends", "c", "--backends", "wasm"],
        &["--backends", "wasm", "--backends", "wasm"],
    ];
    for form in forms {
        let mut args = vec!["test", "--json"];
        args.extend_from_slice(form);
        args.push(&pkg);
        assert_usage_error(&format!("{form:?}"), &run(d.root(), &args));
    }
}

/// §18.2: `--against` is not used with `--backends`, with any of its values. The command of `--against` writes a file when it
/// is started, so a run that took the pair and then failed to talk to it (also a 2) is seen.
#[cfg(unix)]
#[test]
fn against_is_not_used_with_any_value() {
    let manifest = format!(
        "{MANIFEST}\n[export]\nprefix = \"bw_\"\n\n[targets.c]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n"
    );
    let d = package("bw_against", &manifest, M_SRC);
    let marker = d.path("started");
    let command = d.file("against.sh", &format!("#!/bin/sh\n: > '{marker}'\n"));
    executable(&command);
    for v in VALUES {
        let r = run(d.root(), &["test", "--target", "c", "--against", &command, "--backends", v, &d.arg()]);
        assert_usage_error(v, &r);
        assert!(!std::path::Path::new(&marker).exists(), "{v}: the command of --against was started");
    }
}

#[cfg(unix)]
fn executable(path: &str) {
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).unwrap();
}

/// A directory for `PATH` that has each of `tools` and nothing else: a script of that name runs the tool that this process
/// finds, with the `PATH` of this process (the C compiler looks for its own tools there).
#[cfg(unix)]
fn path_with(tools: &[&str]) -> Dir {
    let d = Dir::bare("bw_path");
    let path = std::env::var_os("PATH").expect("PATH");
    for tool in tools {
        let real = std::env::split_paths(&path)
            .map(|p| p.join(tool))
            .find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no `{tool}` in PATH"));
        let script =
            format!("#!/bin/sh\nPATH='{}'\nexport PATH\nexec '{}' \"$@\"\n", path.to_string_lossy(), real.display());
        executable(&d.file(tool, &script));
    }
    d
}

#[cfg(unix)]
fn run_with_path(d: &Dir, path: &Dir, args: &[&str]) -> Out {
    let o = Command::new(ONSA).current_dir(d.root()).args(args).env("PATH", path.root()).output().unwrap();
    Out {
        code: code(&o),
        stdout: String::from_utf8(o.stdout).unwrap(),
        stderr: String::from_utf8_lossy(&o.stderr).into_owned(),
    }
}

/// §18.2, S-1489 (2): `c` needs `cc` and not `node`, `wasm` needs `node` and not `cc`, `all` needs both. A tool that
/// cannot be started stops the run before any test (exit code 2, nothing on the standard output). Without `node`, the
/// message of `all` shows `--backends c`.
#[cfg(unix)]
#[test]
fn each_value_needs_its_own_tools_only() {
    let stops = package("bw_tools_stop", MANIFEST, FAILS_FIRST);
    let passes = package("bw_tools_pass", MANIFEST, M_SRC);
    let (only_cc, only_node) = (path_with(&["cc"]), path_with(&["node"]));
    let with =
        |d: &Dir, path: &Dir, v: &str| run_with_path(d, path, &["test", "--filter", "one", "--backends", v, &d.arg()]);
    let failing = |path: &Dir, v: &str| run_with_path(&stops, path, &["test", "--json", "--backends", v, &stops.arg()]);
    let want = ["test m \"one\" ok", "1 passed, 0 failed, 1 compared"];

    assert_lines("c without node", &with(&passes, &only_cc, "c"), &want);
    assert_lines("wasm without cc", &with(&passes, &only_node, "wasm"), &want);

    assert_usage_error("wasm without node", &failing(&only_cc, "wasm"));
    assert_usage_error("c without cc", &failing(&only_node, "c"));
    assert_usage_error("all without cc", &failing(&only_node, "all"));
    let all = failing(&only_cc, "all");
    assert_usage_error("all without node", &all);
    assert!(all.stderr.contains("--backends c"), "{}", all.stderr);
}

/// §18.2: the tools are needed only when there is something to compare. A flow that `--flows` skips (it has an `init` input)
/// is not compared, so with no `render` in the selected tests no value needs a tool.
#[cfg(unix)]
#[test]
fn nothing_to_compare_needs_no_tool_for_any_value() {
    let src = r##"@export
pub flow later(x: F32 at sample, bias: F32 at init) -> F32 at sample { x + bias }

test "no render" {
  assert true
}
"##;
    let d = package("bw_nothing", MANIFEST, src);
    let none = path_with(&[]);
    for v in VALUES {
        let r = run_with_path(&d, &none, &["test", "--flows", "--backends", v, &d.arg()]);
        assert_eq!(r.code, 0, "{v}: {}{}", r.stdout, r.stderr);
        let lines: Vec<&str> = r.stdout.lines().collect();
        assert_eq!(lines.len(), 3, "{v}: {}", r.stdout);
        assert_eq!(lines[0], "test m \"no render\" ok", "{v}");
        assert!(lines[1].starts_with("flow m.later skipped: "), "{v}: {}", r.stdout);
        assert_eq!(lines[2], "1 passed, 0 failed, 0 compared", "{v}");
    }
}

/// §13.4, §18.2: the flows that `--flows` checks are compared also when no test calls `render`, so the tool of the backend
/// is needed then, and not without `--flows`.
#[cfg(unix)]
#[test]
fn a_flow_of_flows_is_something_to_compare() {
    let src = r##"@export
pub flow gain(x: F32 at sample) -> F32 at sample { x }

test "no render" {
  assert true
}
"##;
    let d = package("bw_flows_only", MANIFEST, src);
    let (only_cc, only_node) = (path_with(&["cc"]), path_with(&["node"]));
    let flows = |path: &Dir, v: &str| run_with_path(&d, path, &["test", "--flows", "--backends", v, &d.arg()]);
    let want = ["test m \"no render\" ok", "flow m.gain ok", "2 passed, 0 failed, 1 compared"];
    assert_lines("c", &flows(&only_cc, "c"), &want);
    assert_lines("wasm", &flows(&only_node, "wasm"), &want);
    assert_usage_error("wasm without node", &flows(&only_cc, "wasm"));
    assert_usage_error("all without node", &flows(&only_cc, "all"));
    assert_usage_error("c without cc", &flows(&only_node, "c"));

    let plain = run_with_path(&d, &only_cc, &["test", "--backends", "wasm", &d.arg()]);
    assert_lines("without --flows", &plain, &["test m \"no render\" ok", "1 passed, 0 failed, 0 compared"]);
}

/// §13.4, §15.5, §18.2: with a `strict-ftz` target of the host, WASM is not in `all` (so `all` needs no `node`) and naming
/// `wasm` is a mistake of usage. A `strict-ftz` target whose test of too small a value differs from the host's stops
/// with `c` and `wasm` too. With `strict`, from a target of C or of `wasm-worklet`, `wasm` runs.
#[cfg(unix)]
#[test]
fn a_strict_ftz_target_leaves_wasm_out() {
    let foreign = if cfg!(target_arch = "aarch64") { "x86_64-unknown-linux-gnu" } else { "aarch64-unknown-linux-gnu" };
    let c = "kind = \"source\"\nlang = \"c\"";
    let manifest = format!(
        "{MANIFEST}\n[export]\nprefix = \"bw_\"\n\n\
         [targets.ftz]\n{c}\nplatform = \"host\"\nfp = \"strict-ftz\"\n\n\
         [targets.ftz_foreign]\n{c}\nplatform = \"{foreign}\"\nfp = \"strict-ftz\"\n\n\
         [targets.c]\n{c}\nplatform = \"host\"\n\n\
         [targets.web]\nkind = \"wasm-worklet\"\n"
    );
    let d = package("bw_ftz", &manifest, M_SRC);
    let pkg = d.arg();
    let args = |target: &'static str, v: &'static str| ["test", "--filter", "one", "--target", target, "--backends", v];
    let go = |target: &'static str, v: &'static str| {
        let mut a = args(target, v).to_vec();
        a.push(&pkg);
        run(d.root(), &a)
    };
    let want = ["test m \"one\" ok", "1 passed, 0 failed, 1 compared"];

    assert_lines("ftz c", &go("ftz", "c"), &want);
    let mut a = args("ftz", "all").to_vec();
    a.push(&pkg);
    assert_lines("ftz all without node", &run_with_path(&d, &path_with(&["cc"]), &a), &want);
    assert_usage_error("ftz wasm", &go("ftz", "wasm"));
    assert_usage_error("foreign ftz c", &go("ftz_foreign", "c"));
    assert_usage_error("foreign ftz wasm", &go("ftz_foreign", "wasm"));

    assert_lines("c target, wasm", &go("c", "wasm"), &want);
    for v in VALUES {
        assert_lines(v, &go("web", v), &want);
    }
}

/// Runs `onsa test --backends all --flows` on a copy of a package of `cli_backends_wasm/`. The result lines are those of
/// the tests and of the flows and the summary; the lines of difference (their form is not promised, §13.4) are left out.
fn package_matches(name: &str, files: &[(&str, &str)], want: &[&str]) {
    let d = Dir::bare(name);
    d.write("onsa.toml", &format!("[package]\nname = \"{name}\"\nedition = \"2026\"\n"));
    for (file, text) in files {
        d.write(file, text);
    }
    let r = run(d.root(), &["test", "--backends", "all", "--flows", &d.arg()]);
    assert_eq!(r.code, 0, "{name}: {}{}", r.stdout, r.stderr);
    let summary = r.stdout.lines().last();
    // The reason of a skipped flow is not promised: its line is compared up to `skipped`.
    let got: Vec<&str> = r
        .stdout
        .lines()
        .filter(|l| l.starts_with("test ") || l.starts_with("flow ") || Some(*l) == summary)
        .map(|l| l.split_once(" skipped: ").map_or(l, |(head, _)| &l[..head.len() + " skipped".len()]))
        .collect();
    assert_eq!(got, want, "{name}: {}", r.stdout);
}

/// Events in and out (MIDI, an integer, a time of a signal), and a flow that is not exported.
#[test]
fn the_package_events_matches_on_every_backend() {
    let files = [("ev.onsa", include_str!("cli_backends_wasm/events/ev.onsa"))];
    let want = [
        "test ev \"events of an integer\" ok",
        "test ev \"events out of a signal\" ok",
        "test ev \"midi events in\" ok",
        "test ev \"midi events out\" ok",
        "flow ev.edges ok",
        "flow ev.level ok",
        "flow ev.transpose ok",
        "7 passed, 0 failed, 7 compared",
    ];
    package_matches("events", &files, &want);
}

/// `init` inputs, `sample_rate()` and a generic function of another module; the flows with `init` inputs are skipped.
#[test]
fn the_package_inits_matches_on_every_backend() {
    let files = [
        ("flows.onsa", include_str!("cli_backends_wasm/inits/flows.onsa")),
        ("lib.onsa", include_str!("cli_backends_wasm/inits/lib.onsa")),
    ];
    let want = [
        "test flows \"init and the rate\" ok",
        "test flows \"init inputs\" ok",
        "flow flows.offset skipped",
        "flow flows.plain ok",
        "flow flows.ramp skipped",
        "3 passed, 0 failed, 4 compared",
    ];
    package_matches("inits", &files, &want);
}

/// Several inputs, planar channels, struct outputs, a flow that is not exported, a call through a function with 0 and 1 samples.
#[test]
fn the_package_channels_matches_on_every_backend() {
    let files = [
        ("ch.onsa", include_str!("cli_backends_wasm/channels/ch.onsa")),
        ("edge.onsa", include_str!("cli_backends_wasm/channels/edge.onsa")),
    ];
    let want = [
        "test ch \"a flow that is not exported\" ok",
        "test ch \"planar in, a struct with an array out\" ok",
        "test ch \"two inputs, a struct out\" ok",
        "test edge \"no samples and one sample\" ok",
        "flow ch.swap ok",
        "flow ch.widen ok",
        "6 passed, 0 failed, 7 compared",
    ];
    package_matches("channels", &files, &want);
}

/// Signals of `I32`, `U8`, `Bool` and `F64`; the flows without a floating-point input are skipped.
#[test]
fn the_package_scalars_matches_on_every_backend() {
    let files = [("sc.onsa", include_str!("cli_backends_wasm/scalars/sc.onsa"))];
    let want = [
        "test sc \"bytes and bools\" ok",
        "test sc \"f64 and a conversion\" ok",
        "test sc \"integers wrap\" ok",
        "flow sc.bytes skipped",
        "flow sc.fine ok",
        "flow sc.ints skipped",
        "flow sc.quant ok",
        "flow sc.rise skipped",
        "5 passed, 0 failed, 8 compared",
    ];
    package_matches("scalars", &files, &want);
}

/// Transcendental functions, `@fp(relaxed)` and a closure that calls `render` for each case of `std.test.check`.
#[test]
fn the_package_math_matches_on_every_backend() {
    let files = [("fx.onsa", include_str!("cli_backends_wasm/math/fx.onsa"))];
    let want = [
        "test fx \"a closure renders\" ok",
        "test fx \"tanh and sin\" ok",
        "test fx \"the others at 0\" ok",
        "flow fx.curves ok",
        "flow fx.loose ok",
        "flow fx.osc ok",
        "flow fx.shaper ok",
        "flow fx.wide ok",
        "8 passed, 0 failed, 14 compared",
    ];
    package_matches("math", &files, &want);
}

/// `par~`, `when~`, `if~`, `match~` and a delay line of more than 64 KiB (`@mem(bulk)`).
#[test]
fn the_package_states_matches_on_every_backend() {
    let files = [("st.onsa", include_str!("cli_backends_wasm/states/st.onsa"))];
    let want = [
        "test st \"a long line\" ok",
        "test st \"replicas\" ok",
        "test st \"when and branches\" ok",
        "flow st.bank ok",
        "flow st.gated ok",
        "flow st.long ok",
        "flow st.picked ok",
        "7 passed, 0 failed, 8 compared",
    ];
    package_matches("states", &files, &want);
}
