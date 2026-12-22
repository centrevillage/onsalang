//! The plugin target (`kind = "clap"`) through the commands: the checks that only its build makes, and the
//! manifest's rules that are about it (spec §14.2, §14.3, §15.3, §18.1, §18.2, §11.7; S-641, S-1461, S-1468; M10-01 U2).
//!
//! The cases of `tests/spec/manifest/` (`e1104_plugin_missing_*`, `e0200_plugin_*`, `e0809_plugin_*`,
//! `e1103_target_panic_*`) check which line carries which code. What a marker cannot check is here:
//!
//! - the missing `[[plugin]]` is an E1104 at the name of the target with exit code 2 in the build, and `check` is not
//!   stopped; it is reported with the E1104 of a missing `platform`; a `[[plugin]]` makes the target pass these two;
//! - a cross `platform` is an E0200 at the value of `kind` (exit code 2);
//! - `panic = "reset"` of a plugin target is an E1103 at the value for every command, and the other values and
//!   the other kinds are not reported;
//! - what the plugin's build checks (an E0200 for a shape of the bus, an E0809 for an integer parameter with too many steps) is a
//!   report of the build of the plugin target alone, with exit code 1, and the same package passes `check` and the
//!   build of a `source` target. The position of such a report inside the flow's declaration is not fixed by the
//!   spec, so each flow is one line here.
//!
//! Tests that the implementation does not pass yet carry `#[ignore = "<work>"]` naming the work that fixes their
//! cause.

use crate::test_support;

use test_support::*;

const FLOW_SOURCE: &str = "@export\npub flow voice(x: F32 at sample) -> F32 at sample { x }\n";

const PACKAGE: &str = "[package]\nname = \"demo\"\nedition = \"2026\"\n";

const PLUGIN: &str = "\n[[plugin]]\nflow = \"m.voice\"\nid = \"com.example.voice\"\nname = \"Voice\"\nvendor = \"Example\"\nversion = \"1.0.0\"\ncategory = \"effect\"\n";

/// A package with that manifest and `m.onsa`, written to a scratch directory.
fn package(tag: &str, manifest: &str, source: &str) -> Dir {
    let d = Dir::bare(tag);
    d.write("onsa.toml", manifest);
    d.write("m.onsa", source);
    d
}

/// The line (from 1) of the first line of `text` that starts with `start`.
fn line_of(text: &str, start: &str) -> u64 {
    let at = text.lines().position(|l| l.starts_with(start)).unwrap_or_else(|| panic!("no line starts with {start:?}"));
    at as u64 + 1
}

/// The codes of the diagnostics in the text of a command's output, in order.
fn codes_in(out: &Out) -> Vec<&str> {
    out.stdout
        .lines()
        .filter_map(|l| l.split_once(": error[").and_then(|(_, r)| r.split_once(']')).map(|(c, _)| c))
        .collect()
}

/// `(file, line, column)` of the diagnostics with `code` in the text of a command's output, in order.
fn places(out: &Out, code: &str) -> Vec<(String, u64, u64)> {
    let tag = format!(": error[{code}]");
    out.stdout
        .lines()
        .filter_map(|l| l.find(tag.as_str()).map(|at| &l[..at]))
        .filter_map(|head| {
            let mut it = head.rsplitn(3, ':');
            let col = it.next()?.parse().ok()?;
            let line = it.next()?.parse().ok()?;
            let file = it.next()?.to_string();
            Some((file, line, col))
        })
        .collect()
}

fn at_toml(line: u64, col: u64) -> (String, u64, u64) {
    ("onsa.toml".to_string(), line, col)
}

/// §14.3, §15.3, §18.1, S-1461 (3): the build of a plugin target with no `[[plugin]]` is an E1104 at the name
/// of the target (the `p` of `[targets.p]`: column 10), exit code 2, and only that. The check does not need the
/// source, so the other commands that take `--target` (`test`, `interface`) report it in the manifest's round too.
#[test]
fn a_plugin_target_with_no_plugin_table_is_an_e1104_at_the_target_name() {
    let manifest =
        format!("{PACKAGE}\n[export]\nprefix = \"d_\"\n\n[targets.p]\nkind = \"clap\"\nplatform = \"host\"\n");
    let d = package("plugin_missing_table", &manifest, FLOW_SOURCE);
    for cmd in ["build", "test", "interface"] {
        let out = run(d.root(), &[cmd, "--target", "p", &d.arg()]);
        assert_eq!(out.code, 2, "onsa {cmd}: {}{}", out.stdout, out.stderr);
        assert_eq!(codes_in(&out), vec!["E1104"], "onsa {cmd}: {}{}", out.stdout, out.stderr);
        assert_eq!(places(&out, "E1104"), vec![at_toml(line_of(&manifest, "[targets.p]"), 10)], "onsa {cmd}");
    }
}

/// §18.1, S-1461 (3): `check` and `test` are not stopped by the missing `[[plugin]]` of a plugin target (it is a
/// check of the target's build); the build of a `source` target of the same package passes.
#[test]
fn a_missing_plugin_table_does_not_stop_check_test_and_other_targets() {
    let manifest = format!(
        "{PACKAGE}\n[export]\nprefix = \"d_\"\n\n[targets.p]\nkind = \"clap\"\nplatform = \"host\"\n\n[targets.s]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n"
    );
    let d = package("plugin_missing_table_other", &manifest, FLOW_SOURCE);
    for cmd in ["check", "test"] {
        let out = run(d.root(), &[cmd, &d.arg()]);
        assert_eq!(out.code, 0, "onsa {cmd}: {}{}", out.stdout, out.stderr);
    }
    let out = run(d.root(), &["build", "--target", "s", &d.arg()]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
}

/// §14.3, §18.1, S-1461 (3): the E1104 of a missing `platform` and the E1104 of a missing `[[plugin]]` are reported by
/// one build, both at the name of the target.
#[test]
fn the_missing_platform_and_the_missing_plugin_table_are_reported_together() {
    let manifest = format!("{PACKAGE}\n[export]\nprefix = \"d_\"\n\n[targets.p]\nkind = \"clap\"\n");
    let d = package("plugin_missing_both", &manifest, FLOW_SOURCE);
    let out = run(d.root(), &["build", "--target", "p", &d.arg()]);
    assert_eq!(out.code, 2, "{}{}", out.stdout, out.stderr);
    assert_eq!(codes_in(&out), vec!["E1104", "E1104"], "{}{}", out.stdout, out.stderr);
    let heading = line_of(&manifest, "[targets.p]");
    assert_eq!(places(&out, "E1104"), vec![at_toml(heading, 10), at_toml(heading, 10)]);
}

/// §14.3, §18.1, S-1461 (3): with a `[[plugin]]` the target passes the two checks above: its build has no E1104 and no
/// E1103, and nothing at `onsa.toml` (what comes after, the C and the bundle, is not what this test asks).
#[test]
fn a_plugin_table_makes_the_plugin_target_pass_the_manifest_checks() {
    let manifest =
        format!("{PACKAGE}{PLUGIN}\n[export]\nprefix = \"d_\"\n\n[targets.p]\nkind = \"clap\"\nplatform = \"host\"\n");
    let d = package("plugin_table_present", &manifest, FLOW_SOURCE);
    let out = run(d.root(), &["build", "--target", "p", &d.arg()]);
    let codes = codes_in(&out);
    assert!(!codes.contains(&"E1104") && !codes.contains(&"E1103"), "{}{}", out.stdout, out.stderr);
    assert!(!out.stdout.contains("onsa.toml:"), "nothing at the manifest: {}{}", out.stdout, out.stderr);
}

/// §14.3, §15.3 (the paragraph on the toolchain), §18.1, S-1461: a plugin target whose `platform` is not the host is an
/// E0200 at the value of `kind` in its build (exit code 2), as a cross `staticlib` is; `check` is not stopped.
#[test]
fn a_cross_platform_plugin_target_is_an_e0200_at_the_kind() {
    let manifest = format!(
        "{PACKAGE}{PLUGIN}\n[export]\nprefix = \"d_\"\n\n[targets.p]\nkind = \"clap\"\nplatform = \"thumbv7em-none-eabihf\"\n"
    );
    let d = package("plugin_cross", &manifest, FLOW_SOURCE);
    let out = run(d.root(), &["build", "--target", "p", &d.arg()]);
    assert_eq!(out.code, 2, "{}{}", out.stdout, out.stderr);
    assert_eq!(codes_in(&out), vec!["E0200"], "{}{}", out.stdout, out.stderr);
    assert_eq!(places(&out, "E0200"), vec![at_toml(line_of(&manifest, "kind = "), 8)]);
    let out = run(d.root(), &["check", &d.arg()]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
}

/// §15.3 `panic` row, §18.1, S-1468: `panic = "reset"` of a plugin target is an E1103 at the value (column 9) for every
/// command that reads the manifest, exit code 2, and it is the only report.
#[test]
fn panic_reset_of_a_plugin_target_is_an_e1103_for_every_command() {
    let manifest = format!(
        "{PACKAGE}{PLUGIN}\n[export]\nprefix = \"d_\"\n\n[targets.p]\nkind = \"clap\"\nplatform = \"host\"\npanic = \"reset\"\n"
    );
    let d = package("plugin_panic_reset", &manifest, FLOW_SOURCE);
    let dir = d.arg();
    let commands: [&[&str]; 5] = [
        &["check", &dir],
        &["test", &dir],
        &["interface", &dir],
        &["graph", "voice", &dir],
        &["build", "--target", "p", &dir],
    ];
    for args in commands {
        let out = run(d.root(), args);
        assert_eq!(out.code, 2, "onsa {args:?}: {}{}", out.stdout, out.stderr);
        assert_eq!(codes_in(&out), vec!["E1103"], "onsa {args:?}: {}{}", out.stdout, out.stderr);
        assert_eq!(places(&out, "E1103"), vec![at_toml(line_of(&manifest, "panic = "), 9)], "onsa {args:?}");
    }
}

/// §15.3 `panic` row, S-1468: the other values of a plugin target (`trap`, `halt`, `poison`) and `reset` of a
/// `staticlib` and of a `source` target are not reported: `check` and `test` exit 0.
#[test]
fn the_other_panic_values_and_kinds_are_not_reported() {
    let mut manifest = format!("{PACKAGE}{PLUGIN}");
    for p in ["trap", "halt", "poison"] {
        manifest.push_str(&format!("\n[targets.clap_{p}]\nkind = \"clap\"\nplatform = \"host\"\npanic = \"{p}\"\n"));
    }
    manifest.push_str("\n[targets.lib_reset]\nkind = \"staticlib\"\nplatform = \"host\"\npanic = \"reset\"\n");
    manifest
        .push_str("\n[targets.src_reset]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\npanic = \"reset\"\n");
    let d = package("plugin_panic_other", &manifest, FLOW_SOURCE);
    for cmd in ["check", "test"] {
        let out = run(d.root(), &[cmd, &d.arg()]);
        assert_eq!(out.code, 0, "onsa {cmd}: {}{}", out.stdout, out.stderr);
    }
}

/// Each flow is one line, so the line of a flow is its number in this source (the first is line 1).
const BUS_SOURCE: &str = "\
@export pub flow ok_mono(x: F32 at sample) -> F32 at sample { x }
@export pub flow bad_f64(x: F64 at sample) -> F64 at sample { x }
@export pub flow int_over(x: F32 at sample, @param(min: 0, max: 16777217, default: 0) n: I32 at param) -> F32 at sample { x * F32.from(n) }
@export pub flow spare_f64(x: F64 at sample) -> F64 at sample { x }
@export pub flow spare_int_over(x: F32 at sample, @param(min: 0, max: 16777217, default: 0) n: I32 at param) -> F32 at sample { x * F32.from(n) }
";

/// §11.7, §14.2, §14.3, §18.1, S-583, S-581: what a plugin can take is checked by the build of the plugin target alone, for
/// the flows a `[[plugin]]` names: an `F64` is an E0200 (line 2), an integer parameter with too many steps an E0809 (line 3, and nothing
/// else: an `@param` itself is taken), exit code 1; the same forms that no `[[plugin]]` names (lines 4, 5) are not
/// reported; `check` and the build of a `source` target pass.
#[test]
fn what_a_plugin_cannot_take_is_reported_by_the_plugin_build_alone() {
    let mut manifest =
        format!("{PACKAGE}\n[export]\nprefix = \"d_\"\n\n[targets.p]\nkind = \"clap\"\nplatform = \"host\"\n");
    manifest.push_str("\n[targets.s]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n");
    for (i, flow) in ["ok_mono", "bad_f64", "int_over"].iter().enumerate() {
        manifest.push_str(&format!(
            "\n[[plugin]]\nflow = \"m.{flow}\"\nid = \"com.example.t{i}\"\nname = \"Voice\"\nvendor = \"Example\"\nversion = \"1.0.0\"\ncategory = \"effect\"\n"
        ));
    }
    let d = package("plugin_bus", &manifest, BUS_SOURCE);
    let out = run(d.root(), &["build", "--target", "p", &d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let mut codes = codes_in(&out);
    codes.sort();
    assert_eq!(codes, vec!["E0200", "E0809"], "{}{}", out.stdout, out.stderr);
    let m = |line| ("m.onsa".to_string(), line);
    let lines = |code: &str| places(&out, code).into_iter().map(|(f, l, _)| (f, l)).collect::<Vec<_>>();
    assert_eq!(lines("E0200"), vec![m(2)]);
    assert_eq!(lines("E0809"), vec![m(3)]);
    let out = run(d.root(), &["check", &d.arg()]);
    assert_eq!(out.code, 0, "check: {}{}", out.stdout, out.stderr);
    let out = run(d.root(), &["build", "--target", "s", &d.arg()]);
    assert_eq!(out.code, 0, "the source target: {}{}", out.stdout, out.stderr);
}
