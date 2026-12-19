//! onsa test --target <name> (spec §15.3, §15.5, §18.1, §18.2; S-155, S-156, S-161, S-832, S-1399, S-1401; W10-06 U2/t). By hand from the text, never from an output.
//! Not written (the spec does not fix it): --target twice, an unknown name beside an error of the manifest.

use std::collections::BTreeMap;

use serde_json::Value;

use crate::test_support::*;

/// Every test but "normal numbers" asserts the strict-ftz value, so it fails in strict.
const VALUES: &str = r#"use std.math.{max, min}
const TINY: F32 = 1.0e-40
const M: F32 = F32.from_bits(0x00800000)
const TINY64: F64 = 5.0e-324
const M64: F64 = F64.from_bits(0x0010000000000000)
fn half(x: F32) -> F32 { x * 0.5 }
fn half64(x: F64) -> F64 { x * 0.5 }
fn made(u: U32) -> F32 { F32.from_bits(u) }
fn narrow(x: F64) -> F32 { F32.round_from(x) }
test "a const" { assert TINY.to_bits() == 0 }
test "half of the smallest normal number" { assert half(M).to_bits() == 0 }
test "the sign of a flushed zero" { assert half(-M).to_bits() == 0x80000000 }
test "a comparison" { assert TINY == 0.0 && TINY <= 0.0 }
test "min and max" { assert max(TINY, 0.0).to_bits() == 0 && min(TINY, 1.0).to_bits() == 0 }
test "F32 to F64" { assert (TINY as F64).to_bits() == 0 }
test "F64 to F32" { assert narrow(1.0e-40).to_bits() == 0 }
test "an F64 const" { assert TINY64.to_bits() == 0 }
test "half of the smallest normal F64" { assert half64(M64).to_bits() == 0 }
test "from_bits" { assert made(0x000116C2).to_bits() == 0 && made(0x800116C2).to_bits() == 0x80000000 }
test "normal numbers" { assert (M * 1.5).to_bits() == 0x00C00000 && half(2.0) == 1.0 }
"#;
const EDGE: &str = r#"fn made(u: U32) -> F32 { F32.from_bits(u) }
fn mul(a: F32, b: F32) -> F32 { a * b }
test "below the smallest normal number" { assert mul(made(0x00800000), made(0x3F7FFFFF)).to_bits() == 0 }
test "the boundary is zero" { assert mul(made(0x00800001), made(0x3F7FFFFE)).to_bits() == 0 }
test "the boundary is the smallest normal number" { assert mul(made(0x00800001), made(0x3F7FFFFE)).to_bits() == 0x00800000 }
"#;
const BELOW: &str = "below the smallest normal number";
const ZERO: &str = "the boundary is zero";
const MIN: &str = "the boundary is the smallest normal number";
const TRIVIAL: &str = "test \"t\" { assert 1 + 1 == 2 }\n";
const HEAD: &str = "[package]\nname = \"demo\"\nedition = \"2026\"\n";
const K: &str = "kind = \"source\"\nlang = \"c\"\n";
const X: &str = "strict-ftz";
/// a to e: strict-ftz on a platform that is no x86 or ARM, or an ARM with no FPU (S-1401); f: a Thumb with an FPU; g: strict.
#[rustfmt::skip]
const CROSS: [(&str, &str, &str); 7] = [("a", "riscv64-unknown-linux-gnu", X), ("b", "thumbv6m-none-eabi", X), ("c", "thumbv7m-none-eabi", X), ("d", "thumbv8m.base-none-eabi", X),
    ("e", "powerpc-unknown-linux-gnu", X), ("f", "thumbv7em-none-eabihf", X), ("g", "riscv64-unknown-linux-gnu", "strict")];

/// Targets (name, platform, fp) of C source: target i (from 0) has platform at line 8 + 6i and fp at line 9 + 6i.
fn manifest(edition: &str, targets: &[(&str, &str, &str)]) -> String {
    let mut m = HEAD.replace("2026", edition);
    for (n, p, fp) in targets {
        m += &format!("\n[targets.{n}]\n{K}platform = \"{p}\"\nfp = \"{fp}\"\n");
    }
    m
}

fn package(tag: &str, manifest: &str, files: &[(&str, &str)]) -> Dir {
    let d = Dir::bare(tag);
    d.write("onsa.toml", manifest);
    files.iter().for_each(|(f, s)| d.write(f, s));
    d
}

/// onsa test --json <args> <file> (file "" is the package): the exit code, (code, file:line) of the diagnostics, the document.
fn go(d: &Dir, file: &str, args: &[&str]) -> (i32, Vec<(String, String)>, Value) {
    let p = d.path(file);
    let a: Vec<&str> = ["test", "--json"].into_iter().chain(args.iter().copied()).chain([p.as_str()]).collect();
    let out = run(d.root(), &a);
    let doc = doc_of(&out);
    let at = |x: &Value| (code_of(x).to_string(), format!("{}:{}", span_of(&x["span"]).file, span_of(&x["span"]).line));
    (out.code, diagnostics(&doc).iter().map(at).collect(), doc)
}

fn statuses(doc: &Value) -> BTreeMap<String, String> {
    tests_of(doc).iter().map(|t| (str_of(t, "name").to_string(), str_of(t, "status").to_string())).collect()
}

fn failed(doc: &Value) -> Vec<String> {
    statuses(doc).into_iter().filter(|(_, s)| s != "ok").map(|(n, _)| n).collect()
}

fn e(code: &str, pos: &str) -> (String, String) {
    (code.to_string(), pos.to_string())
}

/// §15.5, §18.2, S-1399: a strict-ftz target shows the test the flushed values (a const, a tiny result, a comparison, min/max, conversions, F64, from_bits); with no
/// --target, or a strict target, only "normal numbers" holds. A file argument selects its module as without a target.
#[test]
fn strict_ftz_shows_a_test_the_flushed_values_and_strict_does_not() {
    let m = manifest("2026", &[("s", "host", "strict"), ("z", "x86_64-unknown-linux-gnu", X)]);
    let d = package("values", &m, &[("m.onsa", VALUES), ("edge.onsa", EDGE)]);
    let (code, _, doc) = go(&d, "m.onsa", &["--target", "z"]);
    assert_eq!((code, failed(&doc), tests_of(&doc).len()), (0, vec![], 11));
    let names: Vec<String> = statuses(&doc).into_keys().filter(|n| n != "normal numbers").collect();
    let runs: [&[&str]; 2] = [&[], &["--target", "s"]];
    for args in runs {
        let (code, _, doc) = go(&d, "m.onsa", args);
        assert_eq!((code, failed(&doc)), (1, names.clone()), "{args:?}");
    }
}

/// §15.5, S-156: below the smallest normal number every strict-ftz target gives 0; the boundary is found before or after the rounding, so exactly one of the two boundary
/// tests holds, and the targets of one architecture agree (x86: 64 and 32 bit; ARM: AArch64, Apple's spelling, Thumb). strict rounds into the denormal numbers.
#[test]
fn the_boundary_of_strict_ftz_is_the_same_for_the_targets_of_one_architecture() {
    let all =
        [("x1", "x86_64-unknown-linux-gnu"), ("x2", "i686-unknown-linux-gnu"), ("a1", "aarch64-unknown-linux-gnu")];
    let all: Vec<_> = all.into_iter().chain([("a2", "arm64-apple-darwin"), ("a3", "thumbv7em-none-eabihf")]).collect();
    let ts: Vec<_> = all.iter().map(|&(n, p)| (n, p, X)).chain([("s", "host", "strict")]).collect();
    let d = package("edge", &manifest("2026", &ts), &[("edge.onsa", EDGE)]);
    let of = |t: &str| go(&d, "edge.onsa", &["--target", t]).2;
    let st: BTreeMap<String, _> = all.iter().map(|&(t, _)| (t.to_string(), statuses(&of(t)))).collect();
    for (t, s) in &st {
        assert_eq!(s[BELOW], "ok", "{t}");
        assert_ne!(s[ZERO], s[MIN], "{t}: exactly one of the two holds: {s:?}");
    }
    for (a, b) in [("x1", "x2"), ("a1", "a2"), ("a1", "a3")] {
        assert_eq!(st[a], st[b], "{a} {b}");
    }
    // ARM finds a tiny result before the rounding and x86 after it, as the C shows on the machines (fp_values_c.rs).
    assert_eq!((&st["a1"][ZERO][..], &st["x1"][MIN][..]), ("ok", "ok"));
    assert_eq!(failed(&of("s")), [BELOW, ZERO]);
}

/// §18.1, §18.2: a name that is no target (also with --json, and with the case changed), no name, and no manifest are usage errors: exit code 2, nothing on stdout, no code.
#[test]
fn a_name_that_is_no_target_and_a_missing_name_are_usage_errors_with_no_code() {
    let d = package("usage", &manifest("2026", &[("z", "host", X)]), &[("m.onsa", TRIVIAL)]);
    let bare = Dir::bare("usage_bare");
    bare.write("m.onsa", TRIVIAL);
    let runs: [(&Dir, &[&str]); 5] = [
        (&d, &["test", "--target", "nope"]),
        (&d, &["test", "--json", "--target", "nope"]),
        (&d, &["test", "--target", "Z"]),
        (&d, &["test", "--target"]),
        (&bare, &["test", "--target", "z", "m.onsa"]),
    ];
    for (dir, args) in runs {
        let out = run(dir.root(), args);
        assert_eq!((out.code, out.stdout.as_str()), (2, ""), "{args:?}: {}", out.stderr);
        assert!(!out.stderr.is_empty() && !out.stderr.contains("[E"), "{args:?}: {}", out.stderr);
    }
    assert_eq!(run(d.root(), &["test", "--target", "z"]).code, 0);
}

/// §18.2: --target goes with --filter (the target shows: ok with z, failed without); a filter that matches nothing is still a usage error.
#[test]
fn the_target_goes_with_filter() {
    let d = package("combine", &manifest("2026", &[("z", "aarch64-unknown-linux-gnu", X)]), &[("m.onsa", VALUES)]);
    let (code, _, doc) = go(&d, "", &["--target", "z", "--filter", "from_bits"]);
    assert_eq!((code, identities(&doc), failed(&doc)), (0, vec![("m".into(), "from_bits".into())], vec![]));
    let (code, _, doc) = go(&d, "", &["--filter", "from_bits"]);
    assert_eq!((code, failed(&doc)), (1, vec!["from_bits".to_string()]));
    let out = run(d.root(), &["test", "--json", "--target", "z", "--filter", "no such test"]);
    assert_eq!((out.code, out.stdout.as_str()), (2, ""), "{}", out.stderr);
}

/// §15.5, §18.1, S-1401: strict-ftz for an architecture that is no x86 or ARM, and for thumbv6m, thumbv7m, thumbv8m.base (no FPU), is one E0200 at the value of fp (column 6),
/// exit code 2, with the text of build, no candidate, and a note at the line of platform that shows fp = "strict". thumbv7em-none-eabihf and strict have none; test with no target is not stopped.
#[test]
fn strict_ftz_for_a_platform_the_compiler_cannot_set_is_an_e0200_at_fp_as_in_build() {
    let d = package("e0200", &manifest("2026", &CROSS), &[("m.onsa", TRIVIAL)]);
    let root = d.arg();
    let header = |o: &Out| -> Vec<String> {
        format!("{}{}", o.stdout, o.stderr).lines().filter(|l| l.contains("error[E0200]")).map(str::to_string).collect()
    };
    for (i, &(name, _, _)) in CROSS.iter().enumerate().take(5) {
        let (code, at, doc) = go(&d, "", &["--target", name]);
        let line = 9 + 6 * i as u64;
        assert_eq!((code, at), (2, vec![e("E0200", &format!("onsa.toml:{line}"))]), "{name}");
        let dg = &diagnostics(&doc)[0];
        assert_eq!((span_of(&dg["span"]).col, fixes_of(dg).len()), (6, 0), "{dg}");
        let notes = notes_of(dg);
        assert!(notes.iter().any(|n| n.get("span").is_some_and(|s| span_of(s).line == line - 1)), "{dg}");
        assert!(notes.iter().any(|n| str_of(n, "message").contains("fp = \"strict\"")), "{dg}");
        if i < 2 {
            let (t, b) = (
                header(&run(d.root(), &["test", "--target", name, &root])),
                header(&run(d.root(), &["build", "--target", name, &root])),
            );
            assert!(!t.is_empty() && t == b, "{name}: {t:?} {b:?}");
        }
    }
    for name in ["f", "g"] {
        let (code, at, doc) = go(&d, "", &["--target", name]);
        assert_eq!((code, at, failed(&doc), tests_of(&doc).len()), (0, vec![], vec![], 1), "{name}");
    }
    assert_eq!(go(&d, "", &[]).0, 0);
}

/// §18.1: the E0200 of fp comes with the other errors of the manifest in one run (an E1103 at the edition) and before the source is read (the E0401 of m.onsa shows only
/// when the manifest has no error); with no --target the E0200 of a target is not reported.
#[test]
fn the_e0200_of_fp_comes_with_the_errors_of_the_manifest_and_before_the_source() {
    let run_with = |edition: &str, args: &[&str]| {
        let d = package("order", &manifest(edition, &CROSS[..1]), &[("m.onsa", "pub fn f() -> I32 {\n  true\n}\n")]);
        let (code, at, _) = go(&d, "", args);
        (code, at)
    };
    let (e1103, e0200, e0401) = (e("E1103", "onsa.toml:3"), e("E0200", "onsa.toml:9"), e("E0401", "m.onsa:2"));
    assert_eq!(run_with("2025", &["--target", "a"]), (2, vec![e1103.clone(), e0200.clone()]));
    assert_eq!(run_with("2025", &[]), (2, vec![e1103]));
    assert_eq!(run_with("2026", &["--target", "a"]), (2, vec![e0200]));
    assert_eq!(run_with("2026", &[]), (1, vec![e0401]));
}

/// §18.1 (the checks that need no source), §15.3, S-161, S-832: test --target makes the checks of build that need no C: a missing platform (E1104 at the heading), a platform
/// this version cannot tell (E0200 at the value), and the E0200 of a value of the target (§15.3: "そのターゲットのビルドと `--target` を取るコマンドで出す", S-154), here the kind of a cross
/// staticlib (t), as build has it. It makes none of those that read the source or the layout: not the prefix of an @export item (h), not the E0820 of a fast_budget of one byte (h).
#[test]
fn test_target_makes_the_checks_of_the_manifest_and_not_those_of_the_source_or_the_layout() {
    let s = "kind = \"staticlib\"\nplatform = ";
    let m = format!(
        "{HEAD}\n[targets.m]\n{K}\n[targets.u]\n{K}platform = \"nonsense\"\n\n[targets.h]\n{K}platform = \"host\"\n"
    );
    let m = m + &format!("\n[targets.h.memory]\nfast_budget = 1\n\n[targets.t]\n{s}\"thumbv7em-none-eabihf\"\n");
    let src = "@export\npub flow acc(x: F32 at sample) -> F32 at sample {\n  let y = prev~(^y) * 0.5 + x\n  y\n}\n\n"
        .to_string()
        + TRIVIAL;
    let d = package("no_c", &m, &[("m.onsa", src.as_str())]);
    let wants = [("m", 2, "E1104", 5), ("u", 2, "E0200", 12), ("h", 0, "", 0), ("t", 2, "E0200", 23)];
    for (name, want, code, line) in wants {
        let (c, at, _) = go(&d, "", &["--target", name]);
        let at_want = if code.is_empty() { vec![] } else { vec![e(code, &format!("onsa.toml:{line}"))] };
        assert_eq!((c, at), (want, at_want), "{name}");
    }
    for (name, code) in [("h", "E1104"), ("t", "E0200")] {
        let built = run(d.root(), &["build", "--target", name, &d.arg()]);
        assert!(built.code == 2 && format!("{}{}", built.stdout, built.stderr).contains(code), "{name}");
    }
}

/// §9.2, §18.2: a panic of a test is a failed test whatever the panic of the target; the records are those of the run with no target. The run is limited to a minute.
#[test]
fn a_panic_of_a_test_is_a_failure_whatever_the_panic_of_the_target() {
    let src = "test \"ok\" { assert 1 == 1 }\ntest \"an index\" {\n  let xs: [I32; 2] = [1, 2]\n  let i: U32 = 2\n  assert xs[i] == 0\n}\ntest \"a panic\" { panic(\"boom\") }\n";
    let kinds = ["poison", "trap", "reset", "halt"];
    let m = kinds
        .iter()
        .fold(HEAD.to_string(), |m, p| m + &format!("\n[targets.{p}]\n{K}platform = \"host\"\npanic = \"{p}\"\n"));
    let d = package("panic", &m, &[("m.onsa", src)]);
    let (code, _, base) = go(&d, "", &[]);
    assert_eq!((code, failed(&base)), (1, vec!["a panic".to_string(), "an index".to_string()]));
    for p in kinds {
        let out = run_limited(d.root(), &["test", "--json", "--target", p, &d.arg()], 60);
        assert_eq!((out.code, &doc_of(&out)["tests"]), (1, &base["tests"]), "{p}: {}{}", out.stdout, out.stderr);
    }
}
