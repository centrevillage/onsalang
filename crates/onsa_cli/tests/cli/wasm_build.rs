//! `onsa build` of a target with `kind = "wasm-worklet"`: the `.wasm` it writes, and what stops it (spec §14.2, §14.4, §15.3, §18.1, §18.2;
//! S-838, S-1486, S-1487, S-1488, S-1491, S-1494; M6-04 U1/t). The cases of `tests/spec/manifest/` (`*wasm_worklet*`) hold the line of each diagnostic of
//! the manifest and the sizes that the budgets count.
//!
//! Not written: the JavaScript of the wrapper and `--html` (the next unit, so no test says that there is no `.js`), what is inside the module (the check
//! of the backends and the data of its custom section), E1010 (this version has no `extern` block), `test --backends all` with such a target (a gap).

use std::path::Path;

use serde_json::Value;

use crate::package_header_files::{build, built, codes_of, manifest, package, read};
use crate::test_support::*;

const WEB: &str = "\n[targets.web]\nkind = \"wasm-worklet\"\n";

/// The first 8 bytes of a WebAssembly module of the version 1.
const WASM_1: [u8; 8] = [0, b'a', b's', b'm', 1, 0, 0, 0];

const FLOW: &str = "@export
pub flow tone(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) amount: F32 at param) -> F32 at sample {
  let p = prev~(^p) * amount + x
  p
}
";

/// A function with two places that can panic (an index and `panic`), and a test.
const FUNCTION: &str = "@export
pub fn picked(xs: Span[F32], i: U32) -> F32 {
  if i > 7 {
    panic(\"zq_message_of_picked\")
  }
  xs[i]
}

test \"two\" {
  assert 1 + 1 == 2
}
";

/// The package `voice` with the prefix `vc_`: a flow in one module and a function in another.
fn voice(tag: &str, targets: &str) -> Dir {
    package(tag, &manifest("voice", Some("vc_"), targets), &[("dsp.onsa", FLOW), ("wpanic_zq.onsa", FUNCTION)])
}

/// The files below `dir` as paths from it, sorted; none when there is no such directory.
fn files_below(dir: &Path) -> Vec<String> {
    let mut found = Vec::new();
    let mut left = vec![dir.to_path_buf()];
    while let Some(d) = left.pop() {
        for entry in std::fs::read_dir(&d).into_iter().flatten() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                left.push(path);
            } else {
                found.push(path.strip_prefix(dir).unwrap().to_string_lossy().into_owned());
            }
        }
    }
    found.sort();
    found
}

fn out_dir(d: &Dir, target: &str) -> std::path::PathBuf {
    d.root().join("target").join(target)
}

fn of_extension(files: &[String], ext: &str) -> Vec<String> {
    files.iter().filter(|f| Path::new(f).extension().is_some_and(|e| e == ext)).cloned().collect()
}

fn bytes(path: &Path) -> Vec<u8> {
    std::fs::read(path).unwrap_or_else(|e| panic!("no {}: {e}", path.display()))
}

fn holds(all: &[u8], word: &str) -> bool {
    all.windows(word.len()).any(|w| w == word.as_bytes())
}

fn report(d: &Dir, target: &str) -> Value {
    serde_json::from_str(&read(d, target, "onsa_build.json")).expect("onsa_build.json is JSON")
}

fn listed(report: &Value) -> Vec<String> {
    array_of(report, "files").iter().map(|f| f.as_str().expect("a file is a string").to_string()).collect()
}

/// The number of diagnostics in the text of a command.
fn diagnostic_count(out: &Out) -> usize {
    out.stdout.lines().chain(out.stderr.lines()).filter(|l| l.contains(": error[")).count()
}

/// §14.4 ("`.wasm` を一つ"), §14.2 (the stem `<prefix><package>`), §18.1 (the row of `build`: the products go to `target/<name>/`; `onsa_build.json` with
/// `kind` and `files`): the build ends with exit code 0 and no diagnostic and writes one `.wasm`, `vc_voice.wasm`, of the version 1; no C source,
/// header, object or archive, and no page (`--html` was not given). `check` and `test --target` of the same package end with exit code 0.
#[test]
fn the_build_writes_one_wasm_named_from_the_prefix_and_the_package() {
    let d = voice("wasm_one", WEB);
    for args in [&["check"][..], &["test", "--target", "web"][..]] {
        let out = run(d.root(), &[args, &[&d.arg()]].concat());
        assert_eq!(out.code, 0, "{args:?}: {}{}", out.stdout, out.stderr);
    }
    built(&d, "web");
    let files = files_below(&out_dir(&d, "web"));
    assert_eq!(of_extension(&files, "wasm"), ["vc_voice.wasm"], "{files:?}");
    for ext in ["c", "h", "o", "a", "html"] {
        assert_eq!(of_extension(&files, ext), Vec::<String>::new(), "a .{ext} file: {files:?}");
    }
    let report = report(&d, "web");
    assert_eq!(str_of(&report, "kind"), "wasm-worklet", "{report}");
    let listed = listed(&report);
    assert!(listed.iter().any(|f| f == "vc_voice.wasm"), "the report does not list the module: {report}");
    for f in &listed {
        assert!(files.contains(f), "the report lists {f}, which is not there: {files:?}");
    }
    let module = bytes(&out_dir(&d, "web").join("vc_voice.wasm"));
    assert_eq!(module.get(..8), Some(&WASM_1[..]), "the header of the module");
}

/// §14.4 ("全ての `@export` の flow と関数"), S-1491 (2) ("関数だけのパッケージは書く"): a package that exports only flows, and one that exports only functions,
/// each writes its `.wasm`.
#[test]
fn a_package_of_flows_only_and_one_of_functions_only_write_the_wasm() {
    for (name, source) in [("flows", FLOW), ("fns", FUNCTION)] {
        let d = package(&format!("wasm_only_{name}"), &manifest(name, Some("vc_"), WEB), &[("main.onsa", source)]);
        built(&d, "web");
        let files = files_below(&out_dir(&d, "web"));
        let module = format!("vc_{name}.wasm");
        assert_eq!(of_extension(&files, "wasm"), std::slice::from_ref(&module), "{name}: {files:?}");
        assert_eq!(bytes(&out_dir(&d, "web").join(module)).get(..8), Some(&WASM_1[..]), "{name}");
    }
}

/// S-1491 (2), S-838, §14.2: with no `@export` item (`pub` is not `@export`) the build ends with exit code 0, says that no `.wasm` was generated, and
/// writes `onsa_build.json` and no `.wasm`, with a `prefix` and without one.
#[test]
fn a_package_without_export_items_writes_no_wasm_and_says_so() {
    let source = "pub fn f() -> I32 { 1 }

pub flow gain(x: F32 at sample) -> F32 at sample { x * 0.5 }
";
    for (tag, prefix) in [("no_prefix", None), ("prefix", Some("dm_"))] {
        let d = package(&format!("wasm_no_export_{tag}"), &manifest("demo", prefix, WEB), &[("main.onsa", source)]);
        let out = built(&d, "web");
        let said = format!("{}{}", out.stdout, out.stderr);
        assert!(said.contains("no .wasm was generated"), "{tag}: {said}");
        let files = files_below(&out_dir(&d, "web"));
        assert!(files.iter().any(|f| f == "onsa_build.json"), "{tag}: {files:?}");
        assert_eq!(of_extension(&files, "wasm"), Vec::<String>::new(), "{tag}: {files:?}");
        assert_eq!(of_extension(&listed(&report(&d, "web")), "wasm"), Vec::<String>::new(), "{tag}");
    }
}

/// §18.2 (`--out` gives the output directory), §18.1: `build --out <dir>` writes the `.wasm` and `onsa_build.json` in `<dir>` and nothing in
/// `target/web`; the module is the same as the one of the default directory.
#[test]
fn out_puts_the_wasm_in_the_directory_given() {
    let d = voice("wasm_out", WEB);
    let elsewhere = d.path("elsewhere/web");
    let out = run(d.root(), &["build", "--target", "web", "--out", &elsewhere, &d.arg()]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert_eq!(diagnostic_count(&out), 0, "{}{}", out.stdout, out.stderr);
    let files = files_below(Path::new(&elsewhere));
    assert_eq!(of_extension(&files, "wasm"), ["vc_voice.wasm"], "{files:?}");
    assert!(files.iter().any(|f| f == "onsa_build.json"), "{files:?}");
    assert_eq!(files_below(&out_dir(&d, "web")), Vec::<String>::new(), "files in target/web with --out");
    built(&d, "web");
    assert_eq!(bytes(&Path::new(&elsewhere).join("vc_voice.wasm")), bytes(&out_dir(&d, "web").join("vc_voice.wasm")));
}

/// §18.1 ("`--harness` と `--against` は…`kind` が `"source"` か `"staticlib"` のターゲットに使う（ほかは使い方の誤り）"), §18.2: exit code 2, no diagnostic
/// with a code, and nothing written.
#[test]
fn harness_is_a_usage_error_and_writes_nothing() {
    let d = voice("wasm_harness", WEB);
    let out = run(d.root(), &["build", "--target", "web", "--harness", &d.arg()]);
    assert_eq!(out.code, 2, "{}{}", out.stdout, out.stderr);
    assert_eq!(codes_of(&out), Vec::<String>::new(), "a usage error has no code: {}{}", out.stdout, out.stderr);
    assert!(!out.stderr.trim().is_empty() || !out.stdout.trim().is_empty(), "the command says nothing");
    assert_eq!(files_below(&out_dir(&d, "web")), Vec::<String>::new());
}

/// §18.2 (exit code 1), §14.2 (E0610, E0820 are checks of the build of the target): an error of the source, an effect the target does not provide and a
/// state over its budget each end the build with exit code 1 and write nothing.
#[test]
fn an_error_of_the_source_or_of_the_build_ends_with_1_and_writes_nothing() {
    let budget = format!("{WEB}[targets.web.memory]\nfast_budget = 1\n");
    for (code, targets, extra) in [
        ("E0401", WEB, "pub fn wrong() -> I32 { true }\n"),
        ("E0610", WEB, "@export\npub fn heap() -> U32 uses {Alloc} { 1 }\n"),
        ("E0820", budget.as_str(), ""),
    ] {
        let d = package(
            &format!("wasm_fails_{code}"),
            &manifest("voice", Some("vc_"), targets),
            &[("dsp.onsa", FLOW), ("more.onsa", extra)],
        );
        let out = build(&d, "web");
        assert_eq!(out.code, 1, "{code}: {}{}", out.stdout, out.stderr);
        assert_eq!(codes_of(&out), [code], "{}{}", out.stdout, out.stderr);
        assert_eq!(files_below(&out_dir(&d, "web")), Vec::<String>::new(), "{code}: files were written");
    }
}

/// §15.3 (the keys of a target; `panic`: `"reset"` is E1103, `"trap"` and `"halt"` are E0200; `provides`: an effect the target does not give), S-1487 (4),
/// S-1488 (9), S-1494: each value that a `wasm-worklet` target does not take is one diagnostic (the kind has none), with exit code 2 (§18.2), and
/// nothing is written.
#[test]
fn a_value_the_target_does_not_take_is_the_one_diagnostic_and_writes_nothing() {
    for (i, (code, keys)) in [
        ("E0200", "panic = \"trap\"\n"),
        ("E0200", "panic = \"halt\"\n"),
        ("E1103", "panic = \"reset\"\n"),
        ("E0200", "provides = [\"Alloc\"]\n"),
        ("E0200", "fp = \"strict-ftz\"\n"),
        ("E0200", "main_frame = \"static\"\n"),
        ("E0200", "[targets.web.memory]\nhot_section = \".data\"\n"),
    ]
    .into_iter()
    .enumerate()
    {
        let d = voice(&format!("wasm_value_{i}"), &format!("{WEB}{keys}"));
        let out = build(&d, "web");
        assert_eq!(out.code, 2, "{keys}: {}{}", out.stdout, out.stderr);
        assert_eq!(codes_of(&out), [code], "{keys}: {}{}", out.stdout, out.stderr);
        assert_eq!(diagnostic_count(&out), 1, "{keys}: {}{}", out.stdout, out.stderr);
        assert_eq!(files_below(&out_dir(&d, "web")), Vec::<String>::new(), "{keys}: files were written");
    }
}

/// §15.3 ("onsa.lock が同じなら、Onsa が生成するファイル（…WASM など）は同一"): a second build, and the build of the same package at another place, give the
/// same bytes.
#[test]
fn the_same_sources_give_the_same_bytes() {
    let d = voice("wasm_same_a", WEB);
    let module = out_dir(&d, "web").join("vc_voice.wasm");
    built(&d, "web");
    let first = bytes(&module);
    built(&d, "web");
    assert!(bytes(&module) == first, "a second build gave other bytes");
    let other = voice("wasm_same_at_a_longer_place", WEB);
    built(&other, "web");
    assert!(bytes(&out_dir(&other, "web").join("vc_voice.wasm")) == first, "another place gave other bytes");
}

/// S-1488 (9) ("`platform` は読まない"), §15.3 (`panic`: the default of `wasm-worklet` is `"poison"`, S-1487 (4)): with no `platform` the build is
/// done; whatever `platform` says (a host, a triple with no OS, a cross triple, no triple at all) there is no diagnostic and the module is the same.
/// So is `panic = "poison"` written out.
#[test]
fn platform_is_not_read_and_the_default_of_panic_is_poison() {
    let d = voice("wasm_platform_none", WEB);
    built(&d, "web");
    let plain = bytes(&out_dir(&d, "web").join("vc_voice.wasm"));
    for (i, keys) in [
        "platform = \"host\"\n",
        "platform = \"thumbv7em-none-eabihf\"\n",
        "platform = \"x86_64-pc-windows-msvc\"\n",
        "platform = \"not a triple\"\n",
        "platform = \"\"\n",
        "panic = \"poison\"\n",
    ]
    .into_iter()
    .enumerate()
    {
        let d = voice(&format!("wasm_platform_{i}"), &format!("{WEB}{keys}"));
        let out = built(&d, "web");
        assert_eq!(diagnostic_count(&out), 0, "{keys}: {}{}", out.stdout, out.stderr);
        assert!(bytes(&out_dir(&d, "web").join("vc_voice.wasm")) == plain, "{keys}: other bytes");
    }
}

/// §14.4 ("`panic_messages = false` では、`msg` と `file` は空の文字列を指す"), §9.2 (the strings of the message and of the file name are left out): the
/// module of the default holds the message of `panic` and the name of the file; with `panic_messages = false` it holds neither.
#[test]
fn panic_messages_false_leaves_the_strings_out_of_the_wasm() {
    for (tag, keys, held) in [("default", "", true), ("off", "panic_messages = false\n", false)] {
        let d = voice(&format!("wasm_messages_{tag}"), &format!("{WEB}{keys}"));
        built(&d, "web");
        let module = bytes(&out_dir(&d, "web").join("vc_voice.wasm"));
        for word in ["zq_message_of_picked", "wpanic_zq.onsa"] {
            assert_eq!(holds(&module, word), held, "{tag}: {word}");
        }
    }
}

/// §12.4 (the sizes depend on `memory.bulk` and the width of a pointer; the layout), §14.4 (wasm32), S-1488 (9): `interface --target` of a
/// `wasm-worklet` target shows the sizes with pointers of 4 bytes, also when its `platform` names a 64-bit machine. By hand: `bulky` with bulk is
/// `_bulk` 4 + `w` 4 + 2 -> 12, bulk 8 * 4 = 32; `nest` 4 + 12 + 2 -> 20; with no bulk 32 + 4 + 2 -> 40 and 40 + 2 -> 44; `Holder` is a handle of 4 and
/// an `F32`.
#[test]
fn interface_of_the_target_shows_the_sizes_of_wasm32() {
    let source = "pub flow bulky(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 8)
  d
}

pub flow nest(x: F32 at sample) -> F32 at sample { bulky~(x) }

pub struct Holder { buf: Buf[F32], gain: F32 }
";
    let platform = "platform = \"x86_64-unknown-linux-gnu\"\n";
    let targets = format!(
        "{WEB}{platform}[targets.web.memory]\nbulk = true\n\n[targets.flat]\nkind = \"wasm-worklet\"\n{platform}"
    );
    let d = package("wasm_sizes", &manifest("sizes", None, &targets), &[("main.onsa", source)]);
    for (target, rows) in [
        (
            "web",
            [
                "pub struct bulky.State  // Affine; size 12, bulk 32, align 4, bulk align 4",
                "pub struct nest.State  // Affine; size 20, bulk 32, align 4, bulk align 4",
                "pub struct Holder  // Affine; size 8, align 4",
            ],
        ),
        (
            "flat",
            [
                "pub struct bulky.State  // Affine; size 40, bulk 0, align 4, bulk align 1",
                "pub struct nest.State  // Affine; size 44, bulk 0, align 4, bulk align 1",
                "pub struct Holder  // Affine; size 8, align 4",
            ],
        ),
    ] {
        let out = run(d.root(), &["interface", "--target", target, &d.arg()]);
        assert_eq!(out.code, 0, "{target}: {}{}", out.stdout, out.stderr);
        for row in rows {
            assert!(out.stdout.lines().any(|l| l.trim() == row), "{target}: no line {row:?}:\n{}", out.stdout);
        }
    }
}
