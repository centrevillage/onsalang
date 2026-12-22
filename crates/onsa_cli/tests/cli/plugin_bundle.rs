//! The bundle that the build of a `kind = "clap"` target makes (M10-01 U3/t; spec §14.2 "生成するファイルの名前は `<prefix><package>` を幹にする", §14.3 "プラグイン" (the bundle, the name of the
//! entry, the identifier of a macOS bundle, the licence text), §15.3 (the host `platform`, "プラグインの束（§14.3）は外部の C ツールチェーンの出力で、この約束の外"), §18.2 `onsa build`; S-580,
//! S-1461, S-1468). By hand from the text and from the decisions of M10-01: the bundle is in the output directory, named `<stem>.clap` with the stem `<prefix><package>`. On macOS it is the directory
//! `<stem>.clap/Contents/{Info.plist, MacOS/<stem>}`; on Linux it is the one shared library `<stem>.clap`. `Info.plist` has `CFBundleIdentifier` (`onsa.` and the stem with `_` replaced by
//! `-`), `CFBundleExecutable` and `CFBundleName` (the stem), `CFBundlePackageType` (`BNDL`) and `CFBundleInfoDictionaryVersion` (`6.0`), and no field of a version. The bundle is made
//! again from nothing at each build. `files` of `onsa_build.json` lists the files of the bundle as paths from the output directory, with no new key and no `note`.
//!
//! What is checked, in the order of the work ticket (the number of the case):
//! 1. the files of the bundle, with no more and no less (the two tests `the_bundle_...` and `the_info_plist_...`; the stem `my_lab_fx_unit` has the prefix `my_lab_` with two `_`
//!    and a package with a `_`, so every `_` of the stem goes to `-` in the identifier);
//! 2. the one name that the bundle exports (`clap_entry`);
//! 3. the C sources, the fixed C and the glue, the CLAP header and its licence in the output directory, `onsa_build.json`, the standard output;
//! 4. a second build in the same directory gives the same files, and what the first one left in the bundle (an extra file, a spoiled file) is gone;
//! 5. `provides = ["Alloc"]`, `fp = "strict-ftz"`, `panic = "trap"` and `"halt"`, `memory.bulk = true` each make a bundle (targets of one package);
//! 6. `--out <dir>` puts the bundle in that directory;
//! 7. an `@export` flow that no `[[plugin]]` names (with an `@param`) does not stop the bundle, and two rows make one bundle.
//!
//! Not checked here, because it is the work of the other tests: the diagnostics of the manifest and of the conditions of the plugin (U2/t), what the plugin does when a host loads it (the harness of
//! `crates/onsa_tests/tests/clap.rs`, which will load the real bundle). Not fixed by the spec, so not written: the order of `files`, whether `files` lists the CLAP headers and the C files of the output
//! directory (only that every listed file exists and the files of the bundle are listed), the fields of `Info.plist` beyond the five and the absence of the two fields of a version, the position of
//! the CLAP headers other than `clap/entry.h` and `clap/LICENSE`, the words of the standard output (only that it names the bundle), what a build leaves in the output directory outside the bundle
//! and the files it writes, and the other symbols that a linker adds to a shared library of Linux (see `LINKER_SYMBOLS`). Windows and the cross `platform` are E0200 (not here).
//!
//! Tests that the implementation does not pass yet carry `#[ignore = "<work>"]` naming the work that fixes their cause.
#![cfg(any(target_os = "macos", target_os = "linux"))]

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;
use std::sync::OnceLock;

use serde_json::Value;

use crate::package_header_files::{built, manifest, package, read};
use crate::test_support;

use test_support::*;

const GAIN: &str = "@export\npub flow gain(x: F32 at sample) -> F32 at sample { x * 0.5 }\n";

/// The flow of §14.2's example package `voice` that a bundle test needs: in the module `dsp`.
const VOICE: &str = "@export\npub flow voice(x: F32 at sample) -> F32 at sample { x * 0.5 }\n";

/// A flow with a panic (an index out of an array), a delay line in the bulk area and a table: the targets of `panic`, `memory.bulk` and `fp` have something to change.
const BOOM: &str = "@export
pub flow boom(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 32)
  let t = [1.0, 2.0, 4.0, 8.0]
  t[U32.trunc_sat(x)] + 0.5 * d
}
";

/// Three exports: `left` and `right` are named by a `[[plugin]]` row, `spare` (with an `@param`) is not.
const MULTI: &str = "@export
pub flow left(x: F32 at sample) -> F32 at sample { x * 0.5 }

@export
pub flow right() -> F32 at sample {
  let n = prev~(^n) + 0.01
  n - 0.5
}

@export
pub flow spare(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) g: F32 at param) -> F32 at sample { x * g }
";

/// Symbols that the linker of Linux (GNU ld) puts in the dynamic table of every shared library, whatever it is made from. They are not what the generated C exports.
const LINKER_SYMBOLS: [&str; 5] = ["_init", "_fini", "_edata", "_end", "__bss_start"];

fn row(flow: &str, id: &str, name: &str, category: &str) -> String {
    format!(
        "\n[[plugin]]\nflow = \"{flow}\"\nid = \"{id}\"\nname = \"{name}\"\nvendor = \"Onsa test\"\nversion = \"1.0.0\"\ncategory = \"{category}\"\n"
    )
}

/// A target of the host with `kind = "clap"`: `keys` follow its own keys, `tables` are the tables below it.
fn plugin_target(name: &str, keys: &str, tables: &str) -> String {
    format!("\n[targets.{name}]\nkind = \"clap\"\nplatform = \"host\"\n{keys}{tables}")
}

fn plugin_manifest(name: &str, prefix: &str, targets: &str, rows: &[String]) -> String {
    manifest(name, Some(prefix), &format!("{targets}{}", rows.concat()))
}

/// The files of the bundle `<stem>.clap` as paths from the output directory (§14.3; S-1461; the decisions of M10-01).
fn bundle_files(stem: &str) -> Vec<String> {
    if cfg!(target_os = "macos") {
        vec![format!("{stem}.clap/Contents/Info.plist"), format!("{stem}.clap/Contents/MacOS/{stem}")]
    } else {
        vec![format!("{stem}.clap")]
    }
}

/// The executable of the bundle: the file that a host loads.
fn exe_path(stem: &str) -> String {
    if cfg!(target_os = "macos") { format!("{stem}.clap/Contents/MacOS/{stem}") } else { format!("{stem}.clap") }
}

/// The first bytes of a Mach-O (64 bits, little endian) or an ELF file.
fn exe_magic() -> &'static [u8] {
    if cfg!(target_os = "macos") { &[0xcf, 0xfa, 0xed, 0xfe] } else { b"\x7fELF" }
}

/// The regular files below `root`, as paths from it with `/`, sorted.
fn files_under(root: &Path) -> Vec<String> {
    fn walk(dir: &Path, prefix: &str, out: &mut Vec<String>) {
        for e in std::fs::read_dir(dir).unwrap_or_else(|e| panic!("read {}: {e}", dir.display())) {
            let e = e.unwrap();
            let name = e.file_name().to_string_lossy().into_owned();
            let rel = if prefix.is_empty() { name } else { format!("{prefix}/{name}") };
            if e.file_type().unwrap().is_dir() {
                walk(&e.path(), &rel, out);
            } else {
                out.push(rel);
            }
        }
    }
    let mut out = Vec::new();
    walk(root, "", &mut out);
    out.sort();
    out
}

/// The entries of `files` that are the bundle `<stem>.clap` (the file of Linux, or the files in the directory of macOS).
fn bundle_part(files: &[String], stem: &str) -> Vec<String> {
    let own = format!("{stem}.clap");
    let inside = format!("{stem}.clap/");
    files.iter().filter(|f| **f == own || f.starts_with(&inside)).cloned().collect()
}

/// The entries of `files` with a path part that ends in `.clap`: no other bundle is made.
fn with_clap_part(files: &[String]) -> Vec<String> {
    files.iter().filter(|f| f.split('/').any(|p| p.ends_with(".clap"))).cloned().collect()
}

fn first_bytes(path: &Path) -> Option<Vec<u8>> {
    std::fs::read(path).ok().map(|b| b.into_iter().take(4).collect())
}

/// The names that the library or the bundle executable exports (macOS: `nm -gU`, a leading `_` is the C name's own; Linux: `nm -D --defined-only` without the symbols of the linker).
fn exported_symbols(exe: &Path) -> BTreeSet<String> {
    let mut nm = Command::new("nm");
    if cfg!(target_os = "macos") {
        nm.arg("-gU");
    } else {
        nm.args(["-D", "--defined-only"]);
    }
    let out = nm.arg(exe).output().expect("nm is needed");
    assert!(out.status.success(), "nm {}: {}", exe.display(), String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|l| l.split_whitespace().last())
        .map(|name| if cfg!(target_os = "macos") { name.strip_prefix('_').unwrap_or(name) } else { name })
        .filter(|name| !(cfg!(target_os = "linux") && LINKER_SYMBOLS.contains(name)))
        .map(str::to_string)
        .collect()
}

/// `plutil -lint` (did it say OK) and the file as JSON (`plutil -convert json`); `None` when there is no file or `plutil` cannot read it.
#[cfg(target_os = "macos")]
fn plist_of(path: &Path) -> Option<(bool, Value)> {
    let lint = Command::new("plutil").arg("-lint").arg(path).output().expect("plutil is needed");
    let json =
        Command::new("plutil").args(["-convert", "json", "-o", "-"]).arg(path).output().expect("plutil is needed");
    let value = serde_json::from_slice(&json.stdout).ok()?;
    Some((lint.status.success(), value))
}

/// One build of the package `fx_unit` (`prefix = "my_lab_"`, stem `my_lab_fx_unit`) for the tests of cases 1 to 3, read once (a C compiler runs once) and kept as plain data.
struct Snapshot {
    stdout: String,
    /// All the files of the output directory, from it, sorted.
    files: Vec<String>,
    report: Value,
    first_bytes: Option<Vec<u8>>,
    symbols: Option<BTreeSet<String>>,
    licence: Option<String>,
    /// macOS: `plutil -lint` said OK, and `Info.plist` as JSON.
    plist: Option<(bool, Value)>,
}

const STEM: &str = "my_lab_fx_unit";

fn shared() -> &'static Snapshot {
    static CELL: OnceLock<Snapshot> = OnceLock::new();
    CELL.get_or_init(|| {
        let m = plugin_manifest(
            "fx_unit",
            "my_lab_",
            &plugin_target("plugin", "", ""),
            &[row("m.gain", "ex.fx-unit", "Fx unit", "effect")],
        );
        let d = package("plugin_bundle_shared", &m, &[("m.onsa", GAIN)]);
        let out = built(&d, "plugin");
        let dir = d.root().join("target/plugin");
        let exe = dir.join(exe_path(STEM));
        #[cfg(target_os = "macos")]
        let plist = plist_of(&dir.join(format!("{STEM}.clap/Contents/Info.plist")));
        #[cfg(not(target_os = "macos"))]
        let plist = None;
        Snapshot {
            stdout: out.stdout,
            files: files_under(&dir),
            report: serde_json::from_str(&read(&d, "plugin", "onsa_build.json")).expect("onsa_build.json is JSON"),
            first_bytes: first_bytes(&exe),
            symbols: exe.is_file().then(|| exported_symbols(&exe)),
            licence: std::fs::read_to_string(dir.join("clap/LICENSE")).ok(),
            plist,
        }
    })
}

// ---- 1. the files of the bundle ---------------------------------------------------------------------------

/// §14.3, §14.2 ("プラグインの束 `<prefix><package>.clap`"), S-1461: the bundle is named from the prefix and the package, and holds the files of the platform and no more (macOS: `Info.plist` and the executable
/// of the stem in `Contents/MacOS`, no other file such as a licence; Linux: the one library), and no other bundle is in the output directory. The executable is a library that a host can load.
#[test]
fn the_bundle_holds_exactly_the_files_of_the_platform() {
    let s = shared();
    assert_eq!(bundle_part(&s.files, STEM), bundle_files(STEM), "all the files: {:?}", s.files);
    assert_eq!(with_clap_part(&s.files), bundle_files(STEM), "a bundle other than {STEM}.clap: {:?}", s.files);
    let magic = s.first_bytes.as_deref().unwrap_or_else(|| panic!("no {}: {:?}", exe_path(STEM), s.files));
    assert_eq!(magic, exe_magic(), "{} is not an executable object of this platform", exe_path(STEM));
}

/// §14.3 ("識別子を `onsa.` と幹の `_` を `-` に替えたものにし…、版を書かない"), S-1461 (2): every field of `Info.plist` of `my_lab_fx_unit` (every `_` of the stem: `onsa.my-lab-fx-unit`), a file that `plutil -lint`
/// accepts, and no field of a version.
#[cfg(target_os = "macos")]
#[test]
fn the_info_plist_has_the_five_fields_and_no_version() {
    let (lint_ok, plist) =
        shared().plist.as_ref().unwrap_or_else(|| panic!("no Info.plist that plutil reads: {:?}", shared().files));
    assert!(lint_ok, "plutil -lint does not say OK: {plist}");
    assert_eq!(str_of(plist, "CFBundleIdentifier"), "onsa.my-lab-fx-unit", "{plist}");
    assert_eq!(str_of(plist, "CFBundleExecutable"), STEM, "{plist}");
    assert_eq!(str_of(plist, "CFBundleName"), STEM, "{plist}");
    assert_eq!(str_of(plist, "CFBundlePackageType"), "BNDL", "{plist}");
    assert_eq!(str_of(plist, "CFBundleInfoDictionaryVersion"), "6.0", "{plist}");
    for version in ["CFBundleVersion", "CFBundleShortVersionString"] {
        assert!(plist.get(version).is_none(), "a field of a version, {version}: {plist}");
    }
}

// ---- 2. the names that the bundle exports -----------------------------------------------------------------

/// §14.3 ("束が外へ出す名前は、形式の入口（CLAP の `clap_entry`）だけで、C の API は束の外から呼べない"), S-1461 (6): of the names that the executable of the bundle defines for the outside, there is one,
/// `clap_entry` (the C API of the package, such as `my_lab_fx_unit_process`, is not among them).
#[test]
fn the_bundle_exports_clap_entry_and_nothing_else() {
    let s = shared();
    let symbols = s.symbols.as_ref().unwrap_or_else(|| panic!("no {}: {:?}", exe_path(STEM), s.files));
    assert_eq!(symbols, &BTreeSet::from(["clap_entry".to_string()]), "the exported names");
}

// ---- 3. the output directory ------------------------------------------------------------------------------

/// §14.3 ("CLAP のヘッダ（MIT）…を埋め込み、使用許諾の文を出力に置く"; "形式ごとの固定の C と、flow ごとに生成する公開しないつなぎ"), §18.2 (the C sources, the headers and the bundle in the output directory, with the
/// licence text of the embedded headers), S-1461 (5, only the output directory), S-168 (`onsa_build.json` is an internal output): the output directory has the C source and the header of the package, the runtime
/// headers, the fixed C and the glue (`onsa__clap.c`, `onsa__plugin.h`, `onsa__glue.h`), the CLAP header and `clap/LICENSE` (the MIT text), and none of the licence in the bundle. `onsa_build.json` says
/// `kind` `clap`, lists the files of the bundle (every file it lists is there), has the keys of every other kind and no `note`. The standard output names the bundle.
#[test]
fn the_output_directory_has_the_sources_the_licence_and_the_report_that_lists_the_bundle() {
    let s = shared();
    for name in [
        "my_lab_fx_unit.c",
        "my_lab_fx_unit.h",
        "onsa.h",
        "onsa__runtime.h",
        "onsa__clap.c",
        "onsa__plugin.h",
        "onsa__glue.h",
        "clap/entry.h",
        "clap/LICENSE",
        "onsa_build.json",
    ] {
        assert!(s.files.iter().any(|f| f == name), "no {name} in the output directory: {:?}", s.files);
    }
    let licence = s.licence.as_deref().expect("clap/LICENSE is read");
    assert!(
        licence.contains("MIT License") && licence.contains("Permission is hereby granted"),
        "clap/LICENSE:\n{licence}"
    );
    assert!(
        !s.files.iter().any(|f| f.contains(".clap/") && f.to_lowercase().contains("licen")),
        "a licence in the bundle: {:?}",
        s.files
    );
    let report = &s.report;
    assert_eq!(str_of(report, "kind"), "clap", "{report}");
    assert!(report["note"].is_null(), "a note: {report}");
    let keys: BTreeSet<&str> = report.as_object().expect("an object").keys().map(String::as_str).collect();
    assert_eq!(
        keys,
        BTreeSet::from(["archive", "cflags", "files", "kind", "note", "out_dir", "platform", "target"]),
        "the keys of onsa_build.json: {report}"
    );
    let listed: Vec<&str> = array_of(report, "files").iter().map(|f| f.as_str().expect("a file is a string")).collect();
    for f in bundle_files(STEM) {
        assert!(listed.contains(&f.as_str()), "the report does not list {f}: {listed:?}");
    }
    let unique: BTreeSet<&&str> = listed.iter().collect();
    assert_eq!(unique.len(), listed.len(), "a file listed twice: {listed:?}");
    for f in &listed {
        assert!(
            s.files.iter().any(|g| g == f),
            "the report lists {f}, which is not in the output directory: {:?}",
            s.files
        );
    }
    assert!(s.stdout.contains(&format!("{STEM}.clap")), "the standard output does not name the bundle:\n{}", s.stdout);
}

// ---- 4. the bundle is made again from nothing -------------------------------------------------------------

/// The files that a first build did not make, and the files it made, spoiled: paths from the output directory.
fn spoiled(stem: &str) -> Vec<String> {
    if cfg!(target_os = "macos") {
        [
            "Contents/_CodeSignature/x",
            "Contents/Resources/y",
            "Contents/z",
            "Contents/Info.plist",
            &format!("Contents/MacOS/{stem}"),
        ]
        .iter()
        .map(|rel| format!("{stem}.clap/{rel}"))
        .collect()
    } else {
        vec![format!("{stem}.clap")]
    }
}

/// §14.3 and §18.2 (the bundle is the product of the build), S-1461: a second build into the same directory makes the same files (the same list in `files` too). What the first left in the bundle (the
/// files of the signature of a macOS bundle, the other files, and the spoiled `Info.plist` and executable, or on Linux the spoiled library) does not stay. The package is the example `voice` of §14.2 with
/// `prefix = "vc_"`: the identifier of a macOS bundle is `onsa.vc-voice` (§14.3).
#[test]
fn a_second_build_makes_the_bundle_again_and_nothing_stays_of_the_first() {
    let m = plugin_manifest(
        "voice",
        "vc_",
        &plugin_target("plugin", "", ""),
        &[row("dsp.voice", "ex.voice", "Voice", "effect")],
    );
    let d = package("plugin_bundle_again", &m, &[("dsp.onsa", VOICE)]);
    built(&d, "plugin");
    let dir = d.root().join("target/plugin");
    let first = files_under(&dir);
    assert_eq!(bundle_part(&first, "vc_voice"), bundle_files("vc_voice"), "first build: {first:?}");
    let listed = |d: &Dir| -> Vec<String> {
        let report: Value =
            serde_json::from_str(&read(d, "plugin", "onsa_build.json")).expect("onsa_build.json is JSON");
        array_of(&report, "files").iter().map(|f| f.as_str().expect("a file is a string").to_string()).collect()
    };
    let first_listed = listed(&d);
    for (i, rel) in spoiled("vc_voice").iter().enumerate() {
        d.write(&format!("target/plugin/{rel}"), &format!("left by the first build {i}"));
    }
    let second = built(&d, "plugin");
    assert!(
        second.stdout.contains("vc_voice.clap"),
        "the standard output does not name the bundle:\n{}",
        second.stdout
    );
    let again = files_under(&dir);
    assert_eq!(again, first, "the second build left other files");
    assert_eq!(listed(&d), first_listed, "the files of onsa_build.json");
    assert_eq!(
        first_bytes(&dir.join(exe_path("vc_voice"))).as_deref(),
        Some(exe_magic()),
        "the executable is not made again"
    );
    #[cfg(target_os = "macos")]
    {
        let (ok, plist) =
            plist_of(&dir.join("vc_voice.clap/Contents/Info.plist")).expect("an Info.plist that plutil reads");
        assert!(ok, "plutil -lint does not say OK: {plist}");
        assert_eq!(str_of(&plist, "CFBundleIdentifier"), "onsa.vc-voice", "{plist}");
        assert_eq!(str_of(&plist, "CFBundleExecutable"), "vc_voice", "{plist}");
        assert!(!dir.join("vc_voice.clap/Contents/_CodeSignature/x").exists(), "the extra file stays");
    }
}

#[test]
fn a_build_replaces_a_dangling_link_and_a_failed_cc_preserves_the_bundle() {
    use std::fs;
    use std::os::unix::fs::{PermissionsExt, symlink};

    let m = plugin_manifest(
        "voice",
        "vc_",
        &plugin_target("plugin", "", ""),
        &[row("dsp.voice", "ex.voice", "Voice", "effect")],
    );
    let d = package("plugin_bundle_cc", &m, &[("dsp.onsa", VOICE)]);
    let dir = d.root().join("target/plugin");
    fs::create_dir_all(&dir).unwrap();
    let bundle = dir.join("vc_voice.clap");
    symlink("missing", &bundle).unwrap();
    built(&d, "plugin");
    assert!(!bundle.is_symlink() && !dir.join("missing").exists());

    let snapshot = || bundle_files("vc_voice").iter().map(|f| fs::read(dir.join(f)).unwrap()).collect::<Vec<_>>();
    let first = snapshot();
    let entries = || fs::read_dir(&dir).unwrap().map(|e| e.unwrap().file_name()).collect::<BTreeSet<_>>();
    let names = entries();
    let tools = Dir::bare("cc");
    for expected in [2, 101] {
        if expected == 101 {
            // Leave a partial output before failing.
            tools.write(
                "cc",
                "#!/bin/sh\necho \"$@\" >&2\nwhile [ \"$1\" != -o ] && [ $# -gt 0 ]; do shift; done\necho partial > \"$2\"\nexit 1\n",
            );
            fs::set_permissions(tools.root().join("cc"), fs::Permissions::from_mode(0o755)).unwrap();
        }
        let out = Command::new(ONSA)
            .current_dir(d.root())
            .args(["build", "--target", "plugin"])
            .env("PATH", tools.root())
            .output()
            .unwrap();
        assert_eq!(code(&out), expected, "{out:?}");
        if expected == 101 {
            let args = String::from_utf8_lossy(&out.stderr);
            assert!(args.contains("-fvisibility=hidden"), "{args}");
            let initial_exec = args.split_whitespace().any(|a| a == "-ftls-model=initial-exec");
            assert_eq!(initial_exec, cfg!(target_os = "linux"), "{args}");
        }
        assert_eq!(entries(), names);
        assert!(snapshot() == first, "cc failure changed the bundle");
    }
}

// ---- 5. the settings of a target ---------------------------------------------------------------------------

/// §15.3 (`provides`, `fp`, `panic` with "reset" the only value that a plugin does not take (S-1468), `memory.bulk`), §14.3: a plugin target with `provides = ["Alloc"]`, one with `fp = "strict-ftz"`, `panic = "trap"`,
/// `panic = "halt"` and `memory.bulk = true` (five targets of one package, whose flow has a table that can panic and a delay line in the bulk area) each builds with exit code 0 and no diagnostic, makes
/// the bundle with the files of the platform and an executable object, and the standard output names it.
#[test]
fn each_of_provides_fp_panic_and_bulk_makes_a_bundle() {
    let targets = [
        ("alloc", "provides = [\"Alloc\"]\n", ""),
        ("ftz", "fp = \"strict-ftz\"\n", ""),
        ("trap", "panic = \"trap\"\n", ""),
        ("halt", "panic = \"halt\"\n", ""),
        ("bulk", "", "\n[targets.bulk.memory]\nbulk = true\n"),
    ];
    let all: String = targets.iter().map(|(name, keys, tables)| plugin_target(name, keys, tables)).collect();
    let m = plugin_manifest("fx_variants", "fv_", &all, &[row("m.boom", "ex.boom", "Boom", "effect")]);
    let d = package("plugin_bundle_variants", &m, &[("m.onsa", BOOM)]);
    let stem = "fv_fx_variants";
    for (name, _, _) in targets {
        let out = built(&d, name);
        let dir = d.root().join("target").join(name);
        let files = files_under(&dir);
        assert_eq!(bundle_part(&files, stem), bundle_files(stem), "target {name}: {files:?}");
        assert_eq!(
            first_bytes(&dir.join(exe_path(stem))).as_deref(),
            Some(exe_magic()),
            "target {name}: the executable"
        );
        assert!(
            out.stdout.contains(&format!("{stem}.clap")),
            "target {name}: the standard output does not name the bundle:\n{}",
            out.stdout
        );
    }
}

// ---- 6. --out ----------------------------------------------------------------------------------------------

/// §18.2 (the output directory; `--out` is the option that gives another one, as in the other commands' tests of `build`), §14.3: `build --out <dir>` makes the bundle in `<dir>`, with `onsa_build.json` and
/// the C files, and not in `target/plugin` of the package.
#[test]
fn out_puts_the_bundle_in_the_directory_given() {
    let m = plugin_manifest(
        "voice",
        "vc_",
        &plugin_target("plugin", "", ""),
        &[row("dsp.voice", "ex.voice", "Voice", "effect")],
    );
    let d = package("plugin_bundle_out", &m, &[("dsp.onsa", VOICE)]);
    let elsewhere = d.path("elsewhere/bundles");
    std::fs::create_dir_all(&elsewhere).unwrap();
    let out = run(d.root(), &["build", "--target", "plugin", "--out", &elsewhere, &d.arg()]);
    assert_eq!(out.code, 0, "build --out: {}{}", out.stdout, out.stderr);
    assert!(!out.stdout.contains("error[") && !out.stderr.contains("error["), "{}{}", out.stdout, out.stderr);
    let dir = Path::new(&elsewhere);
    let files = files_under(dir);
    assert_eq!(bundle_part(&files, "vc_voice"), bundle_files("vc_voice"), "{files:?}");
    for name in ["onsa_build.json", "vc_voice.c", "vc_voice.h", "clap/LICENSE"] {
        assert!(files.iter().any(|f| f == name), "no {name} in the directory of --out: {files:?}");
    }
    assert_eq!(first_bytes(&dir.join(exe_path("vc_voice"))).as_deref(), Some(exe_magic()), "the executable");
    assert!(
        !d.root().join("target/plugin/vc_voice.clap").exists(),
        "a bundle in target/plugin although --out was given"
    );
    assert!(out.stdout.contains("vc_voice.clap"), "the standard output does not name the bundle:\n{}", out.stdout);
}

// ---- 7. what the rows name ---------------------------------------------------------------------------------

/// §14.3 ("全ての `[[plugin]]` を一つの束に入れる"; the C API of every `@export` is generated, §14.2), §15.3 (the `@export` items of the package are written whether or not a row names them): two rows (an effect
/// and an instrument with no input) make one bundle, and the third `@export` flow, with an `@param`, which no row names, does not stop the build. The C API of the package still declares the three flows,
/// and the bundle exports `clap_entry` only.
#[test]
fn two_rows_make_one_bundle_and_an_export_that_no_row_names_does_not_matter() {
    let rows = [row("m.left", "ex.left", "Left", "effect"), row("m.right", "ex.right", "Right", "instrument")];
    let m = plugin_manifest("multi", "mu_", &plugin_target("plugin", "", ""), &rows);
    let d = package("plugin_bundle_rows", &m, &[("m.onsa", MULTI)]);
    built(&d, "plugin");
    let dir = d.root().join("target/plugin");
    let files = files_under(&dir);
    assert_eq!(bundle_part(&files, "mu_multi"), bundle_files("mu_multi"), "{files:?}");
    assert_eq!(with_clap_part(&files), bundle_files("mu_multi"), "a bundle other than mu_multi.clap: {files:?}");
    let header = read(&d, "plugin", "mu_multi.h");
    for declared in ["mu_left_process(", "mu_right_process(", "mu_spare_process(", "mu_spare_params_default("] {
        assert!(header.contains(declared), "mu_multi.h declares {declared}:\n{header}");
    }
    let symbols = exported_symbols(&dir.join(exe_path("mu_multi")));
    assert_eq!(symbols, BTreeSet::from(["clap_entry".to_string()]), "the exported names");
}
