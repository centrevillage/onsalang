//! The files that `onsa build` writes for a package, and what the build says when the package has nothing to export or several faults at once (spec §14.2 "ヘッダはパッケージに 1 つ",
//! "公開ヘッダ"; §15.3; §18.1; S-52, S-95, S-655, S-838, R-64, R-181, R-556, R-619; W10-02 U1/t). By hand from the text: `voice` with `prefix = "vc_"`, the flow `dsp.voice` and the function `util.version` is
//! the example of §14.2. Not written, because the spec does not fix it: the words of the explanation of a package with no `@export` item and of the `#error` of the version check, the position of a diagnostic,
//! whether E0820 comes beside E0819 in one package. The MSVC host (S-840) cannot be run on this machine.

use std::path::Path;
use std::process::Command;

use crate::test_support;

use test_support::*;

pub const SRC_TARGET: &str = "\n[targets.src]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n";
const LIB_TARGET: &str = "\n[targets.lib]\nkind = \"staticlib\"\nplatform = \"host\"\n";

/// A function and a flow with a sample input in one module.
const TONE_AND_VERSION: &str =
    "@export\npub fn version() -> U32 { 2 }\n\n@export\npub flow tone(x: F32 at sample) -> F32 at sample { x * 0.5 }\n";

pub fn manifest(name: &str, prefix: Option<&str>, targets: &str) -> String {
    let export = prefix.map_or(String::new(), |p| format!("\n[export]\nprefix = \"{p}\"\n"));
    format!("[package]\nname = \"{name}\"\nedition = \"2026\"\n{export}{targets}")
}

pub fn package(tag: &str, manifest: &str, files: &[(&str, &str)]) -> Dir {
    let d = Dir::bare(tag);
    d.write("onsa.toml", manifest);
    files.iter().for_each(|(f, text)| d.write(f, text));
    d
}

/// The package `voice` of §14.2 and §15.3: the flow `dsp.voice` (a block input so that `_params` exists, no sample input) and the function `util.version`.
fn voice(tag: &str, targets: &str) -> Dir {
    let dsp = "@export
pub flow voice(@param(min: 20.0, max: 2000.0, default: 110.0) f0: F32 at block) -> F32 at sample {
  let p = prev~(^p) + f0\n  p\n}\n";
    let util = "@export\npub fn version() -> U32 { 2 }\n";
    package(tag, &manifest("voice", Some("vc_"), targets), &[("dsp.onsa", dsp), ("util.onsa", util)])
}

pub fn build(d: &Dir, target: &str) -> Out {
    run(d.root(), &["build", "--target", target, &d.arg()])
}

/// A build that ends with exit code 0 and reports no diagnostic.
pub fn built(d: &Dir, target: &str) -> Out {
    let out = build(d, target);
    assert_eq!(out.code, 0, "build {target}: {}{}", out.stdout, out.stderr);
    assert!(!out.stdout.contains("error[") && !out.stderr.contains("error["), "{}{}", out.stdout, out.stderr);
    out
}

/// The names of the files in `target/<target>`, sorted.
fn written(d: &Dir, target: &str) -> Vec<String> {
    let dir = d.root().join("target").join(target);
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("no target/{target}: {e}"))
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    names
}

fn with_extension(names: &[String], ext: &str) -> Vec<String> {
    names.iter().filter(|n| Path::new(n).extension().is_some_and(|e| e == ext)).cloned().collect()
}

pub fn read(d: &Dir, target: &str, name: &str) -> String {
    std::fs::read_to_string(d.path(&format!("target/{target}/{name}"))).unwrap_or_else(|e| panic!("no {name}: {e}"))
}

/// Compiles the program `text` (written as `name`) with `compiler`, `std` and `-pedantic -Werror`, the build directory of `target` on the include path, no linking:
/// whether it compiled, and what the compiler said.
pub fn compile(d: &Dir, target: &str, compiler: &str, std: &str, name: &str, text: &str) -> (bool, String) {
    let src = d.file(name, text);
    let include = d.path(&format!("target/{target}"));
    let out = Command::new(compiler)
        .args([std, "-pedantic", "-Werror", "-fsyntax-only", "-I", &include, &src])
        .output()
        .unwrap_or_else(|e| panic!("the C compiler `{compiler}` is needed: {e}"));
    (out.status.success(), String::from_utf8_lossy(&out.stderr).into_owned())
}

pub fn compiles_in_c99_and_cpp11(d: &Dir, target: &str, text: &str) {
    let (ok, said) = compile(d, target, "clang", "-std=c99", "use.c", text);
    assert!(ok, "clang -std=c99 -pedantic:\n{said}");
    let (ok, said) = compile(d, target, "clang++", "-std=c++11", "use.cpp", text);
    assert!(ok, "clang++ -std=c++11 -pedantic:\n{said}");
}

/// Reads the header twice, and calls the functions of the flow and the function of the example package.
const USE_VOICE: &str = "#include \"vc_voice.h\"
#include \"vc_voice.h\"
int main(void) {
  static unsigned char mem[VC_VOICE_SIZE];
  vc_voice_params p;
  float out[4];
  uint32_t v = 0;
  vc_voice_params_default(&p);
  if (vc_voice_init((vc_voice*)mem, 0, 48000.0f) != 0) return 1;
  if (vc_voice_process((vc_voice*)mem, &p, out, 4) != 0) return 2;
  vc_voice_reset((vc_voice*)mem);
  (void)v;
  (void)&vc_version;
  return 0;
}
";

/// §14.2 ("ヘッダはパッケージに 1 つで、名前は `<prefix><package>.h`"; "生成するファイルの名前は `<prefix><package>` を幹にする"; "公開ヘッダ…は、C99 以降と C++11 以降の両方から、`-pedantic` でも警告なしに
/// 取り込める。宣言は `extern "C"` で囲む"), R-64, R-181, S-52: `voice` for a `source` target writes `onsa.h`, `onsa__runtime.h`, `vc_voice.h`, `vc_voice.c` and `onsa_build.json`, no other header or C source.
/// The one header declares the flow and the function, and a C99 and a C++11 program read it twice and call them with no warning. The `staticlib` of the host (§14.2 `lib<prefix><package>.a`, S-95) writes `libvc_voice.a` and no file with the stem `onsa_voice`.
#[test]
fn the_example_package_writes_one_header_and_one_c_source_named_from_the_prefix_and_the_package() {
    let d = voice("header_one", &format!("{SRC_TARGET}{LIB_TARGET}"));
    built(&d, "src");
    built(&d, "lib");
    let lib = written(&d, "lib");
    for name in ["libvc_voice.a", "vc_voice.h", "vc_voice.c"] {
        assert!(lib.iter().any(|n| n == name), "no {name} in target/lib: {lib:?}");
    }
    assert!(!lib.iter().any(|n| n.contains("onsa_voice")), "a file with the stem onsa_voice: {lib:?}");
    let names = written(&d, "src");
    assert!(names.iter().any(|n| n == "onsa_build.json"), "{names:?}");
    assert_eq!(with_extension(&names, "h"), ["onsa.h", "onsa__runtime.h", "vc_voice.h"], "{names:?}");
    assert_eq!(with_extension(&names, "c"), ["vc_voice.c"], "{names:?}");
    let header = read(&d, "src", "vc_voice.h");
    for declared in
        ["vc_voice_init(", "vc_voice_process(", "vc_voice_reset(", "vc_voice_params_default(", "vc_version("]
    {
        assert!(header.contains(declared), "vc_voice.h declares {declared}:\n{header}");
    }
    assert!(header.contains("extern \"C\""), "the declarations are inside extern \"C\":\n{header}");
    compiles_in_c99_and_cpp11(&d, "src", USE_VOICE);
}

/// §14.2 ("0: ok, 1: poisoned か未初期化" of `_process`; "生成したコードは重なりを検査しない…ホストの責務"), S-1408 (the status is 0 or 1; "ホストの決まりは仕様とヘッダのコメントに書く"): `vc_voice.h` has no `2:` of a status (not the end of
/// a longer name or number), and the lines around the declaration of `vc_voice_process` (3 before, 5 after) have a comment with the word `overlap` (any case: the host keeps the buffers apart but in place).
#[test]
fn the_header_comments_have_no_state_2_and_say_that_the_overlap_of_the_buffers_is_the_hosts_duty() {
    let d = voice("header_comments", SRC_TARGET);
    built(&d, "src");
    let header = read(&d, "src", "vc_voice.h");
    let word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '.');
    let state_2 = header.match_indices("2:").any(|(at, _)| !word(header[..at].chars().next_back()));
    assert!(!state_2, "a `2:` in vc_voice.h (the status of `_init` and `_process` is 0 or 1):\n{header}");
    let lines: Vec<&str> = header.lines().collect();
    let at = lines.iter().position(|l| l.contains("vc_voice_process(")).expect("vc_voice.h declares vc_voice_process");
    let near = lines[at.saturating_sub(3)..(at + 6).min(lines.len())].join("\n");
    assert!(
        near.to_lowercase().contains("overlap"),
        "no comment on the overlap of the buffers at vc_voice_process:\n{near}"
    );
}

/// R-556, §14.2: a flow with the name of the package (`gain` in `gain`) beside two functions is one header `gc_gain.h` with the names of both, and the `staticlib` compiles the generated C; a function with
/// the name of the package (`version` in `version`, the C name `vc_version`) beside a flow is the same.
#[test]
fn a_flow_or_a_function_named_like_the_package_shares_the_one_header() {
    let gain = "@export
pub flow gain(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) amount: F32 at block) -> F32 at sample { x * amount }

@export\npub fn picked(i: U32) -> U32 { i + 1 }\n\n@export\npub fn paired(a: U32, b: U32) -> U32 { a + b }\n";
    let d = package("same_name_flow", &manifest("gain", Some("gc_"), LIB_TARGET), &[("main.onsa", gain)]);
    built(&d, "lib");
    let names = written(&d, "lib");
    assert_eq!(with_extension(&names, "h"), ["gc_gain.h", "onsa.h", "onsa__runtime.h"], "{names:?}");
    assert!(names.iter().any(|n| n == "libgc_gain.a"), "no libgc_gain.a in target/lib: {names:?}");
    let header = read(&d, "lib", "gc_gain.h");
    for declared in ["gc_gain_process(", "gc_gain_params_default(", "gc_picked(", "gc_paired("] {
        assert!(header.contains(declared), "gc_gain.h declares {declared}:\n{header}");
    }
    let d = package("same_name_fn", &manifest("version", Some("vc_"), SRC_TARGET), &[("main.onsa", TONE_AND_VERSION)]);
    built(&d, "src");
    let names = written(&d, "src");
    assert_eq!(with_extension(&names, "h"), ["onsa.h", "onsa__runtime.h", "vc_version.h"], "{names:?}");
    let header = read(&d, "src", "vc_version.h");
    assert!(
        header.contains("vc_version(") && header.contains("vc_tone_process("),
        "vc_version.h declares both:\n{header}"
    );
}

/// S-655, §14.2 ("パッケージのヘッダは、二重の取り込みを `#pragma once` で防ぎ、インクルードガードのマクロを置かない"; "`onsa.h` と `onsa__runtime.h` はマクロのインクルードガードのままにする"): the package
/// `voice_` with `prefix = "vc_"` has the header `vc_voice_.h` with `#pragma once` and no macro of a guard (not `VC_VOICE__H`, none of a name that ends in `_H`), `onsa.h` keeps a guard, and a C99 and a
/// C++11 program read `onsa.h`, the header twice and `onsa.h` again with no warning.
#[test]
fn the_package_header_is_pragma_once_with_no_guard_macro_and_is_read_twice() {
    let d = package("pragma_once", &manifest("voice_", Some("vc_"), SRC_TARGET), &[("main.onsa", TONE_AND_VERSION)]);
    built(&d, "src");
    let header = read(&d, "src", "vc_voice_.h");
    assert!(header.lines().any(|l| l.trim() == "#pragma once"), "no #pragma once in vc_voice_.h:\n{header}");
    assert!(!header.contains("VC_VOICE__H"), "the guard of S-655 is in vc_voice_.h:\n{header}");
    for line in header.lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        let guard = matches!(words.as_slice(), ["#ifndef" | "#define", name, ..] if name.ends_with("_H"));
        assert!(!guard, "a guard macro in vc_voice_.h: {line}");
    }
    let onsa_h = read(&d, "src", "onsa.h");
    assert!(onsa_h.lines().any(|l| l.trim_start().starts_with("#ifndef ")), "onsa.h keeps a guard:\n{onsa_h}");
    let twice = "#include \"onsa.h\"\n#include \"vc_voice_.h\"\n#include \"vc_voice_.h\"\n#include \"onsa.h\"\nint main(void) { return 0; }\n";
    compiles_in_c99_and_cpp11(&d, "src", twice);
}

/// §14.2 ("パッケージのヘッダは `onsa.h` を取り込んだ直後に版を確かめて、違えば `#error` で止める。インクルードガードが同じなので一つの C ファイルには一つの `onsa.h` しか読まれず"), R-121: a copy of `onsa.h`
/// of the same version read before the package header compiles (the guard skips the other); a copy of another version stops the compile.
#[test]
fn a_package_header_stops_the_compile_when_onsa_h_has_another_abi_version() {
    let d = voice("abi_version", SRC_TARGET);
    built(&d, "src");
    let onsa_h = read(&d, "src", "onsa.h");
    let other = onsa_h.replace("#define ONSA_ABI_VERSION 1", "#define ONSA_ABI_VERSION 2");
    assert_ne!(other, onsa_h, "onsa.h has the line `#define ONSA_ABI_VERSION 1`:\n{onsa_h}");
    d.file("same/onsa.h", &onsa_h);
    d.file("other/onsa.h", &other);
    let program =
        |copy: &str| format!("#include \"{copy}/onsa.h\"\n#include \"vc_voice.h\"\nint main(void) {{ return 0; }}\n");
    let (ok, said) = compile(&d, "src", "clang", "-std=c99", "same_version.c", &program("same"));
    assert!(ok, "a copy of onsa.h of the same version, read first:\n{said}");
    let (ok, said) = compile(&d, "src", "clang", "-std=c99", "other_version.c", &program("other"));
    assert!(!ok && said.contains("error"), "vc_voice.h read after an onsa.h of the version 2 compiled:\n{said}");
}

/// S-838, §14.2 ("`@export` の項目が無いパッケージの `source`・`staticlib` のビルドは、これらのファイルを書かず、書かないことを知らせて成功で終わる"): with no `@export` item (`pub` is not `@export`) the build
/// ends with exit code 0, says something, and writes `onsa_build.json` and no C source, header, object or archive: `source` with no `[export]`, `source` with a `prefix`, and the `staticlib` of the host.
#[test]
fn a_package_without_export_items_writes_only_the_build_report() {
    let source = "pub fn f() -> I32 { 1 }

pub flow gain(x: F32 at sample) -> F32 at sample { x * 0.5 }
";
    for (tag, prefix, target, targets) in [
        ("no_prefix_source", None, "src", SRC_TARGET),
        ("prefix_source", Some("dm_"), "src", SRC_TARGET),
        ("no_prefix_staticlib", None, "lib", LIB_TARGET),
    ] {
        let d = package(&format!("no_export_{tag}"), &manifest("demo", prefix, targets), &[("main.onsa", source)]);
        let out = built(&d, target);
        assert!(!out.stdout.trim().is_empty() || !out.stderr.trim().is_empty(), "{tag}: the build says nothing");
        let names = written(&d, target);
        assert!(names.iter().any(|n| n == "onsa_build.json"), "{tag}: no onsa_build.json: {names:?}");
        for ext in ["c", "h", "o", "a"] {
            assert_eq!(with_extension(&names, ext), Vec::<String>::new(), "{tag}: a .{ext} file: {names:?}");
        }
    }
}

/// The codes of the diagnostics in the text of a command, sorted, each once.
pub fn codes_of(out: &Out) -> Vec<String> {
    let lines = out.stdout.lines().chain(out.stderr.lines());
    let mut codes: Vec<String> =
        lines.filter_map(|l| Some(l.split_once(": error[")?.1.split_once(']')?.0.to_string())).collect();
    codes.sort();
    codes.dedup();
    codes
}

/// E0610: `version_on_heap` uses `Alloc`. E0820: `line100` has a bulk delay of 100 `F32` (408 bytes with no bulk). E0819: `in_local` holds the state of `line100` as a local (with `memory.bulk = true`).
const NEEDS_ALLOC: &str = "@export
pub flow line100(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 100)
  d
}

@export
pub fn in_local() { var s = line100.init(1.0)
  line100.reset(inout s) }

@export
pub fn version_on_heap() -> U32 uses {Alloc} { 2 }
";

/// The build of `NEEDS_ALLOC` for a target with `provides = []` and the table `memory`.
fn needs_alloc(tag: &str, memory: &str) -> Out {
    let target =
        format!("\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nprovides = []\n{memory}");
    let d = package(tag, &manifest("bad", Some("bd_"), &target), &[("main.onsa", NEEDS_ALLOC)]);
    build(&d, "t")
}

/// §14.2 ("効果行は、そのターゲットの `provides` にある効果しか持てない（E0610）"), §15.3: the one E0610 of a target with `provides = []` and no other fault (exit code 1).
#[test]
fn an_effect_the_target_does_not_provide_is_an_e0610_of_the_build() {
    let out = needs_alloc("e0610_alone", "");
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(codes_of(&out), ["E0610"], "{}{}", out.stdout, out.stderr);
}

/// R-619, §18.1 ("一回の命令で全部を並べる"), §14.2 ("ターゲットで決まる検査（効果行の E0610、容量の E0820、…）は、そのターゲットのビルドで出す"): with a budget under `line100` (E0820), or with
/// `memory.bulk = true` (E0819), the build reports the E0610 as well (exit code 1).
#[test]
fn the_e0610_is_reported_beside_a_fault_of_the_place_of_a_state() {
    for (tag, memory, also) in [
        ("e0820", "\n[targets.t.memory]\nfast_budget = 407\n", "E0820"),
        ("e0819", "\n[targets.t.memory]\nbulk = true\n", "E0819"),
    ] {
        let out = needs_alloc(&format!("e0610_with_{tag}"), memory);
        assert_eq!(out.code, 1, "{tag}: {}{}", out.stdout, out.stderr);
        let codes = codes_of(&out);
        for code in ["E0610", also] {
            assert!(codes.iter().any(|c| c == code), "{tag}: no {code} in {codes:?}:\n{}{}", out.stdout, out.stderr);
        }
    }
}

/// R-623, §14.2, §18.1: the name of the initializer of `xy` is also the
/// name of the exported function. Both target checks survive failed placement.
#[test]
fn export_name_and_effect_errors_are_reported_beside_the_budget_error() {
    let src = format!(
        "{NEEDS_ALLOC}\n@export\npub flow xy(a: F32 at sample) -> F32 at sample {{ a }}\n\n\
         @export\npub fn xy_init() -> U32 {{ 1 }}\n"
    );
    let target = "\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nprovides = []\n\
                  [targets.t.memory]\nfast_budget = 407\n";
    let d = package("export_errors", &manifest("bad", Some("bd_"), target), &[("main.onsa", &src)]);
    let out = build(&d, "t");
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(codes_of(&out), ["E0610", "E0820", "E1011"], "{}{}", out.stdout, out.stderr);
}

/// §14.2 (the wrapper of an exported function returns the status and writes the result to the last `T* out`): `vc_version(&v)` of the example package compiles in C99 and C++11.
#[test]
fn the_function_of_the_example_package_is_called_with_its_out_pointer() {
    let d = voice("header_fn_out", SRC_TARGET);
    built(&d, "src");
    let call = "#include \"vc_voice.h\"\nint main(void) {\n  uint32_t v = 0;\n  return vc_version(&v);\n}\n";
    compiles_in_c99_and_cpp11(&d, "src", call);
}
