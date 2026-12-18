//! What `onsa build` and `onsa.h` give to a host that is not the machine of the compiler (spec §14.2 table "ONSA_NO_TLS", "onsa_reset_hook"; §15.3 "platform"; §12.4; S-92, R-107, R-618; W10-03 U4/t). By hand from the text.
//! Not written, because the spec does not fix it: where the build shows `ONSA_NO_TLS` (the test reads `cflags` of `onsa_build.json`, which the spec does not describe: a gap), and the words of the C.

use std::process::Command;

use serde_json::Value;

use crate::package_header_files::{SRC_TARGET, built, compiles_in_c99_and_cpp11, manifest, package, read};

const GAIN: &str = "@export\npub flow gain(x: F32 at sample) -> F32 at sample { x * 0.5 }\n";

/// The `cflags` that the build of a `kind = "source"` target for `platform` writes in `onsa_build.json`.
fn cflags(platform: &str) -> Vec<String> {
    let target = format!("\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"{platform}\"\n");
    let d = package("no_tls", &manifest("demo", Some("dm_"), &target), &[("main.onsa", GAIN)]);
    built(&d, "t");
    let report: Value = serde_json::from_str(&read(&d, "t", "onsa_build.json")).expect("onsa_build.json is JSON");
    let flags = report["cflags"].as_array().expect("cflags is an array");
    flags.iter().map(|f| f.as_str().expect("a flag is a string").to_string()).collect()
}

fn defines_no_tls(platform: &str) -> bool {
    cflags(platform).iter().any(|f| f == "-DONSA_NO_TLS" || f.starts_with("-DONSA_NO_TLS="))
}

/// §14.2 table ("ONSA_NO_TLS: onsa build（OS の無いプラットフォーム）"), §15.3 (the words of the triple: `none` is a platform with no OS): `thumbv7em-none-eabihf`.
#[test]
fn the_build_for_an_arm_platform_with_no_os_defines_no_tls() {
    assert!(defines_no_tls("thumbv7em-none-eabihf"));
}

/// The same for `riscv32imac-unknown-none-elf` (S-92: the judgment is the word `none` of the triple, not the architecture).
#[test]
fn the_build_for_a_riscv_platform_with_no_os_defines_no_tls() {
    assert!(defines_no_tls("riscv32imac-unknown-none-elf"));
}

/// §14.2 table, §15.3: the host and the platforms with an OS do not get it.
#[test]
fn the_build_for_a_platform_with_an_os_does_not_define_no_tls() {
    for platform in ["host", "x86_64-unknown-linux-gnu", "i686-unknown-linux-gnu"] {
        assert!(!defines_no_tls(platform), "{platform}");
    }
}

/// §14.2 ("`onsa.h` に入るのは、ホストが使う型と、ホストやファームウェアが用意する関数の宣言だけである"; "公開ヘッダは C99・C++11 から `-pedantic` でも警告なしに取り込める"), table ("`void onsa_reset_hook(void)`
/// ファームウェアが定義する"), S-92: a program that includes `onsa.h` calls `onsa_reset_hook()` before the firmware's definition (so the call needs the declaration), and defines it; C99 and C++11.
#[test]
fn onsa_h_declares_the_reset_hook_that_the_firmware_defines() {
    let d = package("reset_hook", &manifest("demo", Some("dm_"), SRC_TARGET), &[("main.onsa", GAIN)]);
    built(&d, "src");
    let program = "#include \"onsa.h\"\n#include \"dm_demo.h\"\nstatic void reset_now(void) { onsa_reset_hook(); }\n\
                   void onsa_reset_hook(void) { for (;;) { } }\nint main(void) { (void)&reset_now; return 0; }\n";
    compiles_in_c99_and_cpp11(&d, "src", program);
}

/// §14.2: the hook defined after including onsa.h has C linkage in a C++ host.
#[test]
fn a_cpp_reset_hook_links_with_the_generated_c() {
    let target = format!("{SRC_TARGET}panic = \"reset\"\n");
    let source = "@export\npub fn bump(x: U8) -> U8 { x + 1 }\n";
    let d = package("cpp_reset", &manifest("demo", Some("dm_"), &target), &[("main.onsa", source)]);
    built(&d, "src");
    d.write("host.cpp", "#include \"onsa.h\"\nvoid onsa_reset_hook(void) { for (;;) {} }\nint main() { return 0; }\n");
    for (compiler, args, output) in [
        ("clang", &["-std=c11", "-c", "target/src/dm_demo.c"][..], "demo.o"),
        ("clang++", &["-std=c++11", "-Itarget/src", "host.cpp", "demo.o"][..], "host"),
    ] {
        let out = Command::new(compiler).current_dir(d.root()).args(args).args(["-o", output]).output().unwrap();
        assert!(out.status.success(), "{compiler}: {}", String::from_utf8_lossy(&out.stderr));
    }
}

/// R-618, §12.4 ("SIZE / ALIGN はコンパイラが計算し、生成コードに `_Static_assert` で検証を出す"): a flow with a state that holds `@repr(c)` structs with `F64`, `U64` and `I64` fields, built for
/// `platform`, compiles for that platform (`-fsyntax-only`, so the assertions of the size and the alignment hold).
fn compiles_for(platform: &str) {
    let source =
        "@repr(c)\npub struct P { a: U32, b: F64 }\n\n@repr(c)\npub struct Q { a: U8, b: U64, c: I64 }\n\n@repr(c)\npub struct R { a: U8, pair: [F64; 2] }\n\n@export
pub flow f(x: F64 at sample) -> F64 at sample { prev~(P { a: 1, b: x }, P { a: 0, b: 0.0 }).b }\n\n@export
pub flow g(x: I64 at sample) -> I64 at sample { prev~(Q { a: 1, b: 2, c: x }, Q { a: 0, b: 0, c: 0 }).c }\n\n@export
pub flow h(x: F64 at sample) -> F64 at sample { prev~(R { a: 1, pair: [x, x] }, R { a: 0, pair: [0.0, 0.0] }).pair[0] }\n";
    let target = format!("\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"{platform}\"\n");
    let d = package("repr_c_layout", &manifest("rc", Some("rc_"), &target), &[("rc.onsa", source)]);
    built(&d, "t");
    let (dir, c) = (d.path("target/t"), d.path("target/t/rc_rc.c"));
    // The headers of a machine that is not the target: the SDK of macOS has them (the C of the build includes <math.h>).
    let sdk = Command::new("xcrun").arg("--show-sdk-path").output().ok().filter(|o| o.status.success());
    let sdk = sdk.map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string());
    let sys: Vec<String> = sdk.into_iter().flat_map(|s| ["-isystem".to_string(), format!("{s}/usr/include")]).collect();
    let out = Command::new("clang")
        .arg(format!("--target={platform}"))
        .args(&sys)
        .args(["-std=c11", "-fsyntax-only", "-I", &dir, &c])
        .output();
    let out = out.unwrap_or_else(|e| panic!("clang is needed: {e}"));
    assert!(out.status.success(), "clang --target={platform}:\n{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn the_state_asserts_of_a_repr_c_struct_hold_for_x86_64_linux() {
    compiles_for("x86_64-unknown-linux-gnu");
}

#[test]
fn the_state_asserts_of_a_repr_c_struct_hold_for_i686_linux() {
    compiles_for("i686-unknown-linux-gnu");
}

#[test]
fn the_state_asserts_of_a_repr_c_struct_hold_for_armv7_darwin() {
    compiles_for("armv7-apple-darwin");
}
