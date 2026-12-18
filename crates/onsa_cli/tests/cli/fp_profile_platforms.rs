//! Which `platform` takes `fp = "strict-ftz"` (spec §15.5 "制御レジスタの扱い方を処理系が知るアーキテクチャは、この版では x86 と ARM", "扱い方を処理系が知らないアーキテクチャ）では、strict-ftz はそのターゲットの
//! ビルドで E0200 になる"; §15.3; §18.1; S-105; W10-05 U1/t). By hand from the text. Not written, because the spec does not fix it: a `strict-ftz` target of `lang = "js"` or of a platform that is an E0200 itself.

use crate::package_header_files::{build, built, manifest, package};
use crate::test_support::{Dir, run};

/// Architectures with no register that the compiler knows, and x86 and ARM (a 32-bit x86, a Thumb target and an OS-less one among them).
const NO_REGISTER: [&str; 3] = ["riscv64-unknown-linux-gnu", "powerpc-unknown-linux-gnu", "xtensa-esp32-none-elf"];
const X86_ARM: [&str; 5] = [
    "x86_64-unknown-linux-gnu",
    "i686-unknown-linux-gnu",
    "thumbv7em-none-eabihf",
    "aarch64-unknown-linux-gnu",
    "arm64-apple-darwin",
];

/// The Thumb triples with no FPU (S-1401), where `strict-ftz` is an E0200 (the case `e0200_target_fp_strict_ftz_no_fpu_arm`); `thumbv7em-none-eabihf` is not one.
const NO_FPU_ARM: [&str; 3] = ["thumbv6m-none-eabi", "thumbv7m-none-eabi", "thumbv8m.base-none-eabi"];

/// A package whose target `t` (a C source) has `platform` and `fp` (line 9, the value at column 6, when it is given).
fn package_of(platform: &str, fp: &str) -> Dir {
    let target = format!("\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"{platform}\"\n{fp}");
    package("fp_platform", &manifest("demo", None, &target), &[("m.onsa", "pub fn f() -> I32 { 1 }\n")])
}

/// §15.5, §18.1: `strict-ftz` for an architecture the compiler has no register for is one E0200 at the value of `fp`, in the build of the target only (`check` ends with 0), exit code 2.
#[test]
fn strict_ftz_for_an_architecture_with_no_known_register_is_an_e0200_at_the_value() {
    for p in NO_REGISTER {
        let d = package_of(p, "fp = \"strict-ftz\"\n");
        assert_eq!(run(d.root(), &["check", &d.arg()]).code, 0, "{p}");
        let out = build(&d, "t");
        let all = format!("{}{}", out.stdout, out.stderr);
        let at: Vec<&str> =
            all.lines().filter(|l| l.contains(": error[E0200]")).map(|l| &l[..l.find(": ").unwrap()]).collect();
        assert_eq!((out.code, at), (2, vec!["onsa.toml:9:6"]), "{p}: {all}");
    }
}

/// §15.5: `strict` (written, and the default) has no such limit: every platform above builds.
#[test]
fn strict_is_accepted_for_every_platform() {
    for p in NO_REGISTER {
        built(&package_of(p, "fp = \"strict\"\n"), "t");
    }
    for p in X86_ARM {
        built(&package_of(p, ""), "t");
    }
}

/// §15.5, S-105: `strict-ftz` for x86 and ARM builds the C (exit code 0, no diagnostic).
#[test]
fn strict_ftz_is_accepted_for_x86_and_arm() {
    for p in X86_ARM {
        built(&package_of(p, "fp = \"strict-ftz\"\n"), "t");
    }
}

/// §15.5, S-1401: `strict` (written, and the default) has no such limit: the Thumb triples with no FPU build.
#[test]
fn strict_is_accepted_for_a_thumb_with_no_fpu() {
    for p in NO_FPU_ARM {
        built(&package_of(p, "fp = \"strict\"\n"), "t");
        built(&package_of(p, ""), "t");
    }
}
