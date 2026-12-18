//! The values that the C of a `strict-ftz` target gives, and `strict` for the same code (spec §15.5 the table and the items after it, §3.4, §6.6; S-1399, S-105, S-156; W10-05 U2/t). By hand from the text, never from an output.
//! The host is a C program (`-O2 -Wall -Wextra -pedantic -Werror`) that calls the exported functions in the environment it has (it sets nothing) and prints the bits of the results; the generated C is built for the machine's architecture (AArch64: a tiny
//! result is found before the rounding) and, on an AArch64 Mac, for x86-64 too (Rosetta, as the gate's c-x86: found after the rounding). `m` is the smallest normal number, `u` the gap above 1: `m * 0.5` and `m * (1 - u/2)` are 0 on both; `m(1+u) * (1-u)` and the F64
//! `0x1.ffffffp-127` narrowed (a tie, to the even `m`) are 0 on ARM and `m` on x86. Not written (the spec does not fix it, or of another work): a host's denormal number that goes through an operation matched with the interpreter (S-1400), a transcendental function (S-1347), a machine with no FPU (U3), `onsa test --target` (W10-06).

#![cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]

use std::process::Command;
use std::sync::OnceLock;

use crate::package_header_files::{built, manifest, package};

const SOURCE: &str = "use std.math.{abs, sum}
const TINY: F32 = 1.0e-40
const B: U32 = TINY.to_bits()
@export pub fn mul(a: F32, b: F32) -> F32 { a * b }
@export pub fn mul64(a: F64, b: F64) -> F64 { a * b }
@export pub fn narrow(x: F64) -> F32 { F32.round_from(x) }
@export pub fn rem(a: F32, b: F32) -> F32 { a % b }
@export pub fn same(x: F32) -> F32 { x }
@export pub fn same64(x: F64) -> F64 { x }
@export pub fn neg(x: F32) -> F32 { -x }
@export pub fn magnitude(x: F32) -> F32 { abs(x) }
@export pub fn lit() -> F32 { 1.0e-40 }
@export pub fn lit64() -> F64 { 5.0e-324 }
@export pub fn tiny() -> F32 { TINY }
@export pub fn tiny_bits() -> U32 { TINY.to_bits() }
@export pub fn baked() -> U32 { B }
@export pub fn from_bits(u: U32) -> F32 { F32.from_bits(u) }
@export pub fn from_pos() -> F32 { F32.from_bits(0x000116C2) }
@export pub fn from_neg() -> F32 { F32.from_bits(0x800116C2) }
@export pub fn sum_tiny() -> F32 { sum([TINY]) }
@export pub fn branch(a: F32, b: F32) -> F32 {
  if a < b { a * b } else { b * a * 0.5 }
}
fn half(x: F32) -> F32 { x * 0.5 }
@export pub fn nested(a: F32) -> F32 { half(half(a)) }
fn scale[T: AnyNum](x: T, k: T) -> T { x * k }
@export pub fn generic32(a: F32, k: F32) -> F32 { scale(a, k) }
@export pub fn generic64(a: F64, k: F64) -> F64 { scale(a, k) }
fn apply(f: fn!(F32) -> F32, x: F32) -> F32 { f.(x) }
@export pub fn closure(x: F32, k: F32) -> F32 { apply(fn(y: F32) -> F32 { y * k }, x) }
";

/// One call of the host: the group of the tests that check it, the type of the result ('f' F32, 'd' F64, 'u' U32), the function, its arguments (`F` and `D` make a number from its bits), the bits of the result for `strict`, for `strict-ftz` on ARM
/// and on x86 ("" is the same as ARM). The status is 0 in every row (no panic).
type Row = (&'static str, char, &'static str, &'static str, &'static str, &'static str, &'static str);
#[rustfmt::skip]
const ROWS: &[Row] = &[
    // The results of operations: m * 0.5 and -m * 0.5 (exact, tiny) are +0 and -0; m (1 - u/2) is tiny after the rounding too; m (1 + u) * (1 - u) (and its negative) is the boundary; a normal result and +-0 stay.
    ("ops", 'f', "mul", "F(0x00800000), F(0x3F000000)", "00400000", "00000000", ""),
    ("ops", 'f', "mul", "F(0x80800000), F(0x3F000000)", "80400000", "80000000", ""),
    ("ops", 'f', "mul", "F(0x00800000), F(0x3F7FFFFF)", "00800000", "00000000", ""),
    ("ops", 'f', "mul", "F(0x80800000), F(0x3F7FFFFF)", "80800000", "80000000", ""),
    ("ops", 'f', "mul", "F(0x00800001), F(0x3F7FFFFE)", "00800000", "00000000", "00800000"),
    ("ops", 'f', "mul", "F(0x80800001), F(0x3F7FFFFE)", "80800000", "80000000", "80800000"),
    ("ops", 'f', "mul", "F(0x00000000), F(0x3F000000)", "00000000", "00000000", ""),
    ("ops", 'f', "mul", "F(0x80000000), F(0x3F000000)", "80000000", "80000000", ""),
    ("ops", 'f', "mul", "F(0x40000000), F(0x3FC00000)", "40400000", "40400000", ""),
    // F64: the same with m = 2^-1022, u = 2^-52.
    ("ops", 'd', "mul64", "D(0x0010000000000000ULL), D(0x3FE0000000000000ULL)", "0008000000000000", "0000000000000000", ""),
    ("ops", 'd', "mul64", "D(0x8010000000000000ULL), D(0x3FE0000000000000ULL)", "8008000000000000", "8000000000000000", ""),
    ("ops", 'd', "mul64", "D(0x0010000000000000ULL), D(0x3FEFFFFFFFFFFFFFULL)", "0010000000000000", "0000000000000000", ""),
    ("ops", 'd', "mul64", "D(0x0010000000000001ULL), D(0x3FEFFFFFFFFFFFFEULL)", "0010000000000000", "0000000000000000", "0010000000000000"),
    ("ops", 'd', "mul64", "D(0x8010000000000001ULL), D(0x3FEFFFFFFFFFFFFEULL)", "8010000000000000", "8000000000000000", "8010000000000000"),
    // F32.round_from of an F64: 0x1.ffffffp-127 (and its negative) is the boundary, 2^-127 is tiny, 1.0 stays.
    ("ops", 'f', "narrow", "D(0x380FFFFFF0000000ULL)", "00800000", "00000000", "00800000"),
    ("ops", 'f', "narrow", "D(0xB80FFFFFF0000000ULL)", "80800000", "80000000", "80800000"),
    ("ops", 'f', "narrow", "D(0x3800000000000000ULL)", "00400000", "00000000", ""),
    ("ops", 'f', "narrow", "D(0x3FF0000000000000ULL)", "3f800000", "3f800000", ""),
    // %: 1.5m % m = 0.5m (exact) is tiny and keeps the sign of the left operand; 7 % 4 is 3.
    ("ops", 'f', "rem", "F(0x00C00000), F(0x00800000)", "00400000", "00000000", ""),
    ("ops", 'f', "rem", "F(0x80C00000), F(0x00800000)", "80400000", "80000000", ""),
    ("ops", 'f', "rem", "F(0x40E00000), F(0x40800000)", "40400000", "40400000", ""),
    // The operations as the host's denormal number goes in (DAZ: a signed 0), the C value only.
    ("ops", 'f', "mul", "F(0x00000002), F(0x3F800000)", "00000002", "00000000", ""),
    ("ops", 'f', "mul", "F(0x80000002), F(0x3F800000)", "80000002", "80000000", ""),
    // Combinations: the arm of an if, a result that is read by a second operation, a generic function, a closure.
    ("ops", 'f', "branch", "F(0x00800000), F(0x3F000000)", "00400000", "00000000", ""),
    ("ops", 'f', "branch", "F(0x3F000000), F(0x00800000)", "00200000", "00000000", ""),
    ("ops", 'f', "branch", "F(0x3E800000), F(0x3F000000)", "3e000000", "3e000000", ""),
    ("ops", 'f', "nested", "F(0x01000000)", "00400000", "00000000", ""),
    ("ops", 'f', "nested", "F(0x01800000)", "00800000", "00800000", ""),
    ("ops", 'f', "generic32", "F(0x00800000), F(0x3F000000)", "00400000", "00000000", ""),
    ("ops", 'd', "generic64", "D(0x0010000000000000ULL), D(0x3FE0000000000000ULL)", "0008000000000000", "0000000000000000", ""),
    ("ops", 'f', "closure", "F(0x80800000), F(0x3F000000)", "80400000", "80000000", ""),
    // Only moved, or the bits of the sign: the value is the host's, with the sign changed by -x and abs.
    ("moved", 'f', "same", "F(0x00000002)", "00000002", "00000002", ""),
    ("moved", 'f', "same", "F(0x80000002)", "80000002", "80000002", ""),
    ("moved", 'd', "same64", "D(0x8000000000000002ULL)", "8000000000000002", "8000000000000002", ""),
    ("moved", 'f', "neg", "F(0x00000002)", "80000002", "80000002", ""),
    ("moved", 'f', "neg", "F(0x80000002)", "00000002", "00000002", ""),
    ("moved", 'f', "magnitude", "F(0x80000002)", "00000002", "00000002", ""),
    ("moved", 'f', "magnitude", "F(0x00000002)", "00000002", "00000002", ""),
    // The values that Onsa makes: a literal, a const (1.0e-40 is 0x000116C2; its to_bits() is 0 at run time and 0x000116C2 in a const), from_bits, a sum of one element.
    ("made", 'f', "lit", "", "000116c2", "00000000", ""),
    ("made", 'd', "lit64", "", "0000000000000001", "0000000000000000", ""),
    ("made", 'f', "tiny", "", "000116c2", "00000000", ""),
    ("made", 'u', "tiny_bits", "", "000116c2", "00000000", ""),
    ("made", 'u', "baked", "", "000116c2", "000116c2", ""),
    ("made", 'f', "from_bits", "0x000116C2u", "000116c2", "00000000", ""),
    ("made", 'f', "from_bits", "0x800116C2u", "800116c2", "80000000", ""),
    ("made", 'f', "from_bits", "0x007FFFFFu", "007fffff", "00000000", ""),
    ("made", 'f', "from_bits", "0x00800000u", "00800000", "00800000", ""),
    ("made", 'f', "from_pos", "", "000116c2", "00000000", ""),
    ("made", 'f', "from_neg", "", "800116c2", "80000000", ""),
    ("made", 'f', "sum_tiny", "", "000116c2", "00000000", ""),
];

/// The architectures to test: its name (the column of `ROWS`), the `platform`, the flags of clang.
fn arches() -> Vec<(&'static str, &'static str, &'static [&'static str])> {
    let mut v = vec![(if cfg!(target_arch = "aarch64") { "arm" } else { "x86" }, "host", &[][..])];
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        v.push(("x86", "x86_64-apple-darwin", &["-arch", "x86_64"][..]));
    }
    v
}

/// The host: one line `<status> <bits>` for each row, in order.
fn host_c() -> String {
    let mut c = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n#include \"fv_fv.h\"\n\
static float F(uint32_t b) { float x; memcpy(&x, &b, sizeof x); return x; }\n\
static double D(uint64_t b) { double x; memcpy(&x, &b, sizeof x); return x; }\n\
int main(void) {\n",
    );
    for (_, ty, f, args, ..) in ROWS {
        let (decl, show) = match ty {
            'f' => ("float o = 0; uint32_t b; ", "memcpy(&b, &o, sizeof b); printf(\"%d %08x\\n\", s, (unsigned)b);"),
            'd' => (
                "double o = 0; uint64_t b; ",
                "memcpy(&b, &o, sizeof b); printf(\"%d %016llx\\n\", s, (unsigned long long)b);",
            ),
            _ => ("uint32_t o = 0; ", "printf(\"%d %08x\\n\", s, (unsigned)o);"),
        };
        let sep = if args.is_empty() { "" } else { ", " };
        c += &format!("  {{ {decl}int s = fv_{f}({args}{sep}&o); {show} }}\n");
    }
    c + "  return 0;\n}\n"
}

/// What the host prints for the target with `fp` on the architecture `a` of `arches()` (built and run once).
fn printed(ftz: bool, a: usize) -> &'static [String] {
    static CELLS: [[OnceLock<Vec<String>>; 2]; 2] =
        [[OnceLock::new(), OnceLock::new()], [OnceLock::new(), OnceLock::new()]];
    CELLS[ftz as usize][a].get_or_init(|| {
        let (fp, tag) = if ftz { ("strict-ftz", "f") } else { ("strict", "s") };
        let arches = arches();
        let target = |k: usize| format!("\n[targets.{tag}{k}]\nkind = \"source\"\nlang = \"c\"\nplatform = \"{}\"\nfp = \"{fp}\"\nprovides = []\n", arches[k].1);
        let d = package("fp_values", &manifest("fv", Some("fv_"), &target(a)), &[("main.onsa", SOURCE)]);
        built(&d, &format!("{tag}{a}"));
        let (src, exe, dir) = (d.file("host.c", &host_c()), d.path("host"), d.path(&format!("target/{tag}{a}")));
        let mut cc = Command::new("clang");
        cc.args(["-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-Wall", "-Wextra", "-pedantic", "-Werror"]);
        cc.args(arches[a].2).args(["-I", &dir, &src, &format!("{dir}/fv_fv.c"), "-o", &exe]);
        let made = cc.output().unwrap_or_else(|e| panic!("clang is needed: {e}"));
        assert!(made.status.success(), "clang: {}", String::from_utf8_lossy(&made.stderr));
        let ran = Command::new(&exe).output().expect("run the host program");
        assert_eq!(ran.status.code(), Some(0), "{ran:?}");
        String::from_utf8_lossy(&ran.stdout).lines().map(str::to_string).collect()
    })
}

/// The rows of `group` that the host printed differently from what the spec gives, for `strict-ftz` (`ftz`) or `strict`, on every architecture (one line each).
fn wrong(ftz: bool, group: &str) -> Vec<String> {
    let mut bad = Vec::new();
    for (a, (arch, ..)) in arches().iter().enumerate() {
        let got = printed(ftz, a);
        assert_eq!(got.len(), ROWS.len(), "{arch}: the host printed {got:?}");
        for ((g, _, f, args, strict, arm, x86), line) in ROWS.iter().zip(got) {
            let bits = match (ftz, *arch) {
                (false, _) => strict,
                (true, "arm") => arm,
                (true, _) if x86.is_empty() => arm,
                (true, _) => x86,
            };
            if *g == group && *line != format!("0 {bits}") {
                bad.push(format!("{arch} {f}({args}): got {line}, want 0 {bits}"));
            }
        }
    }
    bad
}

/// §15.5 (strict: "非正規化数あり", the same bits on every architecture), S-1399: `strict` keeps every denormal value of the table, (the same code and table as the `strict-ftz` tests below).
#[test]
fn strict_keeps_the_denormal_values_and_the_boundary_is_the_same_on_every_architecture() {
    for g in ["ops", "moved", "made"] {
        assert_eq!(wrong(false, g), Vec::<String>::new(), "{g}");
    }
}

/// §15.5 (the table: "結果の非正規化数は符号を保った 0"; "演算の入力の非正規化数は、符号を保った 0 として扱う（DAZ）"; "最小の正規化数の境界の結果だけが違いうる（小さすぎるかの判定を丸めの前に行うか後に行うかが、アーキテクチャで違う）"), §3.4 (`%`), S-1399:
/// the F32 and F64 products, `F32.round_from`, `%`, a denormal input, and the forms around them (an arm of an `if`, a result that a second operation reads, a generic function, a closure) give 0 of the sign of the result, and on the boundary 0 (ARM) or `m` (x86).
#[test]
fn strict_ftz_flushes_the_results_and_the_inputs_of_the_operations() {
    assert_eq!(wrong(true, "ops"), Vec::<String>::new());
}

/// §15.5 (the first item after the table: "値を移すだけの道…と符号のビットの操作（-a、abs、to_bits、同じ幅の as）は値を変えない"), S-1399: the denormal number that the host passes, returned as it is, negated, or taken the magnitude of, keeps its bits (with the sign changed by `-x` and `abs`).
#[test]
fn strict_ftz_keeps_the_value_that_is_only_moved_and_the_sign_bit_operations() {
    assert_eq!(wrong(true, "moved"), Vec::<String>::new());
}

/// §15.5 ("Onsa の計算が作る値（演算の結果、リテラル、const、from_bits）は、非正規化数なら符号を保った 0 になる", `const` is evaluated as `strict` and baked: "焼き込むときに非正規化数を符号を保った 0 にする"), §3.4 (`from_bits`), §6.6, S-1399:
/// the literal `1.0e-40` and `5.0e-324`, `TINY` and its `to_bits()` at run time are 0 (`const B = TINY.to_bits()` is 0x000116C2: the const is evaluated as `strict`), `from_bits` of a denormal number is a 0 of the sign of its bits (a normal number stays), `sum([TINY])` is 0.
#[test]
fn strict_ftz_makes_no_denormal_value_from_a_literal_a_const_or_from_bits() {
    assert_eq!(wrong(true, "made"), Vec::<String>::new());
}

/// §15.5, S-157: select the software path on the host, before any export sets FZ.
/// The product m(1+u)(1-u) is just below m, the quotient (2-u)m/2
/// and the narrowing of 0x1.ffffffp-127 are ties. All round to MIN.
#[test]
fn software_f64_flushes_before_rounding() {
    let target = "\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nfp = \"strict-ftz\"\n";
    let d = package("fp_soft", &manifest("fv", Some("fv_"), target), &[("main.onsa", SOURCE)]);
    built(&d, "t");
    let src = d.file(
        "host.c",
        r#"#define ONSA__F64_SOFT 1
#include "fv_fv.c"
int main(void) {
  const double m = 0x1p-1022, tiny = 0x1p-1023;
  for (int s = -1; s <= 1; s += 2) {
    uint64_t z = s < 0 ? UINT64_C(0x8000000000000000) : 0;
    uint32_t z32 = s < 0 ? UINT32_C(0x80000000) : 0;
    uint64_t min = z | UINT64_C(0x0010000000000000);
    if (onsa__bits_f64(ONSA__F64_MUL(s * 0x1.0000000000001p-1022, 0x1.ffffffffffffep-1)) != z) return 1;
    if (onsa__bits_f64(ONSA__F64_MUL(m, s)) != min) return 2;
    if (onsa__bits_f64(ONSA__F64_DIV(0x1.fffffffffffffp-1022, s * 2)) != z) return 3;
    if (onsa__bits_f64(ONSA__F64_DIV(s * 2 * m, 2)) != min) return 4;
    if (onsa__bits_f32(ONSA__D2F(s * 0x1.ffffffp-127)) != z32) return 5;
    if (onsa__bits_f32(ONSA__D2F(s * 0x1p-126)) != (z32 | UINT32_C(0x00800000))) return 6;
    if (onsa__bits_f64(ONSA__F64_ADD(s * 1.5 * m, -s * m)) != z) return 7;
    if (onsa__bits_f64(ONSA__F64_SUB(s * 1.5 * m, s * m)) != z) return 8;
    if (onsa__bits_f64(ONSA__F64_MUL(m, s * 0.5)) != z) return 9;
    if (onsa__bits_f64(ONSA__F64_DIV(s * m, 2)) != z) return 10;
    if (onsa__bits_f64(ONSA__F64_MUL(2, s * tiny)) != z) return 11;
    if (onsa__bits_f64(ONSA__F64_DIV(s * tiny, 0.5)) != z) return 12;
    if (onsa__bits_f64(ONSA__F64_ADD(s * tiny, s * m)) != min) return 13;
    if (onsa__bits_f64(ONSA__F64_SUB(s * m, s * tiny)) != min) return 14;
    if (onsa__bits_f64(ONSA__F2D(s * 0x1p-127f)) != z) return 15;
    if (onsa__bits_f64(ONSA__F64_INPUT(s * tiny)) != z) return 16;
  }
  return 0;
}
"#,
    );
    let exe = d.path("host");
    let made = Command::new("clang")
        .args(["-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-Wall", "-Wextra", "-pedantic", "-Werror"])
        .args(["-I", &d.path("target/t"), &src, "-o", &exe, "-lm"])
        .output()
        .expect("compile the software F64 test");
    assert!(made.status.success(), "clang: {}", String::from_utf8_lossy(&made.stderr));
    let ran = Command::new(exe).output().expect("run the software F64 test");
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
}
