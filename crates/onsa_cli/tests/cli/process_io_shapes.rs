//! The arguments of the exported `process` and the types `<p>_in` / `<p>_out` (W10-03 U1/t; spec §14.2 "`process` の入出力の引数", the table of the names; §11.6 the rule of the numbers, the names of the
//! arguments; §11.7 `@param` is no saturation; S-30, S-87, S-197, S-204, S-1111, S-1391, R-15, R-21, R-144). By hand from the text: the host is written in the form of §14.2
//! (`vc_swap_process(s, &(vc_swap_in){ inl, inr }, &(vc_swap_out){ outl, outr }, frames)`), one C program for all the shapes. The values are derived by hand (the flows are element-wise sums and products of small
//! integers, exact in `F32`). The program installs a handler of the signals of a crash that exits with 99 (the machine shows a crash report for a signal). Not written, because the spec does not fix it or
//! it is of another work: the `const` of the pointers to `In` and `Out` and whether `params` is copied (S-1393), the tables and `_param_index` (U2), the wrapper of an exported fn (U3), the events (W10-07).

use std::process::Command;

use crate::package_header_files::{built, compile, compiles_in_c99_and_cpp11, manifest, package, read};
use crate::test_support::Dir;

/// The names that the generated C of the old forms took for itself or for the state (spec §11.6: "`s`, `params`, `events`, `input`, `output`"), as names of sample, block and output fields.
const NAMES: [&str; 8] = ["s", "params", "p", "q", "frames", "out", "input", "output"];

const TARGET: &str = "\n[targets.src]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\npanic = \"poison\"\n";

/// The shapes of the arguments, the order of the fields, the names of the flow itself (`sh_nm1` for the flow `nm1`), a block stage that panics (`10 / k`), and the `@param` that is no saturation.
const SHAPES: &str = r##"pub struct Stereo { l: F32, r: F32 }
pub struct Mid { sum: F32, diff: F32 }
pub struct One { v: F32 }
pub struct Quad { a: [F32; 2], b: F32 }
pub struct Ord3 { z: F32, a: F32, m: F32 }
pub struct Pair[T] { a: T, priv b: T }
pub struct Named { s: F32, params: F32, p: F32, q: F32, frames: F32, out: F32, input: F32, output: F32 }
pub struct NmOut { sh_nm4: F32 }
@export pub flow swap(l: F32 at sample, r: F32 at sample) -> Stereo at sample { Stereo { l: r, r: l } }
@export pub flow five() -> F32 at sample { 5.0 }
@export pub flow gain(x: F32 at sample) -> F32 at sample { x * 0.5 }
@export pub flow sum2(x: [F32; 2] at sample) -> F32 at sample { x[0] + x[1] }
@export pub flow dup2(x: [F32; 2] at sample) -> [F32; 2] at sample { [x[0] * 2.0, x[1] * 3.0] }
@export pub flow ms(a: F32 at sample, b: F32 at sample) -> Mid at sample { Mid { sum: a + b, diff: a - b } }
@export pub flow one(x: F32 at sample) -> One at sample { One { v: x + 1.0 } }
@export pub flow pl(a: [F32; 2] at sample, b: F32 at sample) -> Quad at sample { Quad { a: [a[0] + b, a[1] + b], b: b } }
@export pub flow ord(z: F32 at sample, a: F32 at sample, m: F32 at sample) -> Ord3 at sample { Ord3 { z: z + 1000.0, a: a + 2000.0, m: m + 3000.0 } }
@export pub flow gpf(x: F32 at sample) -> Pair[F32] at sample { Pair { a: x, b: x + 1.0 } }
@export pub flow gpi(x: I32 at sample) -> Pair[I32] at sample { Pair { a: x, b: x + 1 } }
@export pub flow nin(s: F32 at sample, params: F32 at sample, p: F32 at sample, q: F32 at sample, frames: F32 at sample, out: F32 at sample, input: F32 at sample, output: F32 at sample) -> F32 at sample {
  s + params * 2.0 + p * 4.0 + q * 8.0 + frames * 16.0 + out * 32.0 + input * 64.0 + output * 128.0
}
@export pub flow nout(x: F32 at sample) -> Named at sample { Named { s: x, params: x + 1.0, p: x + 2.0, q: x + 3.0, frames: x + 4.0, out: x + 5.0, input: x + 6.0, output: x + 7.0 } }
@export pub flow nblk(x: F32 at sample, @param(min: 0.0, max: 100.0, default: 0.0) s: F32 at block, @param(min: 0.0, max: 100.0, default: 0.0) params: F32 at block,
  @param(min: 0.0, max: 100.0, default: 0.0) p: F32 at block, @param(min: 0.0, max: 100.0, default: 0.0) q: F32 at block, @param(min: 0.0, max: 100.0, default: 0.0) frames: F32 at block,
  @param(min: 0.0, max: 100.0, default: 0.0) out: F32 at block, @param(min: 0.0, max: 100.0, default: 0.0) input: F32 at block, @param(min: 0.0, max: 100.0, default: 0.0) output: F32 at block) -> F32 at sample {
  x + s + params * 2.0 + p * 4.0 + q * 8.0 + frames * 16.0 + out * 32.0 + input * 64.0 + output * 128.0
}
@export pub flow nm1(sh_nm1: F32 at sample) -> F32 at sample { sh_nm1 * 2.0 }
@export pub flow nm2(sh_nm2: F32 at sample, b: F32 at sample) -> F32 at sample { sh_nm2 - b }
@export pub flow nm3(x: F32 at sample, @param(min: 0.0, max: 100.0, default: 1.0) sh_nm3: F32 at block) -> F32 at sample { x * sh_nm3 }
@export pub flow nm4(x: F32 at sample) -> NmOut at sample { NmOut { sh_nm4: x + 1.0 } }
@export pub flow zf1(x: F32 at sample, @param(min: 0, max: 100, default: 5) k: U32 at block) -> F32 at sample { let d = 10 / k
  x * F32.round_from(d) }
@export pub flow zf2(a: F32 at sample, b: F32 at sample, @param(min: 0, max: 100, default: 5) k: U32 at block) -> Stereo at sample { let d = 10 / k
  Stereo { l: a * F32.round_from(d), r: b } }
@export pub flow clampf(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) k: F32 at block) -> F32 at sample { x * k }
@export pub flow clampi(x: F32 at sample, @param(min: 0, max: 4, default: 1) q: I32 at block) -> F32 at sample { x * F32.round_from(q) }
"##;

/// A flow whose only sample input has the name `@n@`, with no block input and with one.
const NAMED: &str = r##"@export pub flow no_@n@(@n@: F32 at sample) -> F32 at sample { @n@ * 2.0 }
@export pub flow bk_@n@(@n@: F32 at sample, @param(min: 0.0, max: 100.0, default: 1.0) g: F32 at block) -> F32 at sample { @n@ * g }
"##;

fn shape_package(tag: &str) -> Dir {
    let source = NAMES.iter().fold(SHAPES.to_string(), |text, n| text + &NAMED.replace("@n@", n));
    let d = package(tag, &manifest("shape", Some("sh_"), TARGET), &[("main.onsa", source.as_str())]);
    built(&d, "src");
    d
}

/// Whether `name` is in `text` as a whole word (`sh_gain_init` is no `sh_gain_in`).
fn has_word(text: &str, name: &str) -> bool {
    let word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
    text.match_indices(name)
        .any(|(at, _)| !word(text[..at].chars().next_back()) && !word(text[at + name.len()..].chars().next()))
}

/// §14.2 (the table: "`<p>_in` は `sample` の入力が 2 つ以上のとき、`<p>_out` は `sample` の出力が struct のとき"; "`<p>_in` / `<p>_out` へのポインタで、その欄は `Span` ならポインタ、`[Span[T]; N]` なら N 個の
/// ポインタの配列"), S-1391, S-1111: `<p>_in` is declared for the flows of 2 or more inputs and for no other (not for a single `[F32; 2]` input), `<p>_out` for the flows of a struct output, also of one field and a concrete
/// generic struct, and for no other (not for a single `[F32; 2]` output). A C99 and C++11 program with the fields (`pin.a[0] = ..`, the I32 fields) and the calls of every shape compiles with `-pedantic`; the forms
/// that are not in the signature do not compile as C99: the old flat call of the pointers, the pointer to the `Out` struct for a single `[F32; 2]` output, a plain pointer for `In`, an `F32` pointer for an I32 field.
#[test]
fn in_and_out_types_are_declared_for_the_signature_that_asks_for_them_and_the_calls_compile() {
    let d = shape_package("io_forms");
    let header = read(&d, "src", "sh_shape.h");
    let with_in = ["swap", "ms", "pl", "ord", "nin", "nm2", "zf2"];
    let with_out = ["swap", "ms", "one", "pl", "ord", "gpf", "gpi", "nout", "nm4", "zf2"];
    let others = ["five", "gain", "sum2", "dup2", "nblk", "nm1", "nm3", "zf1", "clampf", "clampi"];
    let named: Vec<String> = NAMES.iter().flat_map(|n| [format!("no_{n}"), format!("bk_{n}")]).collect();
    let flows = with_in.iter().chain(&with_out).chain(&others).copied().chain(named.iter().map(String::as_str));
    for flow in flows {
        for (suffix, expected) in [("in", with_in.contains(&flow)), ("out", with_out.contains(&flow))] {
            let name = format!("sh_{flow}_{suffix}");
            assert_eq!(
                has_word(&header, &name),
                expected,
                "{name} {} declared in sh_shape.h",
                if expected { "must be" } else { "must not be" }
            );
        }
    }
    compiles_in_c99_and_cpp11(&d, "src", FORMS);
    for (what, from, to) in [
        (
            "the old flat call of the pointers",
            "sh_swap_process((sh_swap*)mem, &si, &so, 2)",
            "sh_swap_process((sh_swap*)mem, a, b, o, p, 2)",
        ),
        ("a plain pointer for In", "sh_swap_process((sh_swap*)mem, &si,", "sh_swap_process((sh_swap*)mem, a,"),
        (
            "the Out struct for a single [Span; 2] output",
            "sh_dup2_process((sh_dup2*)mem, ch, oc, 2)",
            "sh_dup2_process((sh_dup2*)mem, ch, &so, 2)",
        ),
        ("an F32 pointer for an I32 field", "go.a = ia;", "go.a = o;"),
    ] {
        assert!(FORMS.contains(from), "no `{from}` in the program");
        let (ok, _) = compile(&d, "src", "clang", "-std=c99", "bad.c", &FORMS.replace(from, to));
        assert!(!ok, "{what} compiled with clang -std=c99");
    }
}

/// The calls of the shapes with the fields set one by one (C99 and C++11 have no compound literal in C++).
const FORMS: &str = r##"#include <stdint.h>
#include "sh_shape.h"
/* A planar field is an array of exactly N pointers (S-1391). */
typedef char pl_in_a_is_2[sizeof(((sh_pl_in*)0)->a) == 2 * sizeof(const float*) ? 1 : -1];
typedef char pl_out_a_is_2[sizeof(((sh_pl_out*)0)->a) == 2 * sizeof(float*) ? 1 : -1];
int main(void) {
  static unsigned char mem[256];
  float a[2] = {1, 2}, b[2] = {3, 4}, o[2], p[2];
  int32_t ia[2] = {1, 2}, ib[2];
  const float* ch[2] = { a, b };
  float* oc[2] = { o, p };
  sh_swap_in si; sh_swap_out so; sh_pl_in pi; sh_pl_out po; sh_gpi_out go;
  si.l = a; si.r = b; so.l = o; so.r = p;
  pi.a[0] = a; pi.a[1] = b; pi.b = a; po.a[0] = o; po.a[1] = p; po.b = o;
  go.a = ia; go.b = ib;
  if (sh_swap_process((sh_swap*)mem, &si, &so, 2) != 0) return 1;
  if (sh_pl_process((sh_pl*)mem, &pi, &po, 2) != 0) return 2;
  if (sh_sum2_process((sh_sum2*)mem, ch, o, 2) != 0) return 3;
  if (sh_dup2_process((sh_dup2*)mem, ch, oc, 2) != 0) return 4;
  if (sh_five_process((sh_five*)mem, o, 2) != 0) return 5;
  if (sh_gpi_process((sh_gpi*)mem, ia, &go, 2) != 0) return 6;
  return 0;
}
"##;

/// Compiles `text` as C11 with the C source of the package, runs it and gives what it printed (its exit code is 0; 99 is a crash, 100 an `init` that failed).
fn run_c(d: &Dir, text: &str) -> String {
    let (src, exe, include) = (d.file("run.c", text), d.path("run"), d.path("target/src"));
    let args = ["-std=c11", "-O1", "-I", &include, &src, &format!("{include}/sh_shape.c"), "-o", &exe];
    let cc = Command::new("clang").args(args).output().unwrap_or_else(|e| panic!("`clang` is needed: {e}"));
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the program");
    assert_eq!(ran.status.code(), Some(0), "{ran:?}\n{}", String::from_utf8_lossy(&ran.stdout));
    String::from_utf8_lossy(&ran.stdout).trim_end().to_string()
}

/// The start of the program: the handlers of the crash signals, the printing of the values, and `NEW` (a state of the flow `T`, whose size macro is `TU`, in static memory, with no bulk region).
const HOST_HEAD: &str = r##"#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>
#include "sh_shape.h"
static void crashed(int sig) { (void)sig; _exit(99); }
static void pr(const char* tag, const float* v, int n) { printf("%s:", tag); for (int i = 0; i < n; i++) printf(" %g", (double)v[i]); printf("\n"); }
static void res(const char* tag, int rc, const float* v, int n) { printf("%s rc=%d:", tag, rc); for (int i = 0; i < n; i++) printf(" %g", (double)v[i]); printf("\n"); }
#define NEW(v, T, TU) static union { double al; unsigned char b[SH_##TU##_SIZE]; } v##_mem; sh_##T* v = (sh_##T*)v##_mem.b; if (sh_##T##_init(v, 0, 48000.0f) != 0) return 100
int main(void) {
  signal(SIGSEGV, crashed); signal(SIGBUS, crashed); signal(SIGILL, crashed); signal(SIGTRAP, crashed); signal(SIGABRT, crashed); signal(SIGFPE, crashed);
"##;

/// The shapes (4), the generic struct (5), the order of the fields (9), the names of the flow itself (3) and the inputs named like the old arguments (2).
const HOST_SHAPES: &str = r##"  { NEW(st, swap, SWAP); float il[2] = {1, 2}, ir[2] = {3, 4}, ol[2] = {9, 9}, orr[2] = {9, 9};
    int rc = sh_swap_process(st, &(sh_swap_in){ il, ir }, &(sh_swap_out){ ol, orr }, 2); res("swap.l", rc, ol, 2); pr("swap.r", orr, 2); }
  { NEW(st, five, FIVE); float o[3] = {0, 0, 0}; int rc = sh_five_process(st, o, 3); res("five", rc, o, 3); }
  { NEW(st, gain, GAIN); float i[3] = {2, 4, 6}, o[3]; int rc = sh_gain_process(st, i, o, 3); res("gain", rc, o, 3); }
  { NEW(st, sum2, SUM2); float a[2] = {1, 2}, b[2] = {10, 20}, o[2]; const float* ch[2] = { a, b };
    int rc = sh_sum2_process(st, ch, o, 2); res("sum2", rc, o, 2); }
  { NEW(st, dup2, DUP2); float a[2] = {1, 2}, b[2] = {10, 20}, oa[2], ob[2]; const float* ch[2] = { a, b }; float* oc[2] = { oa, ob };
    int rc = sh_dup2_process(st, ch, oc, 2); res("dup2.0", rc, oa, 2); pr("dup2.1", ob, 2); }
  { NEW(st, one, ONE); float x[2] = {1, 2}, v[2]; int rc = sh_one_process(st, x, &(sh_one_out){ v }, 2); res("one.v", rc, v, 2); }
  { NEW(st, pl, PL); float a0[2] = {1, 2}, a1[2] = {3, 4}, b[2] = {10, 20}, o0[2], o1[2], ob[2]; sh_pl_in pin = { { a0, a1 }, b };
    int rc = sh_pl_process(st, &pin, &(sh_pl_out){ { o0, o1 }, ob }, 2); res("pl.a0", rc, o0, 2); pr("pl.a1", o1, 2); pr("pl.b", ob, 2); }
  { NEW(st, gpf, GPF); float x[2] = {1.5f, 2.5f}, a[2], b[2]; int rc = sh_gpf_process(st, x, &(sh_gpf_out){ a, b }, 2); res("gpf.a", rc, a, 2); pr("gpf.b", b, 2); }
  { NEW(st, gpi, GPI); int32_t x[2] = {10, 20}, a[2], b[2]; int rc = sh_gpi_process(st, x, &(sh_gpi_out){ a, b }, 2);
    printf("gpi rc=%d: %d %d | %d %d\n", rc, (int)a[0], (int)a[1], (int)b[0], (int)b[1]); }
  { NEW(st, ord, ORD); float z[2] = {1, 2}, a[2] = {10, 20}, m[2] = {100, 200}, oz[2], oa[2], om[2], oz2[2], oa2[2], om2[2];
    int rc = sh_ord_process(st, &(sh_ord_in){ z, a, m }, &(sh_ord_out){ oz, oa, om }, 2); res("ord.z", rc, oz, 2); pr("ord.a", oa, 2); pr("ord.m", om, 2);
    rc = sh_ord_process(st, &(sh_ord_in){ .m = m, .z = z, .a = a }, &(sh_ord_out){ .m = om2, .a = oa2, .z = oz2 }, 2);
    res("ord by name .z", rc, oz2, 2); pr("ord by name .a", oa2, 2); pr("ord by name .m", om2, 2); }
  { NEW(st, nm1, NM1); float i[2] = {1, 2}, o[2]; int rc = sh_nm1_process(st, i, o, 2); res("nm1", rc, o, 2); }
  { NEW(st, nm2, NM2); float a[2] = {5, 6}, b[2] = {1, 2}, o[2]; int rc = sh_nm2_process(st, &(sh_nm2_in){ a, b }, o, 2); res("nm2", rc, o, 2);
    rc = sh_nm2_process(st, &(sh_nm2_in){ .b = b, .sh_nm2 = a }, o, 2); res("nm2 by name", rc, o, 2); }
  { NEW(st, nm3, NM3); sh_nm3_params p; float i[2] = {1, 2}, o[2]; p.sh_nm3 = 3.0f; int rc = sh_nm3_process(st, &p, i, o, 2); res("nm3", rc, o, 2); }
  { NEW(st, nm4, NM4); float i[2] = {1, 2}, o[2]; int rc = sh_nm4_process(st, i, &(sh_nm4_out){ .sh_nm4 = o }, 2); res("nm4", rc, o, 2); }
  { NEW(st, nin, NIN); float v[8][2], o[2]; for (int k = 0; k < 8; k++) { v[k][0] = (float)(k + 1); v[k][1] = (float)(k + 2); }
    int rc = sh_nin_process(st, &(sh_nin_in){ v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7] }, o, 2); res("nin", rc, o, 2); }
  { NEW(st, nout, NOUT); const char* const tags[8] = { @tags@ }; float x[2] = {10, 20}, o[8][2];
    int rc = sh_nout_process(st, x, &(sh_nout_out){ @fields@ }, 2); printf("nout rc=%d\n", rc); for (int k = 0; k < 8; k++) pr(tags[k], o[k], 2); }
  { NEW(st, nblk, NBLK); sh_nblk_params bp = { @values@ }; float x[2] = {0, 1}, o[2]; int rc = sh_nblk_process(st, &bp, x, o, 2); res("nblk", rc, o, 2); }
"##;

/// The same for each name of `NAMES`: a flow with no block input and one with a block input `g`, and a sample input with the name (the value `k`, `k + 1`).
const HOST_NAMED: &str = r##"  { NEW(st, no_@n@, NO_@N@); float i[2] = {@k@, @k1@}, o[2]; int rc = sh_no_@n@_process(st, i, o, 2); res("no_@n@", rc, o, 2); }
  { NEW(st, bk_@n@, BK_@N@); sh_bk_@n@_params bp; float i[2] = {@k@, @k1@}, o[2]; bp.g = 3.0f; int rc = sh_bk_@n@_process(st, &bp, i, o, 2); res("bk_@n@", rc, o, 2); }
"##;

/// A call of 0 frames (6), the in-place calls and the overlaps (7), and `@param` that is no saturation (8).
const HOST_CALLS: &str = r##"  { NEW(st, swap, SWAP); printf("swap frames=0 rc=%d\n", sh_swap_process(st, NULL, NULL, 0)); }
  { NEW(st, gain, GAIN); printf("gain frames=0 rc=%d\n", sh_gain_process(st, NULL, NULL, 0)); }
  { NEW(st, five, FIVE); printf("five frames=0 rc=%d\n", sh_five_process(st, NULL, 0)); }
  { NEW(st, zf1, ZF1); NEW(bad, zf1, ZF1); sh_zf1_params p; float i[2] = {1, 2}, o[2]; p.k = 5;
    printf("zf1 k=5 frames=0 rc=%d\n", sh_zf1_process(st, &p, NULL, NULL, 0)); int rc = sh_zf1_process(st, &p, i, o, 2); res("zf1 k=5 frames=2", rc, o, 2);
    p.k = 0; printf("zf1 k=0 frames=0 rc=%d\n", sh_zf1_process(bad, &p, NULL, NULL, 0)); }
  { NEW(st, zf2, ZF2); NEW(bad, zf2, ZF2); sh_zf2_params p; float a[2] = {1, 2}, b[2] = {3, 4}, ol[2], orr[2]; p.k = 5;
    printf("zf2 k=5 frames=0 rc=%d\n", sh_zf2_process(st, &p, NULL, NULL, 0));
    int rc = sh_zf2_process(st, &p, &(sh_zf2_in){ a, b }, &(sh_zf2_out){ ol, orr }, 2); res("zf2.l", rc, ol, 2); pr("zf2.r", orr, 2);
    p.k = 0; printf("zf2 k=0 frames=0 rc=%d\n", sh_zf2_process(bad, &p, NULL, NULL, 0)); }
  { NEW(st, ms, MS); float a[3] = {1, 2, 3}, b[3] = {10, 20, 30}, x[3] = {1, 2, 3}, y[3] = {10, 20, 30}, sum[3], diff[3];
    int rc = sh_ms_process(st, &(sh_ms_in){ a, b }, &(sh_ms_out){ a, b }, 3); res("ms in place sum", rc, a, 3); pr("ms in place diff", b, 3);
    rc = sh_ms_process(st, &(sh_ms_in){ x, y }, &(sh_ms_out){ sum, diff }, 3); res("ms separate sum", rc, sum, 3); pr("ms separate diff", diff, 3);
    float buf[8] = {1, 2, 3, 4, 5, 6, 7, 8}, o2[3] = {9, 9, 9}, o3[3] = {9, 9, 9};
    rc = sh_ms_process(st, &(sh_ms_in){ buf, buf + 4 }, &(sh_ms_out){ buf + 1, o2 }, 3); res("ms partial overlap sum", rc, buf + 1, 3); pr("ms partial overlap diff", o2, 3);
    rc = sh_ms_process(st, &(sh_ms_in){ x, y }, &(sh_ms_out){ o3, o3 }, 3); res("ms outputs at one pointer", rc, o3, 3);
    rc = sh_ms_process(st, &(sh_ms_in){ x, y }, &(sh_ms_out){ sum, diff }, 3); res("ms after the errors", rc, sum, 3); }
  { NEW(st, dup2, DUP2); float a[3] = {1, 2, 3}, b[3] = {4, 5, 6}; const float* ich[2] = { a, b }; float* och[2] = { a, b };
    int rc = sh_dup2_process(st, ich, och, 3); res("dup2 in place 0", rc, a, 3); pr("dup2 in place 1", b, 3); }
  { NEW(st, clampf, CLAMPF); sh_clampf_params p; float i[2] = {1, 2}, o[2]; p.k = 5.0f; int rc = sh_clampf_process(st, &p, i, o, 2); res("clampf 5.0", rc, o, 2);
    p.k = -2.0f; rc = sh_clampf_process(st, &p, i, o, 2); res("clampf -2.0", rc, o, 2); }
  { NEW(st, clampi, CLAMPI); sh_clampi_params p; float i[2] = {1, 2}, o[2]; p.q = 100; int rc = sh_clampi_process(st, &p, i, o, 2); res("clampi 100", rc, o, 2);
    p.q = -3; rc = sh_clampi_process(st, &p, i, o, 2); res("clampi -3", rc, o, 2); }
  return 0;
}
"##;

fn host_program() -> String {
    let join = |f: &dyn Fn(usize, &str) -> String| {
        NAMES.iter().enumerate().map(|(k, n)| f(k, n)).collect::<Vec<_>>().join(", ")
    };
    let shapes = HOST_SHAPES
        .replace("@tags@", &join(&|_, n| format!("\"nout.{n}\"")))
        .replace("@fields@", &join(&|k, _| format!("o[{k}]")))
        .replace("@values@", &join(&|k, n| format!(".{n} = {}", k + 1)));
    let named: String = NAMES
        .iter()
        .enumerate()
        .map(|(k, n)| {
            let (k, k1) = ((k + 1).to_string(), (k + 2).to_string());
            HOST_NAMED.replace("@n@", n).replace("@N@", &n.to_uppercase()).replace("@k@", &k).replace("@k1@", &k1)
        })
        .collect();
    format!("{HOST_HEAD}{shapes}{named}{HOST_CALLS}")
}

/// What the program prints, by hand: the shapes (the values of the arrays named in the program), the names, the calls.
fn expected() -> String {
    let shapes = "swap.l rc=0: 3 4\nswap.r: 1 2\nfive rc=0: 5 5 5\ngain rc=0: 1 2 3\nsum2 rc=0: 11 22\ndup2.0 rc=0: 2 4\ndup2.1: 30 60\none.v rc=0: 2 3
pl.a0 rc=0: 11 22\npl.a1: 13 24\npl.b: 10 20\ngpf.a rc=0: 1.5 2.5\ngpf.b: 2.5 3.5\ngpi rc=0: 10 20 | 11 21
ord.z rc=0: 1001 1002\nord.a: 2010 2020\nord.m: 3100 3200\nord by name .z rc=0: 1001 1002\nord by name .a: 2010 2020\nord by name .m: 3100 3200
nm1 rc=0: 2 4\nnm2 rc=0: 4 4\nnm2 by name rc=0: 4 4\nnm3 rc=0: 3 6\nnm4 rc=0: 2 3\nnin rc=0: 1793 2048\nnout rc=0";
    let nout = NAMES.iter().enumerate().map(|(k, n)| format!("\nnout.{n}: {} {}", 10 + k, 20 + k)).collect::<String>();
    let named = NAMES.iter().enumerate().map(|(k, n)| {
        format!("\nno_{n} rc=0: {} {}\nbk_{n} rc=0: {} {}", 2 * (k + 1), 2 * (k + 1) + 2, 3 * (k + 1), 3 * (k + 1) + 3)
    });
    let calls = "swap frames=0 rc=0\ngain frames=0 rc=0\nfive frames=0 rc=0\nzf1 k=5 frames=0 rc=0\nzf1 k=5 frames=2 rc=0: 2 4\nzf1 k=0 frames=0 rc=1
zf2 k=5 frames=0 rc=0\nzf2.l rc=0: 2 4\nzf2.r: 3 4\nzf2 k=0 frames=0 rc=1
ms in place sum rc=0: 11 22 33\nms in place diff: -9 -18 -27\nms separate sum rc=0: 11 22 33\nms separate diff: -9 -18 -27
ms partial overlap sum rc=2: 0 0 0\nms partial overlap diff: 0 0 0\nms outputs at one pointer rc=2: 0 0 0\nms after the errors rc=0: 11 22 33
dup2 in place 0 rc=0: 2 4 6\ndup2 in place 1: 12 15 18\nclampf 5.0 rc=0: 5 10\nclampf -2.0 rc=0: -2 -4\nclampi 100 rc=0: 100 200\nclampi -3 rc=0: -3 -6";
    format!("{shapes}{nout}\nnblk rc=0: 1793 1794{}\n{calls}", named.collect::<String>())
}

/// §14.2 ("`process` の入出力の引数"; the example `vc_swap_process(s, &(vc_swap_in){ inl, inr }, &(vc_swap_out){ outl, outr }, frames)`; the single argument of a `[Span[T]; N]` is the pointer to the first of the
/// channel pointers; a field of `In` or `Out` is an array of N pointers; "`frames` が 0 の `process`"; "入力と出力のバッファは…完全に同じポインタ"), §11.6 (the swap of the example; "引数の名前は `s`、`params`、…"; "`block` の段は
/// 他の呼び出しと同じく 1 回評価し"), §11.7 ("export された API も、パラメータを `[min, max]` に飽和させない"), S-30, S-87, S-204, S-1111, S-1391, R-15, R-21, R-144: one C program calls the exported flows in the form of the spec and
/// prints the values. (1) `swap` of `l=[1,2] r=[3,4]` is `l=[3,4] r=[1,2]`. (2) the inputs named `s`, `params`, `p`, `q`, `frames`, `out`, `input`, `output` as sample inputs (one or eight), block inputs and
/// fields of the output, with a block input and with none. (3) an input named like the C name of its own flow (`sh_nm1`). (4) the shapes: no input, one `Span`, one `[Span; 2]`, two or more inputs, a single output, a
/// `[Span; 2]` output, a struct of one field and with a `[Span; 2]` field. (5) the fields of `Pair[F32]` and `Pair[I32]`. (6) 0 frames with NULL for the input, the output and the pointers to `In` and `Out` is 0, and the
/// block stage is evaluated (a panic of `10 / k` with `k = 0` is 1). (7) the same pointer for the input and the output field, and for a planar channel, gives the values of separate buffers; a partial overlap and two outputs at
/// one pointer are 2 and every output is 0, and the instance goes on. (8) `@param(min: 0.0, max: 1.0)` called with 5.0 and `-2.0`, and `max: 4` with 100 and -3, are seen by the body. (9) the order of the fields is the order of the
/// declaration (a positional initialiser, with the names `z, a, m`), and the designated initialiser gives them by name.
#[test]
fn the_host_calls_process_with_the_pointers_and_the_in_and_out_structs_of_the_spec() {
    let d = shape_package("io_run");
    let (got, want) = (run_c(&d, &host_program()), expected());
    let (got_lines, want_lines): (Vec<_>, Vec<_>) = (got.lines().collect(), want.lines().collect());
    let wrong: Vec<String> = (0..got_lines.len().max(want_lines.len()))
        .filter(|&i| got_lines.get(i) != want_lines.get(i))
        .map(|i| format!("line {}: got {:?}, want {:?}", i + 1, got_lines.get(i), want_lines.get(i)))
        .collect();
    assert!(wrong.is_empty(), "the output of the program differs:\n{}", wrong.join("\n"));
}
