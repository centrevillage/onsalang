//! What the exported entries of the generated C do to the floating point environment of the host (spec §15.5 "export した全ての入口…で、浮動小数の状態の全体…を保存し、プロファイルの環境に設定する", "出るとき（panic の
//! longjmp で抜けるときを含む）と、ONSA_PANIC_HANDLER を呼ぶ前…に、保存した状態に戻す"; §14.2 table "ONSA_PANIC_HANDLER"; §13.4 round; S-111, S-105; W10-05 U1/t). By hand from the text. The host is a C program
//! (`-O2 -Wall -Wextra -pedantic -Werror`, as the generated C) that reads and writes FPCR and FPSR (AArch64) or MXCSR (x86-64) itself, so the tests exist on those two machines only. Not written, because the spec does not
//! fix it or it is of another work: `strict-ftz` at the edge of the smallest normal number (S-1399, S-1400; U2), the words of the generated C, the interpreter, a machine with no FPU (U3).

#![cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]

use std::process::Command;
use std::sync::OnceLock;

use crate::package_header_files::{built, manifest, package};
use crate::test_support::Dir;

/// `halve` makes denormal numbers of its input and reads them, `rounds` is `round` (`rint` of C), `third` divides in `init` and in the body, `bang` (and `boomf`) panics (1e10 is no `U32`) after a division.
const SOURCE: &str = "use std.math.round

@export
pub rt fn half(x: F32) -> F32 { x * 0.5 }

@export
pub rt fn twice(x: F32) -> F32 { x * 2.0 }

@export
pub flow bangi(x: F32 at sample, n: U32 at init) -> F32 at sample {
  let k = 10 / n
  x * F32.round_from(k)
}

@export
pub flow halve(x: F32 at sample) -> F32 at sample { x * 0.5 }

@export
pub flow rounds(x: F32 at sample) -> F32 at sample { round(x) }

@export
pub flow third(x: F32 at sample, g: F32 at init) -> F32 at sample {
  let h = g / 3.0
  x * h
}

@export
pub flow bang(x: F32 at sample) -> F32 at sample { boomf(x) }

@export
pub rt fn boomf(x: F32) -> F32 {
  let y = x / 3.0
  let n = U32.trunc_from(x)
  y + F32.round_from(n)
}
";

/// The host (no argument) runs every case in four environments and prints `value <flow> <env> <status> <four results as bits>`, `regs <env> <call> <status> <1: the registers after the call are those before it>` and
/// `handler <env> <call> <times called> <1: the registers in it were those before the call>`. With the environment and `p` (a flow) or `f` (a function) it makes the one call that panics: the handler ends the process with 20 (the
/// registers in it are the host's) or 21 (they are not); a signal ends it with 44; 22 is a return from the call.
/// With the environment alone it calls the two pure functions and prints their status, results and register check.
const HOST: &str = r##"#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "fe_fe.h"

/* FPCR and FPSR of AArch64 (a and b) or MXCSR of x86-64 (a), read and written by the host itself. A bit that allows a trap is never set. */
typedef struct { unsigned long long a, b; } env_t;
#if defined(__aarch64__)
#define FZ (1ULL << 24)
#define UP (1ULL << 22)
#define DOWN (2ULL << 22)
#define FLAGS(e) ((e).b)
#define ALL 0x9FULL
static env_t env_get(void) {
  env_t e;
  __asm__ volatile("mrs %0, fpcr" : "=r"(e.a) : : "memory");
  __asm__ volatile("mrs %0, fpsr" : "=r"(e.b) : : "memory");
  return e;
}
static void env_set(env_t e) { __asm__ volatile("msr fpcr, %0\n msr fpsr, %1" : : "r"(e.a), "r"(e.b) : "memory"); }
#else
#define FZ 0x8040ULL
#define UP 0x4000ULL
#define DOWN 0x2000ULL
#define FLAGS(e) ((e).a)
#define ALL 0x3FULL
static env_t env_get(void) {
  env_t e = { 0, 0 };
  unsigned int x;
  __asm__ volatile("stmxcsr %0" : "=m"(x) : : "memory");
  e.a = x;
  return e;
}
static void env_set(env_t e) { unsigned int x = (unsigned int)e.a; __asm__ volatile("ldmxcsr %0" : : "m"(x) : "memory"); }
#endif

/* The environments of the host: 0 the default (nearest even, FZ off, flags clear), 1 FZ on, 2 rounding up and all the flags set, 3 rounding down and FZ on. */
static const char* const env_name[4] = { "plain", "fz", "up_flags", "down_fz" };
static env_t base, want;
static int calls, same = 1, trap_mode;
static env_t env_of(int i) {
  env_t e = base;
  if (i == 1 || i == 3) e.a |= FZ;
  if (i == 2) { e.a |= UP; FLAGS(e) |= ALL; }
  if (i == 3) e.a |= DOWN;
  return e;
}
void host_panic(const char* msg, const char* file, uint32_t line) {
  env_t now = env_get();
  (void)msg; (void)file; (void)line;
  calls++;
  if (now.a != want.a || now.b != want.b) same = 0;
  if (trap_mode) _Exit(same ? 20 : 21);
}
static void on_signal(int s) { (void)s; _Exit(44); }
static float f(uint32_t b) { float x; memcpy(&x, &b, sizeof x); return x; }
#define MEM(n, size) static union { double d; void* p; unsigned char b[size]; } n
#define S(lo) ((fe_##lo*)m.b)
static const uint32_t HALVE_IN[4] = { 0x00800000u, 0x80800000u, 0x00000002u, 0x80000002u };
static const uint32_t ROUND_IN[4] = { 0x3FA00000u, 0x40200000u, 0x3F000000u, 0xBFC00000u };
static const uint32_t THIRD_IN[4] = { 0x3F800000u, 0x40400000u, 0x00000000u, 0xC0400000u };
#define VALUE(lo, up, init, bits) do { \
  MEM(m, FE_##up##_SIZE); float in[4], out[4] = { 0 }; uint32_t o[4]; int st; \
  memcpy(in, bits, sizeof in); env_set(env_of(e)); \
  st = init; st |= fe_##lo##_process(S(lo), in, out, 4); \
  env_set(base); memcpy(o, out, sizeof o); \
  printf("value %s %s %d %08x %08x %08x %08x\n", #lo, env_name[e], st, (unsigned)o[0], (unsigned)o[1], (unsigned)o[2], (unsigned)o[3]); \
} while (0)
#define STEP(label, call_) do { \
  env_t pre, post; int st; \
  env_set(env_of(e)); pre = env_get(); want = pre; calls = 0; same = 1; \
  st = (call_); post = env_get(); env_set(base); \
  printf("regs %s %s %d %d\n", env_name[e], label, st, pre.a == post.a && pre.b == post.b); \
  if (calls) printf("handler %s %s %d %d\n", env_name[e], label, calls, same); \
} while (0)

int pure(int env) {
  float r;
  volatile uint32_t small = 4u, large = 0x00400000u;
  uint32_t a, b;
  env_t host = env_of(env);
#if defined(__aarch64__)
  if (env == 4) host.a |= 3; /* FIZ and AH */
#endif
  env_set(host);
  env_t pre = env_get();
  int st = fe_half(f(small), &r);
  memcpy(&a, &r, sizeof a);
  st |= fe_twice(f(large), &r);
  env_t post = env_get();
  env_set(base);
  memcpy(&b, &r, sizeof b);
  printf("%d %08x %08x %d\n", st, (unsigned)a, (unsigned)b, pre.a == post.a && pre.b == post.b);
  return pre.a == host.a ? 0 : 77;
}

int main(int argc, char** argv) {
  MEM(ms, FE_THIRD_SIZE); MEM(mb, FE_BANG_SIZE);
  fe_third_config c;
  float in[4], out[4], r;
  int e = argc > 2 ? atoi(argv[1]) : 0;
  signal(SIGTRAP, on_signal); signal(SIGILL, on_signal); signal(SIGABRT, on_signal); signal(SIGSEGV, on_signal);
  base = env_get();
  base.a &= ~(FZ | UP | DOWN);
  FLAGS(base) &= ~ALL;
  if (argc == 2) return pure(atoi(argv[1]));
  c.g = f(0x3F800000u);
  if (argc > 2) {
    trap_mode = 1; in[0] = f(0x501502F9u);
    env_set(env_of(e));
    if (argv[2][0] == 'p') fe_bang_init((fe_bang*)mb.b, 0, 48000.0f);
    want = env_get();
    if (argv[2][0] == 'p') fe_bang_process((fe_bang*)mb.b, in, out, 1); else fe_boomf(in[0], &r);
    return 22;
  }
  for (e = 0; e < 4; e++) {
    VALUE(halve, HALVE, fe_halve_init(S(halve), 0, 48000.0f), HALVE_IN);
    VALUE(rounds, ROUNDS, fe_rounds_init(S(rounds), 0, 48000.0f), ROUND_IN);
    VALUE(third, THIRD, fe_third_init(S(third), 0, &c, 48000.0f), THIRD_IN);
    memcpy(in, THIRD_IN, sizeof in);
    STEP("init", fe_third_init((fe_third*)ms.b, 0, &c, 48000.0f));
    STEP("process", fe_third_process((fe_third*)ms.b, in, out, 4));
    STEP("reset", (fe_third_reset((fe_third*)ms.b), 0));
    STEP("fn", fe_boomf(f(0x3F800000u), &r));
    STEP("bang_init", fe_bang_init((fe_bang*)mb.b, 0, 48000.0f));
    in[0] = f(0x501502F9u);
    STEP("bang_panic", fe_bang_process((fe_bang*)mb.b, in, out, 1));
    STEP("bang_poisoned", fe_bang_process((fe_bang*)mb.b, in, out, 1));
    STEP("fn_panic", fe_boomf(f(0x501502F9u), &r));
#ifndef ONSA_PANIC_HANDLER
    MEM(mi, FE_BANGI_SIZE);
    fe_bangi_config bad = { 0 };
    STEP("init_panic", fe_bangi_init((fe_bangi*)mi.b, 0, &bad, 48000.0f));
#endif
  }
  return 0;
}
"##;

const ENVS: [&str; 4] = ["plain", "fz", "up_flags", "down_fz"];
/// The calls of the host in each environment (`fn` and `fn_panic` call `boomf`); a call that panics and a call of the poisoned instance return 1 (§14.2).
const CALLS: [&str; 8] = ["init", "process", "reset", "fn", "bang_init", "bang_panic", "bang_poisoned", "fn_panic"];

const HANDLER: &str = "-DONSA_PANIC_HANDLER=host_panic";

/// The package `fe` for the host with `fp` and `panic`, and the host compiled with its C: the directory that holds the files, and the executable.
fn compiled(fp: &str, panic: &str, flags: &[&str]) -> (Dir, String) {
    let target = format!(
        "\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nfp = \"{fp}\"\npanic = \"{panic}\"\nprovides = []\n"
    );
    let d = package("fp_env", &manifest("fe", Some("fe_"), &target), &[("main.onsa", SOURCE)]);
    built(&d, "t");
    let (src, exe, dir) = (d.file("host.c", HOST), d.path("host"), d.path("target/t"));
    let mut cc = Command::new("clang");
    cc.args(["-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-Wall", "-Wextra", "-pedantic", "-Werror"]);
    cc.args(flags).args(["-I", &dir, &src, "-o", &exe]);
    // In the unity build clang includes fe_fe.c at the start of host.c.
    if !flags.contains(&"-include") {
        cc.arg(format!("{dir}/fe_fe.c"));
    }
    let made = cc.output().unwrap_or_else(|e| panic!("clang is needed: {e}"));
    assert!(made.status.success(), "clang: {}", String::from_utf8_lossy(&made.stderr));
    (d, exe)
}

/// What the host prints for the target with `fp` and `panic = "poison"` (built and run once for the tests of the profile).
fn printed(fp: &str) -> &'static str {
    static CELLS: [OnceLock<String>; 2] = [OnceLock::new(), OnceLock::new()];
    CELLS[(fp == "strict-ftz") as usize].get_or_init(|| {
        let (_d, exe) = compiled(fp, "poison", &[HANDLER]);
        let ran = Command::new(&exe).output().expect("run the host program");
        assert_eq!(ran.status.code(), Some(0), "{ran:?}");
        String::from_utf8_lossy(&ran.stdout).into_owned()
    })
}

/// The exit codes of the host of `panic = "trap"` for the target with `fp`: the four environments, each with a flow and a function.
fn trap_codes(fp: &str) -> &'static [Option<i32>] {
    static CELLS: [OnceLock<Vec<Option<i32>>>; 2] = [OnceLock::new(), OnceLock::new()];
    CELLS[(fp == "strict-ftz") as usize].get_or_init(|| {
        let (_d, exe) = compiled(fp, "trap", &[HANDLER]);
        let runs = (0..4).flat_map(|e| ["p", "f"].map(|m| (e, m)));
        runs.map(|(e, m)| Command::new(&exe).args([&e.to_string(), m]).output().expect("run the host").status.code())
            .collect()
    })
}

/// The lines of `kind` that the host printed for `fp`: the first `words` words after `kind`.
fn lines(fp: &str, kind: &str, words: usize) -> Vec<String> {
    let all = printed(fp).lines().filter(|l| l.split(' ').next() == Some(kind));
    all.map(|l| l.split(' ').skip(1).take(words).collect::<Vec<_>>().join(" ")).collect()
}

/// §15.5 (strict: "非正規化数あり", "最近接偶数丸め", "ホストがどう設定していても結果は同じになる"; strict-ftz: "Onsa の計算が作る値（演算の結果、リテラル、`const`、`from_bits`）は、非正規化数なら符号を保った 0 になる（FTZ）", "演算の入力の非正規化数は、符号を保った 0 として扱う（DAZ）"; §13.4 `round` は `rint`), S-111, S-105:
/// the results do not depend on the host's FZ (on in `fz` and `down_fz`), on rounding up (`round(1.25)` is 1.0 and `round(0.5)` is 0.0, not 2.0 and 1.0) or down (`1.0 / 3.0` is 0x3eaaaaab, not ...aa). Inputs: `halve` the smallest normal
/// number, its negative, the denormal numbers 2 and -2 (bits); `rounds` 1.25, 2.5, 0.5, -1.5; `third` (`g` 1.0) 1.0, 3.0, 0, -3.0. `strict` keeps the denormal results; `strict-ftz` gives +0, -0 and a zero of the sign of the input.
#[test]
fn the_results_do_not_depend_on_the_environment_of_the_host() {
    for (fp, halve) in
        [("strict", "00400000 80400000 00000001 80000001"), ("strict-ftz", "00000000 80000000 00000000 80000000")]
    {
        let flows = [
            ("halve", halve),
            ("rounds", "3f800000 40000000 00000000 c0000000"),
            ("third", "3eaaaaab 3f800000 00000000 bf800000"),
        ];
        let want: Vec<String> = ENVS.iter().flat_map(|e| flows.map(|(f, bits)| format!("{f} {e} 0 {bits}"))).collect();
        assert_eq!(lines(fp, "value", 8), want, "{fp}");
    }
}

/// §15.5 ("出るとき（panic の longjmp で抜けるときを含む）…に、保存した状態に戻す", "Onsa の計算で立った例外のフラグもホストに残らない"), S-111: after `init`, `process`, `reset`, an exported function, a call that panics and a call of a
/// poisoned instance, in each environment, the control and status registers are those before the call, bit for bit: no inexact flag of a division is left where the host had cleared them (`plain`, `fz`); the set ones stay (`up_flags`).
#[test]
fn the_registers_of_the_host_are_given_back_after_every_entry() {
    let want: Vec<String> = ENVS.iter().flat_map(|e| CALLS.map(|c| format!("{e} {c} {} 1", status(c)))).collect();
    for fp in ["strict", "strict-ftz"] {
        assert_eq!(lines(fp, "regs", 4), want, "{fp}");
    }
}

fn status(call: &str) -> i32 {
    (call.ends_with("panic") || call.ends_with("poisoned")) as i32
}

/// §14.2 (the status: 0, 1 for a panic and for a poisoned instance), §15.5 ("ONSA_PANIC_HANDLER を呼ぶ前…に、保存した状態に戻す"), §9.2: whatever the environment of the host, the calls return the same statuses; the handler is
/// called once for the panic of a flow and once for that of a function (not for the call of a poisoned instance) and the registers it reads are those the host had when it made the call; with `panic = "trap"` the handler is
/// called and reads them too (exit codes in the host above).
fn statuses_and_handler(fp: &str) {
    let statuses: Vec<String> = ENVS.iter().flat_map(|e| CALLS.map(|c| format!("{e} {c} {}", status(c)))).collect();
    assert_eq!(lines(fp, "regs", 3), statuses, "{fp}");
    let handler: Vec<String> =
        ENVS.iter().flat_map(|e| ["bang_panic", "fn_panic"].map(|c| format!("{e} {c} 1 1"))).collect();
    assert_eq!(lines(fp, "handler", 4), handler, "{fp}");
    assert_eq!(trap_codes(fp), [Some(20); 8], "{fp}");
}

/// `strict`, which a build accepts today.
#[test]
fn strict_returns_the_statuses_and_calls_the_handler_in_every_environment() {
    statuses_and_handler("strict");
}

/// `strict-ftz`, accepted for the host (x86-64 or AArch64) when the entries are done.
#[test]
fn strict_ftz_returns_the_statuses_and_calls_the_handler_in_every_environment() {
    statuses_and_handler("strict-ftz");
}

// §15.5. Half of 4 subnormal units is 2. Doubling half the smallest normal
// gives a normal result, so FTZ alone cannot hide a missing DAZ.
const STRICT: &str = "0 00000002 00800000 1";

fn pure(exe: &str, env: &str, expected: &str) {
    let ran = Command::new(exe).arg(env).output().unwrap();
    if env == "4" && ran.status.code() == Some(77) {
        return; // FIZ and AH did not stick
    }
    assert!(ran.status.success(), "{ran:?}");
    assert_eq!(String::from_utf8(ran.stdout).unwrap().trim(), expected, "env {env}");
}

#[test]
fn pure_functions_stay_inside_the_environment_in_one_translation_unit() {
    let (_d, exe) = compiled("strict", "trap", &["-include", "fe_fe.c"]);
    pure(&exe, "1", STRICT);
    #[cfg(target_arch = "aarch64")]
    pure(&exe, "4", STRICT);
}

#[test]
fn poison_restores_without_a_handler() {
    let (_d, exe) = compiled("strict", "poison", &[]);
    let ran = Command::new(exe).output().unwrap();
    assert!(ran.status.success(), "{ran:?}");
    let out = String::from_utf8(ran.stdout).unwrap();
    for e in ENVS {
        for call in ["init_panic", "bang_panic", "fn_panic"] {
            let want = format!("regs {e} {call} 1 1");
            assert!(out.lines().any(|l| l == want), "{want}\n{out}");
        }
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn x86_profiles_under_rosetta() {
    let d = Dir::bare("x86");
    let exe = d.path("probe");
    let src = d.file("probe.c", "int main(void) { return 0; }\n");
    let arch = ["-arch", "x86_64"];
    if !Command::new("clang").args(arch).args([&src, "-o", &exe]).output().unwrap().status.success()
        || !Command::new(&exe).output().is_ok_and(|r| r.status.success())
    {
        return;
    }
    for (fp, want) in [("strict", STRICT), ("strict-ftz", "0 00000000 00000000 1")] {
        let (_d, exe) = compiled(fp, "poison", &arch);
        for env in ["0", "1"] {
            pure(&exe, env, want);
        }
    }
}
