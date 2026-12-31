//! `onsa build --harness` and `onsa test --against` (a prototype, not in the spec): the C of a harness compiles, agrees with the interpreter
//! for the shapes of the C API, and finds the mistakes of a tuned C.

use std::process::Command;

use crate::test_support::*;

const MANIFEST: &str = r#"[package]
name = "demo"
edition = "2026"

[export]
prefix = "gen_"

[targets.c]
kind = "source"
lang = "c"
platform = "host"
panic = "poison"

[targets.c.memory]
bulk = true
"#;

fn package(tag: &str, source: &str) -> Dir {
    let d = Dir::bare(tag);
    d.write("onsa.toml", MANIFEST);
    d.write("dsp.onsa", source);
    d
}

fn build(d: &Dir, tuned: &[&str]) {
    let mut args = vec!["build", "--target", "c", "--harness"];
    tuned.iter().for_each(|t| args.extend(["--tuned", t]));
    let r = run(d.root(), &args);
    assert_eq!(r.code, 0, "{}{}", r.stdout, r.stderr);
}

/// The program of the harness, with more C and flags.
fn compile(d: &Dir, name: &str, more: &[&str]) {
    let out = Command::new("cc")
        .current_dir(d.root())
        .args(["-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math"])
        .args(["-Wall", "-Wextra", "-Wpedantic", "-Werror", "-I", ".", "-I", "target/c"])
        .args(["target/c/gen_demo.c", "target/c/onsa_harness.c", "target/c/onsa_harness_pc.c", "-o", name])
        .args(more)
        .arg("-lm")
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

fn against(d: &Dir, command: &str) -> Out {
    run(d.root(), &["test", "--target", "c", "--against", command])
}

/// `k` is 0 at its low end, so `poison` runs too.
const SHAPES: &str = r#"use std.math.{exp}
use std.midi

pub struct Wide { v: F64, w: [F32; 3] }

rt fn next(m: midi.Message, n: U32) -> U32 { n +% 1 }

@latency(samples: 3, seconds: 0.01)
@export pub flow tone() -> F32 at sample { prev~(0.5 at sample) }

@export pub flow swap(x: [F32; 2] at sample) -> [F32; 2] at sample { [x[1], x[0]] }

@export pub flow wide(x: F64 at sample, y: [F32; 3] at sample) -> Wide at sample {
  Wide { v: prev~(x) * 0.5, w: [y[1], y[2], y[0]] }
}

@export pub flow far(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 480)
  d * 0.5 + x
}

@export pub flow part(x: F32 at sample, @param(min: 0, max: 100, default: 5) k: U32 at param) -> F32 at sample {
  let d = 10 / k
  x * F32.from(d)
}

@export pub flow heard(
  a: I8 at event, x: F32 at sample, b: Bool at event, c: () at event, d: F64 at event, m: midi.Message at event,
  @param(default: true) on: Bool at param, @param(default: 3, min: 0, max: 26, step: 4) n: I16 at param, @host(tempo) bpm: F64 at param,
) -> F32 at sample {
  let count = next(m, prev~(^count))
  let g = if on { n as F32 } else { 0.5 }
  let h = if b { 2.0 } else { 0.0 }
  prev~(x) * g + (a as F32) + h + F32.from(count) + F32.from(d + bpm)
}

@export pub flow loud(x: F32 at sample) -> F32 at sample { exp(x) }
@export pub flow through(m: midi.Message at event) -> midi.Message at event { Some(m) }
@export pub flow made(n: U32 at init, x: F32 at sample) -> F32 at sample { x }
"#;

#[test]
fn the_generated_c_agrees_with_the_interpreter() {
    let d = package("against_shapes", SHAPES);
    build(&d, &[]);
    compile(&d, "h", &[]);
    let r = against(&d, "./h");
    assert_eq!(r.code, 0, "{}{}", r.stdout, r.stderr);
    for flow in ["tone", "swap", "wide", "far", "part", "heard"] {
        assert!(r.stdout.contains(&format!("flow dsp.{flow} ok: generated and the interpreter, ")), "{}", r.stdout);
    }
    for flow in ["loud", "through", "made"] {
        assert!(r.stdout.contains(&format!("flow dsp.{flow} skipped: ")), "{}", r.stdout);
    }
    assert!(r.stdout.lines().last().unwrap().starts_with("6 passed, 0 failed"), "{}", r.stdout);
}

const LAG: &str = r#"@export pub flow bad(x: F32 at sample) -> F32 at sample {
  let d: I32 = (if sample_rate() > 0.0 { 0 } else { 1 }) at init
  let q: I32 = (10 / d) at init
  if q > 30 { x } else { x * 2.0 }
}
@export pub flow stereo(x: [F32; 2] at sample) -> [F32; 2] at sample { x }
/// One pole with a bias that events set.
@latency(samples: 3)
@export pub flow lag(
  x: F32 at sample,
  bias: F32 at event,
  @param(min: 0.0, max: 0.99, default: 0.5) g: F32 at param,
) -> F32 at sample {
  let y = prev~(^y) * g + x + (bias at sample)
  y
}
"#;

const TUNED_H: &str = r#"#pragma once
#include "gen_demo.h"
#define TND_LAG_SIZE 20
#define TND_LAG_ALIGN 4
#define TND_LAG_BULK_SIZE 0
#define TND_LAG_BULK_ALIGN 1
typedef struct tnd_lag { float y, bias, g, rate; unsigned done; } tnd_lag;
int tnd_lag_init(tnd_lag* s, void* bulk, float rate);
void tnd_lag_reset(tnd_lag* s);
uint32_t tnd_lag_latency(const tnd_lag* s);
#define TND_BAD_SIZE GEN_BAD_SIZE
#define TND_BAD_ALIGN GEN_BAD_ALIGN
#define TND_BAD_BULK_SIZE GEN_BAD_BULK_SIZE
#define TND_BAD_BULK_ALIGN GEN_BAD_BULK_ALIGN
#define tnd_bad_init gen_bad_init
#define tnd_bad_reset gen_bad_reset
#define tnd_bad_latency gen_bad_latency
int tnd_bad_process(gen_bad*, const float*, float*, uint32_t);
#define TND_STEREO_SIZE GEN_STEREO_SIZE
#define TND_STEREO_ALIGN GEN_STEREO_ALIGN
#define TND_STEREO_BULK_SIZE GEN_STEREO_BULK_SIZE
#define TND_STEREO_BULK_ALIGN GEN_STEREO_BULK_ALIGN
#define tnd_stereo_init gen_stereo_init
#define tnd_stereo_reset gen_stereo_reset
#define tnd_stereo_latency gen_stereo_latency
int tnd_stereo_process(gen_stereo*, const float* const*, float* const*, uint32_t);
int tnd_lag_process(tnd_lag* s, const gen_lag_params* p, const gen_lag_event* ev, uint32_t n, const float* in, float* out, uint32_t frames);
"#;

/// `WRONG` 0 is right; each other value has one of the usual mistakes.
const TUNED_C: &str = r#"#include "tnd_lag.h"
#undef gen_bad_process /* The interpreter test substitutes it only in the harness. */
#include <stdlib.h>
#include "onsa__runtime.h"
#include "onsa_harness.h"
#include <stdio.h>
#include <fenv.h>
#define WRONG atoi(getenv("WRONG"))
static float latest;
static tnd_lag* last;


int tnd_bad_process(gen_bad* s, const float* in, float* out, uint32_t frames) {
  int rc = gen_bad_process(s, in, out, frames);
  if (WRONG == 7 && frames) out[0] = 123;
  return WRONG == 8 || WRONG == 21 ? 0 : rc;
}
int tnd_stereo_process(gen_stereo* s, const float* const* in, float* const* out, uint32_t frames) {
  int rc = gen_stereo_process(s, in, out, frames);
  if (!frames) return WRONG == 11 && !in && !out;
  if (WRONG == 9 && in[1] == out[0]) return 1;
  if (WRONG == 10 && in[0] == in[1]) return 1;
  if (WRONG == 12 && (uintptr_t)out[0] % 8) return 1;
  for (uint32_t i = 0; i < frames; i++) {
    uint32_t bits;
    memcpy(&bits, out[0]+i, 4);
    if (WRONG == 13 && bits == 0x80000000u) out[0][i] = 0;
    if ((bits & 0x7fffffff) > 0x7f800000) {
      bits ^= 1; /* different NaN payloads still agree */
      memcpy(out[0]+i, &bits, 4);
    }
  }
  return rc;
}
uint32_t tnd_lag_latency(const tnd_lag* s) {
  (void)s;
  if (WRONG == 14) feraiseexcept(FE_INVALID);
  return WRONG == 15 ? 4 : 3;
}
int tnd_lag_init(tnd_lag* s, void* bulk, float rate) {
  (void)bulk;
  latest = s->rate = rate;
  s->done = 0;
  last = NULL;
  if (WRONG == 16) feraiseexcept(FE_INVALID);
  s->y = s->bias = 0;
  s->g = WRONG == 6 ? 0 : 0.5f;
  if (WRONG == 29 && rate != 48000.0f) s->g = 0.25f;
  return 0;
}
void tnd_lag_reset(tnd_lag* s) {
  s->y = 0;
  s->done = 0;
  if (WRONG != 1) s->bias = 0;
  if (WRONG == 17) fesetround(FE_DOWNWARD);
  if (WRONG == 26) feclearexcept(FE_ALL_EXCEPT);
}
int tnd_lag_process(tnd_lag* s, const gen_lag_params* p, const gen_lag_event* ev, uint32_t n, const float* in, float* out, uint32_t frames) {
  if (WRONG == 21) { fwrite("\0\0\0\0\0", 1, 5, stdout); fflush(stdout); }
  if ((WRONG == 27 || WRONG == 28) && frames) {
    fenv_t env;
    fegetenv(&env);
    volatile float one = 1.0f, half_ulp = 0x1p-24f, tiny = 0x1p-149f;
    int wrong = WRONG == 27 ? one + half_ulp > one : tiny + tiny == 0;
    fesetenv(&env);
    if (wrong) { out[0] = 123; return 0; }
  }
  if (WRONG == 18 && latest != s->rate) return 1;
  if (WRONG == 19 && n == ONSA_HARNESS_MAX_EVENTS) return 1;
  tnd_lag* prev = last;
  last = s;
  if (WRONG == 20 && prev && prev != s) return 1;
  if (WRONG == 22 && (s->done += frames) >= 8000) return 1;
  if (WRONG == 23) ((unsigned char*)s)[TND_LAG_SIZE] = 0;
  if (WRONG == 24 && frames && in != out) ((unsigned char*)in)[0] ^= 1;
  if (WRONG == 25 && frames && in == out) return 1;
  onsa__fp_state mode;
  onsa__fp_save(&mode);
  if (p) s->g = p->g;
  else if (WRONG == 2) s->g = 0.5f;
  for (uint32_t i = 0, k = 0; i < frames; i++) {
    while (k < n && ev[k].pos == i) s->bias = ev[k++].v.bias;
    s->y = s->y * s->g + in[i] + s->bias;
    out[i] = s->y;
    if (WRONG == 3 && i == 40) _Exit(3);
  }
  if (WRONG == 4 && frames) out[frames] = 0;
  if (WRONG != 5) onsa__fp_restore(&mode);
  return 0;
}
"#;

#[test]
fn a_tuned_c_is_compared_with_the_generated_one() {
    let d = package("against_tuned", LAG);
    d.write("tnd_lag.h", TUNED_H);
    d.write("tnd_lag.c", TUNED_C);
    for flow in ["bad", "stereo"] {
        d.write(&format!("tnd_{flow}.h"), "#include \"tnd_lag.h\"\n");
    }
    build(&d, &["dsp.lag=tnd_", "dsp.bad=tnd_", "dsp.stereo=tnd_"]);
    compile(&d, "h", &["tnd_lag.c"]);
    let r = against(&d, "WRONG=0 ./h");
    assert_eq!(r.code, 0, "{}{}", r.stdout, r.stderr);
    assert!(r.stdout.contains("3 passed, 0 failed"), "{}", r.stdout);
    for (wrong, says) in [
        (1, "bias"),
        (2, " in generated and "),
        (3, "the program ended ("),
        (4, "wrote outside the frames of an output"),
        (5, "floating-point"),
        (6, "params NULL"),
        (7, "123"),
        (8, "return value"),
        (9, "in place"),
        (10, "shared inputs"),
        (11, "0 frames"),
        (12, "aligned"),
        (13, "-0"),
        (14, "floating-point"),
        (15, "latency"),
        (16, "floating-point"),
        (17, "floating-point"),
        (18, "return value"),
        (19, "event bias"),
        (20, "return value"),
        (22, "return value"),
        (23, "outside its state"),
        (24, "wrote to an input"),
        (25, "in place"),
        (26, "floating-point"),
        (27, "host rounding up"),
        (28, "host in FTZ"),
        (29, "params NULL"),
    ] {
        let flow = match wrong {
            7 | 8 => "bad",
            9..=13 => "stereo",
            _ => "lag",
        };
        let command = format!("WRONG={wrong} ./h");
        // The long script with seed 2 still has host rounding up when the shrink budget runs out.
        let seed = if wrong == 22 { "2" } else { "0" };
        let r = run(d.root(), &["test", "--target", "c", "--against", &command, "--filter", flow, "--seed", seed]);
        assert_eq!(r.code, 1, "{wrong}: {}{}", r.stdout, r.stderr);
        assert!(r.stdout.contains(says), "{wrong}: {}", r.stdout);
        if matches!(wrong, 5 | 14 | 16 | 17 | 26) {
            let guard = "did not restore the floating-point environment of the host \
                (the rounding, FTZ/DAZ, or the exception flags that arithmetic raises)";
            assert!(r.stdout.contains(guard), "{}", r.stdout);
        }
        if matches!(wrong, 5 | 14 | 16 | 17 | 26..=28) {
            let advice = "Set the floating-point environment on entry and put the host's back on return, \
                e.g. `fenv_t e; fegetenv(&e); fesetenv(FE_DFL_ENV);` … `fesetenv(&e);` (spec §15.5).\n";
            assert!(r.stdout.ends_with(advice), "{}", r.stdout);
            assert!(!r.stdout.contains("Compile the tuned C"));
        } else {
            assert!(!r.stdout.contains("Set the floating-point environment"), "{wrong}: {}", r.stdout);
        }
        match wrong {
            1..=5 => assert_eq!(r.stdout.matches("\n    step ").count(), [0, 4, 3, 2, 2, 2][wrong], "{}", r.stdout),
            6 => assert!(r.stdout.contains("-ffp-contract=off")),
            15 | 16 => assert!(!r.stdout.contains("second instance"), "{}", r.stdout),
            18 => assert!(
                r.stdout.contains("\n    a second instance (init 44100 Hz) is made before step 1\n"),
                "{}",
                r.stdout
            ),
            20 => {
                let between = "\n    between them, a second instance (init 44100 Hz) processes the input of step 2 \
                    with the default parameters\n";
                assert!(r.stdout.contains(between), "{}", r.stdout);
            }
            22 => assert!(!r.stdout.contains("host rounding up") && !r.stdout.contains("host in FTZ"), "{}", r.stdout),
            25 => assert!(
                r.stdout.contains("step 1: process 1 frames of silence, params NULL, in place\n"),
                "{}",
                r.stdout
            ),
            29 => assert!(!r.stdout.contains("step 0: init 48000 Hz"), "{}", r.stdout),
            _ => {}
        }
    }
    let transient = "if [ -e seen ]; then WRONG=0 ./h; else touch seen; WRONG=20 ./h; fi";
    let r = run(d.root(), &["test", "--target", "c", "--against", transient, "--filter", "lag"]);
    assert_eq!(r.code, 1);
    assert!(r.stdout.contains("not reduced"), "{}", r.stdout);
    // The original script resets at step 2, so the first interleaved process is step 5.
    assert!(r.stdout.contains("step 2: reset\n"), "{}", r.stdout);
    assert!(r.stdout.contains("processes the input of step 5 with the default parameters\n"), "{}", r.stdout);
    let transient = "if [ -e seen6 ]; then WRONG=0 ./h; else touch seen6; WRONG=6 ./h; fi";
    let r = run(d.root(), &["test", "--target", "c", "--against", transient, "--filter", "lag"]);
    assert_eq!(r.code, 1);
    assert!(r.stdout.contains("not reduced") && r.stdout.contains("Compile the tuned C"), "{}", r.stdout);
    let r = against(&d, "WRONG=21 ./h");
    assert_eq!(r.code, 2, "{}{}", r.stdout, r.stderr);
    assert!(r.stdout.contains("flow dsp.bad failed") && r.stderr.contains("dsp.lag"), "{}{}", r.stdout, r.stderr);
    let once = "if [ -e once ]; then WRONG=0 ./h; else touch once; WRONG=3 ./h; fi";
    let r = run(d.root(), &["test", "--target", "c", "--against", once, "--filter", "lag"]);
    assert_eq!(r.code, 2, "{}{}", r.stdout, r.stderr);
}

#[test]
fn only_the_tuned_c_gets_advice_on_a_strict_ftz_target() {
    let d = package("against_ftz_advice", LAG);
    d.write("onsa.toml", &MANIFEST.replace("panic = ", "fp = \"strict-ftz\"\npanic = "));
    d.write("tnd_lag.h", &format!("{TUNED_H}#define gen_bad_process tnd_bad_process\n"));
    d.write("tnd_lag.c", TUNED_C);
    build(&d, &["dsp.lag=tnd_"]);
    compile(&d, "h", &["tnd_lag.c"]);
    let r = run(d.root(), &["test", "--target", "c", "--against", "WRONG=7 ./h", "--filter", "bad"]);
    assert_eq!(r.code, 1, "{}{}", r.stdout, r.stderr);
    assert!(r.stdout.contains("the interpreter") && r.stdout.contains("123"), "{}", r.stdout);
    assert!(!r.stdout.contains("Compile the tuned C") && !r.stdout.contains("Set the floating-point environment"));
    let r = run(d.root(), &["test", "--target", "c", "--against", "WRONG=6 ./h", "--filter", "lag"]);
    assert_eq!(r.code, 1, "{}{}", r.stdout, r.stderr);
    assert!(r.stdout.ends_with("-ffp-contract=off. A strict-ftz target also needs FTZ/DAZ on.\n"), "{}", r.stdout);
}

/// Of `strict-ftz`, no input is subnormal: the values of those are not promised (§15.5).
#[test]
fn strict_ftz_agrees_with_the_interpreter() {
    let d = package(
        "against_ftz",
        "use std.math.{min, max}\n@export pub flow rest(x: F32 at sample, y: F32 at sample) -> F32 at sample { x % y }\n\
         @export pub flow least(x: F32 at sample, y: F32 at sample) -> F32 at sample { min(x, y) }\n\
         @export pub flow most(x: F64 at sample, y: F64 at sample) -> F64 at sample { max(x, y) * x }\n",
    );
    d.write("onsa.toml", &MANIFEST.replace("panic = ", "fp = \"strict-ftz\"\npanic = "));
    build(&d, &[]);
    compile(&d, "h", &[]);
    let r = against(&d, "./h");
    assert_eq!(r.code, 0, "{}{}", r.stdout, r.stderr);
    assert!(r.stdout.lines().last().unwrap().starts_with("3 passed, 0 failed"), "{}", r.stdout);
}

#[test]
fn harness_needs_poison_and_an_empty_file_selects_nothing() {
    let d = package("against_usage", LAG);
    d.write("empty.onsa", "pub fn nothing() -> I32 { 1 }\n");
    let r = run(d.root(), &["test", "--target", "c", "--against", "exit 3", "empty.onsa"]);
    assert_eq!(r.code, 0, "{}", r.stderr);
    d.write("onsa.toml", &MANIFEST.replace("poison", "reset"));
    for r in [run(d.root(), &["build", "--target", "c", "--harness"]), against(&d, "exit 3")] {
        assert_eq!(r.code, 2);
        assert!(r.stderr.contains("poison"), "{}", r.stderr);
    }
}

#[test]
fn comparison_requires_source_or_staticlib() {
    let d = package("against_kind", LAG);
    let manifest = MANIFEST.replace("source", "clap")
        + "\n[[plugin]]\nflow = \"dsp.stereo\"\nid = \"com.example.stereo\"\nname = \"Stereo\"\nvendor = \"Example\"\nversion = \"1.0.0\"\ncategory = \"effect\"\n";
    d.write("onsa.toml", &manifest);
    for (flag, r) in
        [("--against", against(&d, "exit 3")), ("--harness", run(d.root(), &["build", "--target", "c", "--harness"]))]
    {
        assert_eq!(r.code, 2);
        assert!(
            r.stderr.contains(&format!("`{flag}` needs a target of kind \"source\" or \"staticlib\"")),
            "{}",
            r.stderr
        );
    }
}

#[test]
fn the_flow_reply_must_fit_including_its_crc() {
    let d = package("against_range", "@export pub flow x() -> F32 at sample { 0.0 at sample }\n");
    // With one frame tx holds 1028 bytes. FLOW needs 14 + 5 + 25 + 5 * (16 + 181) = 1029.
    let prefix = "t".repeat(181);
    let tuned = format!("dsp.x={prefix}");
    build(&d, &[tuned.as_str(); 5]);
    let mut header = String::new();
    for suffix in ["SIZE", "ALIGN", "BULK_SIZE", "BULK_ALIGN"] {
        header.push_str(&format!("#define {}X_{suffix} GEN_X_{suffix}\n", prefix.to_uppercase()));
    }
    for suffix in ["init", "reset", "latency", "process"] {
        header.push_str(&format!("#define {prefix}x_{suffix} gen_x_{suffix}\n"));
    }
    d.write(&format!("{prefix}x.h"), &header);
    compile(&d, "h", &["-DONSA_HARNESS_MAX_FRAMES=1"]);
    let r = against(&d, "./h");
    assert_eq!((r.code, r.stdout.as_str()), (2, ""), "{}", r.stderr);
    assert!(r.stderr.contains("the harness refused a request (error 2)"), "{}", r.stderr);
}

// Wire frames with CRC-32 (little endian), COBS and a delimiter. A bad CRC gets no
// reply. Reusing the number must replay the first answer even for a different request.
fn retries(d: &Dir) {
    use std::io::Write;
    use std::process::Stdio;
    let flow = [3, 2, 1, 1, 1, 1, 5, 24, 41, 106, 193, 0]; // FLOW 0, seq 1
    let reset = [3, 5, 1, 5, 184, 42, 145, 224, 0]; // RESET 0, seq 1
    let mut bad = flow;
    bad[7] ^= 1;
    let mut h = Command::new(d.path("h")).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    h.stdin.take().unwrap().write_all(&[&bad[..], &flow, &reset].concat()).unwrap();
    let out = h.wait_with_output().unwrap();
    assert!(out.status.success());
    let replies: Vec<_> = out.stdout.split_inclusive(|&x| x == 0).collect();
    assert_eq!(replies.len(), 2);
    assert_eq!(replies[0], replies[1]);
}

/// No verdict when the harness is not the one of this source, or is none.
#[test]
fn a_program_that_is_not_the_harness_is_exit_2() {
    let d = package("against_stale", LAG);
    build(&d, &[]);
    compile(&d, "h", &[]);
    retries(&d);
    d.write("dsp.onsa", &LAG.replace("+ x", "- x"));
    for (command, says) in
        [("./h", "another source"), ("cat", "does not answer as a harness"), ("exit 3", "ended without an answer")]
    {
        let r = against(&d, command);
        assert_eq!((r.code, r.stdout.as_str()), (2, ""), "{command}: {}", r.stderr);
        assert!(r.stderr.contains(says), "{command}: {}", r.stderr);
    }
    for tuned in ["dsp.none=tnd_", "dsp.lag=gen_", "dsp.lag"] {
        let r = run(d.root(), &["build", "--target", "c", "--harness", "--tuned", tuned]);
        assert_eq!(r.code, 2, "{tuned}: {}{}", r.stdout, r.stderr);
    }
}

// ---- knobs in groups and enum knobs (M11-05 U4b-1/t; §11.7, §14.2 the fields of `<p>_params`, §18.2)

/// `mix` has every form of knob: a struct in an array (given to a child flow by `par`), nested arrays, an enum flat and in an
/// array, a group under `id: ""`, a `@host` input after groups, an event input. The weights differ, so a value that reaches
/// another field than its own changes the output. `flat` has one enum knob; `bad` is the one with a tuned C.
const KNOBS: &str = r#"pub enum Mode: Ordinal {
  Low,
  @param(label: "Band pass")
  Band,
  High,
}

pub struct Band {
  @param(min: 0.0, max: 100.0, default: 4.0)
  gain: F32,
  @param(default: Mode.High)
  mode: Mode,
}

pub struct Cfg {
  @param(min: 0, max: 100, default: [6, 7])
  taps: [I16; 2],
  on: Bool,
}

rt fn w(m: Mode) -> F64 {
  match m {
    Mode.Low => 1.0,
    Mode.Band => 2.0,
    Mode.High => 3.0,
  }
}

rt fn row_sum(row: [F32; 2]) -> F64 {
  (row[0] as F64) + 2.0 * (row[1] as F64)
}

flow one(x: F64 at sample, b: Band at param) -> F64 at sample {
  x + (b.gain as F64) + 1000.0 * w(b.mode)
}

@export
pub flow mix(
  x: F64 at sample,
  e: F32 at event,
  @param(default: [Band { gain: 4.0, mode: Mode.High }, Band { gain: 5.0, mode: Mode.Band }])
  eq: [Band; 2] at param,
  @param(min: 0.0, max: 9.0, default: [[1.0, 2.0], [3.0, 4.0]])
  grid: [[F32; 2]; 2] at param,
  @param(default: Mode.Band)
  mode: Mode at param,
  @param(id: "", default: Cfg { taps: [6, 7], on: true })
  cfg: Cfg at param,
  @param(default: [Mode.Low, Mode.High])
  steps: [Mode; 2] at param,
  @host(sig_num) num: U16 at param,
  @param(min: 0, max: 26, step: 4, default: 8)
  k: I16 at param,
) -> F64 at sample {
  let bands: [F64; 2] = par i in 0 ..< 2 {
    one~(x, eq[i])
  }
  let taps = (cfg.taps[0] as F64) + 3.0 * (cfg.taps[1] as F64)
  let rows = row_sum(grid[0]) + 7.0 * row_sum(grid[1])
  let choices = 1.0e4 * w(mode) + 1.0e5 * w(steps[0]) + 1.0e6 * w(steps[1]) + (if cfg.on { 1.0e7 } else { 2.0e7 })
  let sum = bands[0] + 5.0 * bands[1] + taps + 11.0 * rows + choices + 13.0 * (k as F64) + 17.0 * (num as F64)
  sum + ((e at sample) as F64)
}

@export
pub flow flat(x: F32 at sample, @param(default: Mode.Low) m: Mode at param) -> F32 at sample {
  match m {
    Mode.Low => x,
    Mode.Band => x * 2.0,
    Mode.High => x * 4.0,
  }
}

pub enum Wide: Ordinal { V0, V1, V2, V3, V4, V5, V6, V7 }

@export
pub flow bad(
  x: F64 at sample,
  @param(default: Wide.V0) wide: Wide at param,
  @param(default: [Band { gain: 4.0, mode: Mode.High }; 2])
  eq: [Band; 2] at param,
  @param(min: 0.0, max: 9.0, default: [[1.0, 2.0], [3.0, 4.0]])
  grid: [[F32; 2]; 2] at param,
) -> F64 at sample {
  x + (eq[0].gain as F64) + w(eq[0].mode) + 100.0 * w(eq[1].mode) + 1.0e3 * row_sum(grid[1])
}
"#;

const KNOBS_TUNED_H: &str = r#"#pragma once
#include "gen_demo.h"
#define TND_BAD_SIZE GEN_BAD_SIZE
#define TND_BAD_ALIGN GEN_BAD_ALIGN
#define TND_BAD_BULK_SIZE GEN_BAD_BULK_SIZE
#define TND_BAD_BULK_ALIGN GEN_BAD_BULK_ALIGN
#define tnd_bad_init gen_bad_init
#define tnd_bad_reset gen_bad_reset
#define tnd_bad_latency gen_bad_latency
int tnd_bad_process(gen_bad* s, const gen_bad_params* p, const double* x, double* out, uint32_t frames);
"#;

/// `WRONG` 0 passes the knobs on; 1 loses the enum of the second element of `eq`, 2 one element of `grid`.
/// 3 and 4 only change a value for a pair of distinct variants or a variant beyond the first five.
const KNOBS_TUNED_C: &str = r#"#include "tnd_bad.h"
#undef gen_bad_process
#include <stdlib.h>

int tnd_bad_process(gen_bad* s, const gen_bad_params* p, const double* x, double* out, uint32_t frames) {
  gen_bad_params q;
  if (p) {
    q = *p;
    if (atoi(getenv("WRONG")) == 1) q.eq[1].mode = 2;
    if (atoi(getenv("WRONG")) == 2) q.grid[1][0] = 3.0f;
    if (atoi(getenv("WRONG")) == 3 && q.eq[0].mode == 0 && q.eq[1].mode == 2) q.eq[0].mode = 1;
    if (atoi(getenv("WRONG")) == 4 && q.wide == 6) q.grid[1][0] = 9.0f;
    p = &q;
  }
  return gen_bad_process(s, p, x, out, frames);
}
"#;

/// §18.2: the harness is built for knobs in groups and enum knobs, the generated C agrees with the interpreter through it, and
/// the knobs that the harness gives to a tuned C are the fields of the public `<p>_params`.
#[test]
fn the_harness_runs_knobs_in_groups_and_enum_knobs() {
    let d = package("against_knobs", KNOBS);
    d.write("tnd_bad.h", KNOBS_TUNED_H);
    d.write("tnd_bad.c", KNOBS_TUNED_C);
    build(&d, &["dsp.bad=tnd_"]);
    compile(&d, "h", &["tnd_bad.c"]);
    let r = against(&d, "WRONG=0 ./h");
    assert_eq!(r.code, 0, "{}{}", r.stdout, r.stderr);
    for flow in ["mix", "flat", "bad"] {
        assert!(r.stdout.contains(&format!("flow dsp.{flow} ok")), "{}", r.stdout);
    }
    assert!(r.stdout.lines().last().unwrap().starts_with("3 passed, 0 failed"), "{}", r.stdout);
    for command in ["WRONG=1 ./h", "WRONG=2 ./h", "WRONG=3 ./h", "WRONG=4 ./h"] {
        let r = run(d.root(), &["test", "--target", "c", "--against", command, "--filter", "bad"]);
        assert_eq!(r.code, 1, "{command}: {}{}", r.stdout, r.stderr);
    }
}
