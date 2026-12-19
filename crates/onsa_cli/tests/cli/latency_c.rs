//! '_latency' of the C API of an exported flow with '@latency' (W10-08 U2/t; spec §11.6 "samples +| U32.trunc_sat_from(seconds * sample_rate)（積は F32 で計算し、ゼロ方向に切り捨て、和は U32 に飽和する）",
//! "_init は本体の init の後にこの値を…状態の隠れた欄に書き、reset は保つ。子として使う flow の欄は書かず、読まない", "宣言が無ければ遅れは 0 で、子の flow の宣言は合成しない"; §14.2 "_latency … 未初期化なら 0", the status 1 of
//! '_init' "状態は未初期化のまま"; S-576, S-588). By hand, never from an output: F32 products (0.7 at 44100 is 30870, 30869 in F64; 0.005 at 48000 is 240, 239 for the F32 value times 48000 in F64; at 96000 480, not 479), cut towards
//! zero (0.00011 at 44100 is 4.851: 4; at 96000 10.56: 10, which a rounding makes 11), the sum saturates. Built for 'strict' and 'strict-ftz'. Not asked: the wrapper (M10), the events (W10-07).

use std::process::Command;

use crate::package_header_files::{built, manifest, package};
use crate::test_support::Dir;

/// Compiles 'text' as C11 with 'target/<target>/<stem>.c', runs it (exit code 0) and gives what it printed.
fn run_c(d: &Dir, target: &str, stem: &str, text: &str) -> String {
    let (src, exe, include) = (d.file("run.c", text), d.path("run"), d.path(&format!("target/{target}")));
    let unit = format!("{include}/{stem}.c");
    let cc = Command::new("clang")
        .args(["-std=c11", "-O1", "-I", &include, &src, &unit, "-o", &exe])
        .output()
        .unwrap_or_else(|e| panic!("the C compiler 'clang' is needed: {e}"));
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the program");
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
    String::from_utf8_lossy(&ran.stdout).trim().to_string()
}

const CONSTS: &str =
    "pub const LOOK: U32 = 56\n\npub const HALF_SECOND: F32 = 0.5\n\npub fn twice(n: U32) -> U32 {\n  n * 2\n}\n";

/// 'child' has the attribute and is not exported; 'init_panics' has an 'init' input; 'report' computes in its body the value that its attribute declares; the twins differ only by the attribute.
const SOURCE: &str = r##"use consts
const SECS: F32 = 0.7
@latency(samples: 64) pub flow child(x: F32 at sample) -> F32 at sample { prev~(x) }
@export pub flow no_decl(x: F32 at sample) -> F32 at sample { x }
@export @latency(samples: 64) pub flow fixed(x: F32 at sample) -> F32 at sample { x }
@export @latency(seconds: 0.7) pub flow secs07(x: F32 at sample) -> F32 at sample { x }
@export @latency(seconds: 0.005) pub flow secs005(x: F32 at sample) -> F32 at sample { x }
@export @latency(seconds: 0.00011) pub flow cut(x: F32 at sample) -> F32 at sample { x }
@export @latency(samples: 100, seconds: 0.5) pub flow both(x: F32 at sample) -> F32 at sample { x }
@export @latency(samples: 4294967295, seconds: 0.005) pub flow sat_a(x: F32 at sample) -> F32 at sample { x }
@export @latency(seconds: 1.0e30) pub flow sat_b(x: F32 at sample) -> F32 at sample { x }
@export @latency(samples: consts.LOOK + consts.twice(4), seconds: consts.HALF_SECOND * 0.5) pub flow from_module(x: F32 at sample) -> F32 at sample { x }
@export pub flow parent_only(x: F32 at sample) -> F32 at sample { child~(x) }
@export @latency(samples: 8) pub flow own_not_sum(x: F32 at sample) -> F32 at sample { child~(x) }
@export @latency(samples: 64, seconds: SECS) pub flow report() -> U32 at sample { 64 +| U32.trunc_sat_from(SECS * sample_rate()) }
@export @latency(samples: 32) pub flow init_panics(x: F32 at sample, d: U32 at init) -> F32 at sample { prev~(x, F32.round_from(100 / d)) }
@export @latency(samples: 16, seconds: 0.001) pub flow twin_late(x: F32 at sample) -> F32 at sample { let y = x + prev~(^y)
  y }
@export pub flow twin_plain(x: F32 at sample) -> F32 at sample { let y = x + prev~(^y)
  y }
"##;

/// Per flow: 0 in the zeroed memory before 'init', the value after 'init' at 48000 (and after '_reset'), and the value of the rate of each new 'init'.
const PROGRAM: &str = r##"#include <stdint.h>
#include <stdio.h>
#include "lt_lat.h"
static int bad = 0;
static void need(int ok, const char* flow, const char* what) {
  if (!ok) { printf("%s: %s\n", flow, what); bad++; }
}
#define AT(p, P, e48, e44, e96) \
  do { \
    static union { double d; void* q; unsigned char b[LT_##P##_SIZE + 1]; } m; \
    lt_##p* s = (lt_##p*)m.b; \
    need(lt_##p##_latency(s) == 0u, #p, "before init"); \
    need(lt_##p##_init(s, 0, 48000.0f) == 0 && lt_##p##_latency(s) == (uint32_t)(e48), #p, "at 48000"); \
    lt_##p##_reset(s); \
    need(lt_##p##_latency(s) == (uint32_t)(e48), #p, "after reset"); \
    need(lt_##p##_init(s, 0, 44100.0f) == 0 && lt_##p##_latency(s) == (uint32_t)(e44), #p, "at 44100"); \
    need(lt_##p##_init(s, 0, 96000.0f) == 0 && lt_##p##_latency(s) == (uint32_t)(e96), #p, "at 96000"); \
  } while (0)
int main(void) {
  static union { double d; void* q; unsigned char b[LT_REPORT_SIZE + 1]; } rm;
  static union { double d; void* q; unsigned char b[LT_INIT_PANICS_SIZE + 1]; } pm;
  static union { double d; void* q; unsigned char b[LT_TWIN_LATE_SIZE + 1]; } am;
  static union { double d; void* q; unsigned char b[LT_TWIN_PLAIN_SIZE + 1]; } bm;
  lt_report* r = (lt_report*)rm.b;
  lt_init_panics* p = (lt_init_panics*)pm.b;
  lt_init_panics_config c;
  lt_twin_late* ta = (lt_twin_late*)am.b;
  lt_twin_plain* tb = (lt_twin_plain*)bm.b;
  const float rates[3] = {48000.0f, 44100.0f, 96000.0f};
  const uint32_t want[3] = {33664u, 30934u, 67264u};
  const float in[4] = {1.0f, 2.0f, 3.0f, 4.0f}, sums[4] = {1.0f, 3.0f, 6.0f, 10.0f};
  float oa[4], ob[4];
  uint32_t out = 0;
  int i;
  AT(no_decl, NO_DECL, 0, 0, 0);
  AT(fixed, FIXED, 64, 64, 64);
  AT(secs07, SECS07, 33600, 30870, 67200);
  AT(secs005, SECS005, 240, 220, 480);
  AT(cut, CUT, 5, 4, 10);
  AT(both, BOTH, 24100, 22150, 48100);
  AT(sat_a, SAT_A, 4294967295u, 4294967295u, 4294967295u);
  AT(sat_b, SAT_B, 4294967295u, 4294967295u, 4294967295u);
  AT(from_module, FROM_MODULE, 12064, 11089, 24064);
  AT(parent_only, PARENT_ONLY, 0, 0, 0);
  AT(own_not_sum, OWN_NOT_SUM, 8, 8, 8);
  /* The body computes the declared value: 64 + 0.7 * rate (33664, 30934, 67264), the output of 'process' is the value of '_latency', also after '_reset'. */
  for (i = 0; i < 3; i++) {
    need(lt_report_init(r, 0, rates[i]) == 0 && lt_report_process(r, &out, 1) == 0, "report", "init and process");
    need(out == want[i] && out == lt_report_latency(r), "report", "body and latency");
    lt_report_reset(r);
    need(lt_report_process(r, &out, 1) == 0 && out == want[i] && lt_report_latency(r) == want[i], "report", "after reset");
  }
  /* A panic of 'init' leaves the state uninitialized (0); a good 'init' after it writes the value. */
  c.d = 0u;
  need(lt_init_panics_init(p, 0, &c, 48000.0f) == 1 && lt_init_panics_latency(p) == 0u, "init_panics", "panic");
  c.d = 4u;
  need(lt_init_panics_init(p, 0, &c, 48000.0f) == 0 && lt_init_panics_latency(p) == 32u, "init_panics", "good init");
  /* The attribute changes no value: the running sums of the twins are the same. */
  need(lt_twin_late_init(ta, 0, 48000.0f) == 0 && lt_twin_plain_init(tb, 0, 48000.0f) == 0, "twin", "init");
  need(lt_twin_late_process(ta, in, oa, 4) == 0 && lt_twin_plain_process(tb, in, ob, 4) == 0, "twin", "process");
  for (i = 0; i < 4; i++) need(oa[i] == sums[i] && ob[i] == sums[i], "twin", "values");
  need(lt_twin_late_latency(ta) == 64u && lt_twin_plain_latency(tb) == 0u, "twin", "latency");
  if (bad == 0) printf("ok\n");
  return 0;
}
"##;

fn targets() -> String {
    [("s", "strict"), ("f", "strict-ftz")]
        .iter()
        .map(|(t, fp)| {
            format!(
                "\n[targets.{t}]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nfp = \"{fp}\"\nprovides = []\n"
            )
        })
        .collect()
}

/// §11.6, §14.2, S-576, S-588: the program reads '_latency' of each flow and finds the value that the text gives, on both targets.
#[test]
fn the_latency_of_the_c_api_is_the_value_of_the_declaration_at_the_rate_of_init() {
    let d = package(
        "latency_c",
        &manifest("lat", Some("lt_"), &targets()),
        &[("main.onsa", SOURCE), ("consts.onsa", CONSTS)],
    );
    for target in ["s", "f"] {
        built(&d, target);
        assert_eq!(run_c(&d, target, "lt_lat", PROGRAM), "ok", "target {target}");
    }
}
