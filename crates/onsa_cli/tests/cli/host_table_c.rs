//! The table of `@host` and the defaults of `Params` in the C API of an exported flow (W10-08 U1/t; spec §14.2 `onsa_host_info`, "`@host` の入力は `_param_info` に入れない", `<p>_params_default`; §11.7 the defaults of the
//! kinds: tempo 120.0, beat 0.0, bar_start 0.0, sig_num 4, sig_den 4; S-575, S-587; W10-08 D2: the rows are in the order of the fields of `Params`). By hand from the text. The pass of a value is in tests/host/host_params_c.onsa.

use std::process::Command;

use crate::package_header_files::{SRC_TARGET, built, compiles_in_c99_and_cpp11, manifest, package};
use crate::test_support::Dir;

/// Compiles `text` as C11 with `target/src/<stem>.c`, runs it (exit code 0) and gives what it printed.
fn run_c(d: &Dir, stem: &str, text: &str) -> String {
    let (src, exe, include) = (d.file("run.c", text), d.path("run"), d.path("target/src"));
    let cc = Command::new("clang")
        .args(["-std=c11", "-I", &include, &src, &format!("{include}/{stem}.c"), "-o", &exe])
        .output()
        .expect("clang");
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the program");
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
    String::from_utf8_lossy(&ran.stdout).trim().to_string()
}

/// Two `@param` inputs (`level`, `steps`) and five `@host` inputs (`pos`, `num`, `bpm`, `den`, `bar`), mixed.
const SOURCE: &str = "@export
pub flow beats(x: F64 at sample, @param(min: 0.0, max: 1.0, default: 0.25) level: F32 at param, @host(beat) pos: F64 at param, @host(sig_num) num: U16 at param, @param(min: 0, max: 100, default: 2) steps: I32 at param, @host(tempo) bpm: F64 at param, @host(sig_den) den: U16 at param, @host(bar_start) bar: F64 at param) -> F64 at sample {
  x * bpm + pos - bar
}
";

const TABLE_C: &str = r##"#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "ht_hosts.h"
#include "ht_hosts.h"

static int bad = 0;
#define NEED(c) do { if (!(c)) { printf("fail: %s\n", #c); bad++; } } while (0)
#define OFF(f) ((uint32_t)offsetof(ht_beats_params, f))
#define HOST(i, n, k, f) NEED(h[i].name != NULL && strcmp(h[i].name, n) == 0 && h[i].kind == k && h[i].offset == OFF(f))

int main(void) {
  const onsa_host_info* h = ht_beats_host_info;
  const onsa_param_info* p = ht_beats_param_info;
  ht_beats_params d;
  NEED(HT_BEATS_HOST_COUNT == 5 && HT_BEATS_PARAM_COUNT == 2);
  if (bad != 0) return 0;
  HOST(0, "pos", ONSA_HOST_BEAT, pos);
  HOST(1, "num", ONSA_HOST_SIG_NUM, num);
  HOST(2, "bpm", ONSA_HOST_TEMPO, bpm);
  HOST(3, "den", ONSA_HOST_SIG_DEN, den);
  HOST(4, "bar", ONSA_HOST_BAR_START, bar);
  NEED(p[0].name != NULL && strcmp(p[0].name, "level") == 0 && p[0].offset == OFF(level));
  NEED(p[1].name != NULL && strcmp(p[1].name, "steps") == 0 && p[1].offset == OFF(steps));
  memset(&d, 0xA5, sizeof d);
  ht_beats_params_default(&d);
  NEED(d.level == 0.25f && d.steps == 2);
  NEED(d.bpm == 120.0 && d.pos == 0.0 && d.bar == 0.0 && d.num == 4 && d.den == 4);
  if (bad == 0) printf("ok\n");
  return 0;
}
"##;

/// §14.2, §11.7, D2: the program of the host finds the five rows of `beats` in the order of the fields of `Params` with their kinds and offsets, only the two `@param` rows in `_param_info`, and the defaults written
/// into fields that were filled with 0xA5 (the default of a `@param` is its `default`, of a `@host` the default of its kind); the header is read by C99 and C++11 with `-pedantic -Werror`.
#[test]
fn the_table_of_hosts_has_the_kinds_the_offsets_and_the_defaults() {
    let d = package("host_table", &manifest("hosts", Some("ht_"), SRC_TARGET), &[("main.onsa", SOURCE)]);
    built(&d, "src");
    compiles_in_c99_and_cpp11(&d, "src", TABLE_C);
    assert_eq!(run_c(&d, "ht_hosts", TABLE_C), "ok");
}
