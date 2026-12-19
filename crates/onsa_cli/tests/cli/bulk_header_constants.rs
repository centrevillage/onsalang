//! The constants of the C header with a `@mem(bulk)` delay (W9-06 U1/t; spec §12.4, §14.2; S-1376). By hand, no golden (64-bit host: a pointer is 8 bytes, 32-bit: 4). A state is `_bulk` (the pointer, if the bulk
//! area is not empty), the `let` fields, `_poisoned` and `_initialized` (a byte each), each at its alignment, rounded to the largest; `delay~(x, N)` is `buf: [T; N]` and `w: U32`, and only `buf` goes to bulk;
//! a sub-instance is the state of its flow as it is alone, a `par~` replica has no pointer. tap (N 2, F32): off 8 + 4 + 2 = 14 -> 16 (align 4); on _bulk 8 + 4 + 2 -> 16 (align 8), bulk 8 (align 4). dry (unmarked): 16, 4, 0, 1. pair: on 8 + 2 * 16 + 2 = 42 -> 48, bulk 16; off 2 * 16 + 2 = 34 -> 36. quad: on 8 + 4 * 16 + 2 = 74 -> 80, bulk 32; off 66 -> 68. echo: (96000 + 1) * 4 = 384004. saws: a `par~` with no mark: 0, 1.
//! wide (F64, N 3): on 8 + 4 + 2 -> 16, bulk 24 (align 8); off 24 + 4 + 2 = 30 -> 32; 32-bit on: 4 + 4 + 2 = 10 -> 12 (align 4), bulk 24 (align 8); tap 32-bit: 12, 4, 8, 4. A target with no `bulk` or `bulk = false`: 0 and 1.

use std::process::Command;

use crate::test_support::{Dir, run};

const MANIFEST: &str = "[package]\nname = \"hdr\"\nedition = \"2026\"\n\n[export]\nprefix = \"bh_\"\n\n\
[targets.plain]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n\n\
[targets.off]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n\n[targets.off.memory]\nbulk = false\n\n\
[targets.bulk]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n\n[targets.bulk.memory]\nbulk = true\n\n\
[targets.thumb]\nkind = \"source\"\nlang = \"c\"\nplatform = \"thumbv7em-none-eabihf\"\n\n[targets.thumb.memory]\nbulk = true\n";
const FLOWS: &str = "\
flow saw(f0: F32 at block) -> F32 at sample {
  let p = prev~(^p) + f0
  p
}
@export
pub flow tap(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 2)
  d
}
@export
pub flow dry(x: F32 at sample) -> F32 at sample {
  let d = delay~(x, 2)
  d
}
@export
pub flow pair(x: F32 at sample) -> F32 at sample {
  let a = tap~(x)
  let b = tap~(x)
  a + b
}
@export
pub flow quad(x: F32 at sample) -> F32 at sample {
  let ys = par~ i in 0 ..< 4 { tap~(x) }
  ys[0] + ys[1] + ys[2] + ys[3]
}
@export
pub flow echo(x: F32 at sample, @param(min: 0.01, max: 1.0, default: 0.3) time: F32 at block) -> F32 at sample {
  @mem(bulk) let line = vdelay~(^y, time * sample_rate(), 96000)
  let y = x + 0.5 * line
  y
}
@export
pub flow saws(@param(min: 20.0, max: 2000.0, default: 110.0) f0: F32 at block) -> F32 at sample {
  let ys = par~ i in 0 ..< 4 { saw~(f0) }
  ys[0] + ys[1] + ys[2] + ys[3]
}
@export
pub flow wide(x: F64 at sample) -> F64 at sample {
  @mem(bulk) let d = delay~(x, 3)
  d
}
";

const OFF: &str = "tap 16 4 0 1\ndry 16 4 0 1\npair 36 4 0 1\nquad 68 4 0 1\necho - - 0 1\nsaws - - 0 1\nwide 32 8 0 1";
const BULK: &str =
    "tap 16 8 8 4\ndry 16 4 0 1\npair 48 8 16 4\nquad 80 8 32 4\necho - - 384004 4\nsaws - - 0 1\nwide 16 8 24 8";
const THUMB: &str = "tap 12 4 8 4\nwide 12 4 24 8";

fn define(h: &str, name: &str) -> u64 {
    let line = h
        .lines()
        .find(|l| l.split_whitespace().take(2).eq(["#define", name]))
        .unwrap_or_else(|| panic!("{name} is not defined:\n{h}"));
    let v = line.split_whitespace().nth(2).unwrap_or("").trim_end_matches(['u', 'U', 'l', 'L']);
    v.parse().unwrap_or_else(|_| panic!("the value of {name} is not a number: {line}"))
}

#[test]
fn the_header_constants_follow_the_layout_of_12_4() {
    let dir = Dir::bare("bulk_header_constants");
    dir.write("onsa.toml", MANIFEST);
    dir.write("main.onsa", FLOWS);
    for (target, rows) in [("plain", OFF), ("off", OFF), ("bulk", BULK), ("thumb", THUMB)] {
        let out = run(dir.root(), &["build", "--target", target]);
        assert_eq!(out.code, 0, "build {target}: {}{}", out.stdout, out.stderr);
        let mut h = String::new();
        for e in std::fs::read_dir(dir.root().join("target").join(target)).expect("the target directory") {
            let p = e.expect("an entry").path();
            let n = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if n.starts_with("bh_") && n.ends_with(".h") {
                h.push_str(&std::fs::read_to_string(&p).expect("a header"));
            }
        }
        for row in rows.lines() {
            let f: Vec<&str> = row.split(' ').collect();
            let p = format!("BH_{}", f[0].to_uppercase());
            for (what, v) in ["SIZE", "ALIGN", "BULK_SIZE", "BULK_ALIGN"].into_iter().zip(&f[1..]) {
                if *v != "-" {
                    assert_eq!(
                        define(&h, &format!("{p}_{what}")),
                        v.parse::<u64>().unwrap(),
                        "{target}: {} {what}",
                        f[0]
                    );
                }
            }
        }
    }
}

const BROKEN: &str = "\
@export
pub flow brk(x: F32 at sample, n: U32 at init) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 4, 0.25)
  let k = 100 / n
  d + F32.round_from(k)
}
";

/// Fills the two regions with 0xAA and prints: the result of an `init` that panics and the bytes not 0 in each region after it, that of `process`
/// on the instance and its output, and the same two of a second `init` that does not panic.
const DRIVER: &str = r#"#include <stdio.h>
#include <string.h>
#include "bh_hdr.h"
static _Alignas(16) unsigned char mem[BH_BRK_SIZE], bulk[BH_BRK_BULK_SIZE];
static int nonzero(const unsigned char* p, size_t n) { int c = 0; while (n--) c += *p++ != 0; return c; }
int main(void) {
  memset(mem, 0xAA, sizeof mem);
  memset(bulk, 0xAA, sizeof bulk);
  bh_brk* s = (bh_brk*)mem;
  float x = 1.0f, y = 7.0f, z = 7.0f;
  bh_brk_config c0 = { 0 }, c4 = { 4 };
  int r1 = bh_brk_init(s, bulk, &c0, 8.0f);
  int fast_left = nonzero(mem, sizeof mem), bulk_left = nonzero(bulk, sizeof bulk);
  int r2 = bh_brk_process(s, &x, &y, 1);
  int r3 = bh_brk_init(s, bulk, &c4, 8.0f);
  int r4 = bh_brk_process(s, &x, &z, 1);
  printf("%d %d %d | %d %g | %d %d %g\n", r1, fast_left, bulk_left, r2, y, r3, r4, z);
  return 0;
}
"#;

/// §14.2 "`init` の中の panic は … 1 を返し、状態をゼロで埋めて未初期化の印を付ける": the state is both regions (§12.4). `100 / 0` panics: 1, no byte left in
/// either region; `process` gives 1 and 0. A second `init` (`100 / 4`) gives 0, and the first frame is the stored 0.25 + 25. The value of the `init` input `n` is the field of the config that `init` takes
/// by pointer (§14.2, W10-02 U2b).
#[test]
fn a_panic_in_init_zeroes_both_regions() {
    let dir = Dir::bare("bulk_init_panic");
    dir.write("onsa.toml", &MANIFEST.replace("platform = \"host\"\n", "platform = \"host\"\npanic = \"poison\"\n"));
    dir.write("main.onsa", BROKEN);
    let out = run(dir.root(), &["build", "--target", "bulk"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let src = dir.file("drv.c", DRIVER);
    let (exe, host, unit) = (dir.path("drv"), dir.path("target/bulk"), dir.path("target/bulk/bh_hdr.c"));
    let cc = Command::new("clang")
        .args(["-std=c11", "-O1", "-I", &host, &src, &unit, "-o", &exe])
        .output()
        .unwrap_or_else(|e| panic!("the C compiler `clang` is needed: {e}"));
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the driver");
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "1 0 0 | 1 0 | 0 0 25.25", "{ran:?}");
}

/// §14.2 ("`_new` は状態と bulk の領域を確保して `_init` を呼び…失敗したら NULL"): an `init` that panics (`100 / 0`, the config `{ 0 }`) fails `_new` after it has allocated both regions: NULL, and both are freed.
#[test]
fn new_with_an_init_that_panics_frees_both_regions() {
    let dir = Dir::bare("bulk_new_init_panic");
    let poison = MANIFEST.replace("platform = \"host\"\n", "platform = \"host\"\npanic = \"poison\"\n");
    dir.write("onsa.toml", &poison.replace("[targets.bulk]", "[targets.bulk]\nprovides = [\"Alloc\"]"));
    dir.write("main.onsa", BROKEN);
    let out = run(dir.root(), &["build", "--target", "bulk"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let src = dir.file(
        "drv.c",
        r#"#include <stdio.h>
#include <stdlib.h>
static int allocs, frees;
static void* counted_malloc(size_t n) { void* p = malloc(n); if (p) ++allocs; return p; }
static void counted_free(void* p) { if (p) ++frees; free(p); }
#define malloc counted_malloc
#define free counted_free
#include "bh_hdr.c"
int main(void) {
  bh_brk_config c0 = { 0 };
  bh_brk* s = bh_brk_new(&c0, 48000.0f);
  printf("%d %d %d\n", s == NULL, allocs, frees);
  return 0;
}
"#,
    );
    let exe = dir.path("drv");
    let cc = Command::new("clang")
        .args(["-std=c11", "-I", &dir.path("target/bulk"), &src, "-o", &exe])
        .output()
        .expect("run clang");
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the driver");
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "1 2 2", "{ran:?}");
}
