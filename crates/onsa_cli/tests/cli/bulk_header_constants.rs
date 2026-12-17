//! The constants of the C header with a `@mem(bulk)` delay (W9-06 U1/t; spec §12.4, §14.2; S-1376). By hand, no golden (64-bit host: a pointer is 8 bytes, 32-bit: 4). A state is `_bulk` (the pointer, if the bulk
//! area is not empty), the `let` fields, `_poisoned` and `_initialized` (a byte each), each at its alignment, rounded to the largest; `delay~(x, N)` is `buf: [T; N]` and `w: U32`, and only `buf` goes to bulk;
//! a sub-instance is the state of its flow as it is alone, a `par~` replica has no pointer. tap (N 2, F32): off 8 + 4 + 2 = 14 -> 16 (align 4); on _bulk 8 + 4 + 2 -> 16 (align 8), bulk 8 (align 4). dry (unmarked): 16, 4, 0, 1. pair: on 8 + 2 * 16 + 2 = 42 -> 48, bulk 16; off 2 * 16 + 2 = 34 -> 36. quad: on 8 + 4 * 16 + 2 = 74 -> 80, bulk 32; off 66 -> 68. echo: (96000 + 1) * 4 = 384004. saws: a `par~` with no mark: 0, 1.
//! wide (F64, N 3): on 8 + 4 + 2 -> 16, bulk 24 (align 8); off 24 + 4 + 2 = 30 -> 32; 32-bit on: 4 + 4 + 2 = 10 -> 12 (align 4), bulk 24 (align 8); tap 32-bit: 12, 4, 8, 4. A target with no `bulk` or `bulk = false`: 0 and 1.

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
