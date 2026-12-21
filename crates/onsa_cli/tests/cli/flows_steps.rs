//! The inner points of `onsa test --flows` are the points of the step (spec 18.2, 11.7 "値の段"; S-1474; M10-02 U1/t): the points are
//! `min + k * step` worked out in decimal and rounded to the type, not the sum in the type. A flow here panics when its parameter has
//! another value than the ones 18.2 allows, so `ok` says that every value was one of them. The second test says that the check is not
//! empty: a flow that allows the ends only fails.

use crate::test_support;

use test_support::*;

fn package(tag: &str, source: &str) -> Dir {
    let d = Dir::bare(tag);
    d.write("onsa.toml", "[package]\nname = \"demo\"\nedition = \"2026\"\n");
    d.write("m.onsa", source);
    d
}

/// `level`: the F32 point k / 10 of -60.0 + i * 0.1 (the division of two exact F32 is the decimal point rounded once), or the written
/// default 0.25, which is off the points (18.2 takes `default` as written). `fine`: the same in F64. `odd`: 1, 3, .., 15, or the
/// written `max` 16, which 18.2 takes as written.
const POINTS: &str = r#"rt fn check_point(ok: Bool) -> F32 {
  if ok { 0.5 } else { panic("off the points") }
}

rt fn in_tenths(v: F32) -> Bool {
  let k = I32.trunc_sat(v * 10.0 + 600.5) - 600
  F32.from(k) / 10.0 == v
}

rt fn in_tenths_f64(v: F64) -> Bool {
  let k = U32.trunc_sat(v * 10.0 + 0.5)
  (k as F64) / 10.0 == v
}

@export
pub flow level(@param(min: -60.0, max: 12.0, step: 0.1, default: 0.25) g: F32 at param) -> F32 at sample {
  check_point(g == 0.25 || in_tenths(g))
}

@export
pub flow fine(@param(min: 0.0, max: 100.0, step: 0.1, default: 0.0) g: F64 at param) -> F32 at sample {
  check_point(in_tenths_f64(g))
}

@export
pub flow odd(@param(min: 1, max: 16, step: 2, default: 1) n: U8 at param) -> F32 at sample {
  check_point(n % 2 == 1 || n == 16)
}

// The only step is the minimum. Scaling it by 10^14 rounds down to 10^16 in F64.
@export
pub flow bottom(@param(min: 100.00000000000001, max: 100.5, step: 1.0, default: 100.00000000000001) g: F64 at param) -> F32 at sample {
  check_point(g == 100.00000000000001 || g == 100.5)
}
"#;

#[test]
fn the_inner_points_of_a_step_are_the_decimal_points() {
    let d = package("flows_steps", POINTS);
    let out = run(d.root(), &["test", "--flows", &d.arg()]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    for flow in ["m.level", "m.fine", "m.odd", "m.bottom"] {
        let line = format!("flow {flow} ok");
        assert!(out.stdout.lines().any(|l| l == line), "no line {line:?}: {}", out.stdout);
    }
}

#[test]
fn the_inner_points_are_taken() {
    let d = package(
        "flows_inner",
        r#"rt fn check_point(ok: Bool) -> F32 {
  if ok { 0.5 } else { panic("off the ends") }
}

@export
pub flow inner(@param(min: 0.0, max: 1.0, step: 0.001, default: 0.0) g: F32 at param) -> F32 at sample {
  check_point(g == 0.0 || g == 1.0)
}
"#,
    );
    let out = run(d.root(), &["test", "--flows", &d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.lines().any(|l| l.starts_with("flow m.inner failed at ")), "{}", out.stdout);
}
