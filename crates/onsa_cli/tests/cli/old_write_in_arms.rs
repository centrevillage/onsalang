//! M11-02 U2/t (R-656, the second shape): a flow chooses with `if` or `match` whether to keep the old value of a delay or
//! to write it through a function. A compiler that writes into the place of the state (§12.7 allows it only when the result
//! stays the same) must give the same values and the same failure.
//!
//! The `span` and the `calls` of the panics (§3.5, §18.1): only the taken arm is evaluated, the condition comes before the
//! arm, the arguments come before the call, and the flow body is evaluated from the top (§11.3). The write is `n[i] = x`
//! in `put`; its panic is at the target `n[i]`. The same shapes as `tests/host/old_write_in_arms_panics_c.onsa`, which
//! sees only the line; here the functions are in another module. The input of a flow is a code of the indices:
//! c = i + 100 * j + 10000 * s; 64 is out of range.

use crate::test_support;

use test_support::*;

const RING: &str = r#"pub const N: U32 = 64

pub struct Line: Default {
  buf: [U32; N],
  w: U32,
}

pub enum Cmd {
  Hold,
  At(U32),
}

pub rt fn put(m: [U32; N], i: U32, x: U32) -> [U32; N] {
  var n = m
  n[i] = x
  n
}

pub rt fn get(m: [U32; N], i: U32) -> U32 {
  m[i]
}

pub rt fn put_at(l: Line, i: U32, x: U32) -> Line {
  var n = l
  n.buf[i] = x
  n.w = n.w +% 1
  n
}

pub rt fn cmd(s: U32, i: U32) -> Cmd {
  if s == 0 { Cmd.Hold } else { Cmd.At(i) }
}
"#;

const SRC: &str = r#"use ring.{N, Line, Cmd, put, get, put_at, cmd}

flow p_if(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let s = c / 10000
  let old: [U32; N] = prev~(^new)
  let new = if s == 0 { old } else { put(old, i, c) }
  new[0]
}

flow p_swapped(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let s = c / 10000
  let old: [U32; N] = prev~(^new)
  let new = if s != 0 { put(old, i, c) } else { old }
  new[0]
}

flow p_match(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let s = c / 10000
  let old: [U32; N] = prev~(^new)
  let new = match s {
    0 => old,
    1 => put(old, i, c),
    _ => put(old, j, c),
  }
  new[0]
}

flow p_nested(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let s = c / 10000
  let old: [U32; N] = prev~(^new)
  let new = if s == 0 {
    old
  } else if s == 1 {
    put(old, i, c)
  } else {
    put(old, j, c)
  }
  new[0]
}

flow p_bind(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let s = c / 10000
  let old: [U32; N] = prev~(^new)
  let new = match cmd(s, i) {
    Cmd.Hold => old,
    Cmd.At(k) => put(old, k, c),
  }
  new[0]
}

flow p_field(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let s = c / 10000
  let old: Line = prev~(^line)
  let line = if s == 0 { old } else { put_at(old, i, c) }
  line.buf[0]
}

flow p_cond(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let old: [U32; N] = prev~(^new)
  let new = if get(old, j) != 0 { old } else { put(old, i, c) }
  new[0]
}

flow p_cond_direct(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let old: [U32; N] = prev~(^new)
  let new = if old[j] != 0 { old } else { put(old, i, c) }
  new[0]
}

flow p_after(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let s = c / 10000
  let old: [U32; N] = prev~(^new)
  let new = if s == 0 { old } else { put(old, i, c) }
  let y = get(old, j)
  y + new[0]
}

flow p_after_match(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let s = c / 10000
  let old: [U32; N] = prev~(^new)
  let new = match s {
    0 => old,
    _ => put(old, i, c),
  }
  let y = old[j]
  y + new[0]
}

flow p_arg(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let s = c / 10000
  let old: [U32; N] = prev~(^new)
  let new = if s == 0 { old } else { put(old, i, get(old, j)) }
  new[0]
}

flow p_elem(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let old: [U32; N] = prev~(^new)
  let new = put(old, i, c)
  let y: U32 = match old[j] {
    0 => 5,
    _ => 7,
  }
  y + new[0]
}

flow p_between(c: U32 at sample) -> U32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let s = c / 10000
  let old: [U32; N] = prev~(^new)
  let new = put(old, i, c)
  let q: U32 = match s {
    0 => 0,
    _ => 1000 / (s - 1),
  }
  let r = get(old, j)
  q + r + new[0]
}

test "p_if write" {
  let c: [U32; 2] = [10000, 10064]
  let o = p_if.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_swapped write" {
  let c: [U32; 2] = [10000, 10064]
  let o = p_swapped.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_match arm 1" {
  let c: [U32; 2] = [10000, 10064]
  let o = p_match.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_match arm 2" {
  let c: [U32; 2] = [10000, 26400]
  let o = p_match.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_nested arm 1" {
  let c: [U32; 2] = [10000, 10064]
  let o = p_nested.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_nested arm 2" {
  let c: [U32; 2] = [10000, 26400]
  let o = p_nested.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_bind write" {
  let c: [U32; 2] = [10000, 10064]
  let o = p_bind.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_field write" {
  let c: [U32; 2] = [10000, 10064]
  let o = p_field.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_cond read" {
  let c: [U32; 2] = [10000, 6400]
  let o = p_cond.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_cond both" {
  let c: [U32; 2] = [10000, 6464]
  let o = p_cond.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_cond_direct read" {
  let c: [U32; 2] = [10000, 6400]
  let o = p_cond_direct.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_cond_direct both" {
  let c: [U32; 2] = [10000, 6464]
  let o = p_cond_direct.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_after read" {
  let c: [U32; 2] = [10000, 16400]
  let o = p_after.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_after read, kept" {
  let c: [U32; 2] = [10000, 6400]
  let o = p_after.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_after both" {
  let c: [U32; 2] = [10000, 16464]
  let o = p_after.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_after_match read" {
  let c: [U32; 2] = [10000, 16400]
  let o = p_after_match.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_after_match both" {
  let c: [U32; 2] = [10000, 16464]
  let o = p_after_match.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_arg write" {
  let c: [U32; 2] = [10000, 10064]
  let o = p_arg.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_arg read" {
  let c: [U32; 2] = [10000, 16400]
  let o = p_arg.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_arg both" {
  let c: [U32; 2] = [10000, 16464]
  let o = p_arg.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_elem read" {
  let c: [U32; 2] = [10000, 6400]
  let o = p_elem.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_elem both" {
  let c: [U32; 2] = [10000, 6464]
  let o = p_elem.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_between division" {
  let c: [U32; 2] = [0, 16400]
  let o = p_between.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_between read" {
  let c: [U32; 2] = [0, 26400]
  let o = p_between.render(c, 8.0)
  assert o.out[0] == 0
}

test "p_between write" {
  let c: [U32; 2] = [0, 6464]
  let o = p_between.render(c, 8.0)
  assert o.out[0] == 0
}
"#;

/// A position of one line: (line, column, end column).
type At = (u64, u64, u64);

#[test]
fn a_panic_around_a_write_in_an_arm_is_reported_where_the_written_order_reports_it() {
    let d = Dir::pkg("old_write_in_arms");
    d.write("ring.onsa", RING);
    d.write("m.onsa", SRC);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let at = |file: &str, (line, col, end_col): At| span(file, line, col, line, end_col);
    // The test, the file and the place of the `span` of the failure, and each of `calls` (all in m.onsa).
    let cases: [(&str, &str, At, &[At]); 25] = [
        ("p_if write", "ring.onsa", (15, 3, 7), &[(7, 38, 52), (142, 11, 30)]),
        ("p_swapped write", "ring.onsa", (15, 3, 7), &[(15, 25, 39), (148, 11, 35)]),
        ("p_match arm 1", "ring.onsa", (15, 3, 7), &[(26, 10, 24), (154, 11, 33)]),
        ("p_match arm 2", "ring.onsa", (15, 3, 7), &[(27, 10, 24), (160, 11, 33)]),
        ("p_nested arm 1", "ring.onsa", (15, 3, 7), &[(40, 5, 19), (166, 11, 34)]),
        ("p_nested arm 2", "ring.onsa", (15, 3, 7), &[(42, 5, 19), (172, 11, 34)]),
        ("p_bind write", "ring.onsa", (15, 3, 7), &[(53, 18, 32), (178, 11, 32)]),
        ("p_field write", "ring.onsa", (25, 3, 11), &[(62, 39, 56), (184, 11, 33)]),
        ("p_cond read", "ring.onsa", (20, 3, 7), &[(70, 16, 27), (190, 11, 32)]),
        ("p_cond both", "ring.onsa", (20, 3, 7), &[(70, 16, 27), (196, 11, 32)]),
        ("p_cond_direct read", "m.onsa", (78, 16, 22), &[(202, 11, 39)]),
        ("p_cond_direct both", "m.onsa", (78, 16, 22), &[(208, 11, 39)]),
        ("p_after read", "ring.onsa", (20, 3, 7), &[(88, 11, 22), (214, 11, 33)]),
        ("p_after read, kept", "ring.onsa", (20, 3, 7), &[(88, 11, 22), (220, 11, 33)]),
        ("p_after both", "ring.onsa", (15, 3, 7), &[(87, 38, 52), (226, 11, 33)]),
        ("p_after_match read", "m.onsa", (101, 11, 17), &[(232, 11, 39)]),
        ("p_after_match both", "ring.onsa", (15, 3, 7), &[(99, 10, 24), (238, 11, 39)]),
        ("p_arg write", "ring.onsa", (15, 3, 7), &[(110, 38, 62), (244, 11, 31)]),
        ("p_arg read", "ring.onsa", (20, 3, 7), &[(110, 50, 61), (250, 11, 31)]),
        ("p_arg both", "ring.onsa", (20, 3, 7), &[(110, 50, 61), (256, 11, 31)]),
        ("p_elem read", "m.onsa", (119, 22, 28), &[(262, 11, 32)]),
        ("p_elem both", "ring.onsa", (15, 3, 7), &[(118, 13, 27), (268, 11, 32)]),
        ("p_between division", "m.onsa", (134, 10, 24), &[(274, 11, 35)]),
        ("p_between read", "ring.onsa", (20, 3, 7), &[(136, 11, 22), (280, 11, 35)]),
        ("p_between write", "ring.onsa", (15, 3, 7), &[(131, 13, 27), (286, 11, 35)]),
    ];
    for (name, file, want, calls) in cases {
        let f = failure_of(record(&doc, "m", name));
        assert_eq!(str_of(f, "kind"), "panic", "{name}: {f}");
        assert_eq!(span_of(&f["span"]), at(file, want), "{name}: {f}");
        let got: Vec<_> = array_of(f, "calls").iter().map(|c| span_of(&c["span"])).collect();
        let want: Vec<_> = calls.iter().map(|&c| at("m.onsa", c)).collect();
        assert_eq!(got, want, "{name}: {f}");
    }
}
