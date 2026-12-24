//! M11-02 U1/t (R-656, R-667): the position and the `calls` of a panic in a flow that writes the
//! old value of a delay through a function and reads the old value after that. A compiler that reads
//! the old value before the write (§12.7 allows it only when the result stays the same) must report
//! the same failure: the first expression that panics in the order of evaluation (§3.5), with the
//! calls from it to the body of the test, from the inside out (§18.1). The write is `n[i] = x` in
//! `put`; its panic is at the target `n[i]` (R-185). The same shapes as
//! `tests/host/old_read_after_write_panics_c.onsa`, which sees only the line.
//! The input of a flow is a code of the indices: c = i + 100 * j (and + 10000 * k); 64 is out of
//! range.

use crate::test_support;

use test_support::*;

const SRC: &str = r#"const N: U32 = 64

struct Line: Default {
  buf: [F32; N],
  w: U32,
}

rt fn put(m: [F32; N], i: U32, x: F32) -> [F32; N] {
  var n = m
  n[i] = x
  n
}

rt fn get(m: [F32; N], i: U32) -> F32 {
  m[i]
}

rt fn get2(m: [F32; N], i: U32) -> F32 {
  get(m, i)
}

rt fn put_at(l: Line, i: U32, x: F32) -> Line {
  var n = l
  n.buf[i] = x
  n
}

rt fn mix(a: [F32; N], b: [F32; N], i: U32) -> F32 {
  a[i] +
    100.0 * b[i]
}

rt fn get_of[T: Copy](m: [T; N], i: U32) -> T {
  m[i]
}

flow p_get(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = c / 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  get(old, j)
}

flow p_direct(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = c / 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  old[j]
}

flow p_field(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = c / 100
  let old: Line = prev~(^line)
  let line = put_at(old, i, F32.from(c))
  old.buf[j]
}

flow p_two(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let k = c / 10000
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  (old[j] +
    1000.0 * old[k])
}

flow p_mid(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let k = c / 10000
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  let q = 1000 / k
  let y = get(old, j)
  F32.from(q) + y
}

flow p_cond(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = c / 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  if i != 7 { get(old, j) } else { 0.0 - 1.0 }
}

flow p_nested(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = c / 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  get2(old, j)
}

flow p_mix(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = c / 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  mix(new, old, j)
}

flow p_later(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  let j = U32.trunc_sat(new[i]) / 100
  get(old, j)
}

flow p_generic(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = c / 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  get_of(old, j)
}

test "get_both" {
  let c: [U32; 1] = [6464]
  let o = p_get.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "get_read" {
  let c: [U32; 1] = [6403]
  let o = p_get.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "get_write" {
  let c: [U32; 1] = [364]
  let o = p_get.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "direct_read" {
  let c: [U32; 1] = [6403]
  let o = p_direct.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "direct_both" {
  let c: [U32; 1] = [6464]
  let o = p_direct.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "field_read" {
  let c: [U32; 1] = [6403]
  let o = p_field.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "field_both" {
  let c: [U32; 1] = [6464]
  let o = p_field.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "two_left" {
  let c: [U32; 1] = [656403]
  let o = p_two.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "two_right" {
  let c: [U32; 1] = [640303]
  let o = p_two.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "mid_division" {
  let c: [U32; 1] = [6403]
  let o = p_mid.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "mid_read" {
  let c: [U32; 1] = [16403]
  let o = p_mid.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "mid_write" {
  let c: [U32; 1] = [6464]
  let o = p_mid.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "cond_read" {
  let c: [U32; 1] = [6403]
  let o = p_cond.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "cond_write" {
  let c: [U32; 1] = [6464]
  let o = p_cond.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "nested_read" {
  let c: [U32; 1] = [6403]
  let o = p_nested.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "nested_write" {
  let c: [U32; 1] = [6464]
  let o = p_nested.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "mix_read" {
  let c: [U32; 1] = [6403]
  let o = p_mix.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "mix_write" {
  let c: [U32; 1] = [6464]
  let o = p_mix.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "later_read" {
  let c: [U32; 1] = [6403]
  let o = p_later.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "later_write" {
  let c: [U32; 1] = [6464]
  let o = p_later.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "generic_read" {
  let c: [U32; 1] = [6403]
  let o = p_generic.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "generic_write" {
  let c: [U32; 1] = [6464]
  let o = p_generic.render(c, 8.0)
  assert o.out[0] == 0.0
}
"#;

/// A position of one line: (line, column, end column).
type At = (u64, u64, u64);

#[test]
fn a_panic_after_a_write_is_reported_where_the_written_order_reports_it() {
    let d = Dir::pkg("old_read_after_write");
    d.write("m.onsa", SRC);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let at = |(line, col, end_col): At| span("m.onsa", line, col, line, end_col);
    // The test, the `span` of the failure, and each of `calls`.
    let cases: [(&str, At, &[At]); 22] = [
        ("get_both", (10, 3, 7), &[(41, 13, 37), (124, 11, 31)]),
        ("get_read", (15, 3, 7), &[(42, 3, 14), (130, 11, 31)]),
        ("get_write", (10, 3, 7), &[(41, 13, 37), (136, 11, 31)]),
        ("direct_read", (50, 3, 9), &[(142, 11, 34)]),
        ("direct_both", (10, 3, 7), &[(49, 13, 37), (148, 11, 34)]),
        ("field_read", (58, 3, 13), &[(154, 11, 33)]),
        ("field_both", (24, 3, 11), &[(57, 14, 41), (160, 11, 33)]),
        ("two_left", (67, 4, 10), &[(166, 11, 31)]),
        ("two_right", (68, 14, 20), &[(172, 11, 31)]),
        ("mid_division", (77, 11, 19), &[(178, 11, 31)]),
        ("mid_read", (15, 3, 7), &[(78, 11, 22), (184, 11, 31)]),
        ("mid_write", (10, 3, 7), &[(76, 13, 37), (190, 11, 31)]),
        ("cond_read", (15, 3, 7), &[(87, 15, 26), (196, 11, 32)]),
        ("cond_write", (10, 3, 7), &[(86, 13, 37), (202, 11, 32)]),
        ("nested_read", (15, 3, 7), &[(19, 3, 12), (95, 3, 15), (208, 11, 34)]),
        ("nested_write", (10, 3, 7), &[(94, 13, 37), (214, 11, 34)]),
        ("mix_read", (29, 3, 7), &[(103, 3, 19), (220, 11, 31)]),
        ("mix_write", (10, 3, 7), &[(102, 13, 37), (226, 11, 31)]),
        ("later_read", (15, 3, 7), &[(111, 3, 14), (232, 11, 33)]),
        ("later_write", (10, 3, 7), &[(109, 13, 37), (238, 11, 33)]),
        ("generic_read", (34, 3, 7), &[(119, 3, 17), (244, 11, 35)]),
        ("generic_write", (10, 3, 7), &[(118, 13, 37), (250, 11, 35)]),
    ];
    for (name, want, calls) in cases {
        let f = failure_of(record(&doc, "m", name));
        assert_eq!(span_of(&f["span"]), at(want), "{name}: {f}");
        let got: Vec<_> = array_of(f, "calls").iter().map(|c| span_of(&c["span"])).collect();
        let want: Vec<_> = calls.iter().map(|&c| at(c)).collect();
        assert_eq!(got, want, "{name}: {f}");
    }
}
