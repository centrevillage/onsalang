//! M11-02 K2/t: the `span`, the `calls`, the message and the kind of a panic around a write of a large
//! aggregate (§3.5, §9.2, §18.1). The lowering may leave a copy out only when the result stays the same
//! (§12.7), so the failure is the one of the written order: an `assert` between the write and the
//! write-back, a panic after the write, an arm that panics instead of the write, a later element of a
//! tuple, and a read in the statement that writes a place back. The same shapes as
//! `tests/host/copy_omission_panics_c.onsa`, which sees only the line; here the functions are in another
//! module.

use crate::test_support;

use test_support::*;

const RING: &str = r#"pub const N: U32 = 64

pub struct Line: Default {
  buf: [F32; N],
  w: U32,
}

pub struct Rack {
  line: Line,
  n: U32,
}

pub rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % 4
  n
}

pub rt fn read(l: Line, i: U32) -> F32 {
  l.buf[i]
}

/// The whole state as one number: w * 10000 + buf[0] + 10 * buf[1] + 100 * buf[2] + 1000 * buf[3].
pub rt fn code(l: Line) -> F32 {
  F32.from(l.w) * 10000.0 + l.buf[0] + 10.0 * l.buf[1] + 100.0 * l.buf[2] + 1000.0 * l.buf[3]
}

/// An `assert` stands between the write and the write-back.
pub rt fn guard_between(inout s: Rack, x: F32) {
  let n = push(s.line, x)
  assert x < 100.0
  s.line = n
}

/// The `assert` reads the old value of the place.
pub rt fn guard_old(inout s: Rack, x: F32) {
  var n = s.line
  n = push(n, x)
  assert read(s.line, s.line.w) != 3.0
  s.line = n
}

/// The panic comes after the write-back.
pub rt fn guard_after(inout s: Rack, x: F32) {
  s.line = push(s.line, x)
  if x > 6.0 {
    panic("after the write")
  }
}

pub rt fn guard_after_old(inout s: Rack, x: F32) {
  let t = s.line
  s.line = push(s.line, x)
  if t.buf[t.w] == 3.0 {
    panic("the old slot is 3")
  }
}

pub rt fn guard_arm(inout s: Rack, x: F32) {
  s.line = if x > 6.0 { panic("the arm of a place") } else { push(s.line, x) }
}

/// The write-back statement reads the place it writes; the read can be out of range.
pub rt fn back_read(inout l: Line, x: F32) {
  let t = push(l, x)
  l = push(t, read(l, U32.trunc(x)))
}

pub rt fn between_step(l: Line, x: F32) -> Line {
  var s = Rack { line: l, n: 0 }
  guard_between(inout s, x)
  s.line
}

pub rt fn between_old_step(l: Line, x: F32) -> Line {
  var s = Rack { line: l, n: 0 }
  guard_old(inout s, x)
  s.line
}

pub rt fn after_step(l: Line, x: F32) -> Line {
  var s = Rack { line: l, n: 0 }
  guard_after(inout s, x)
  s.line
}

pub rt fn after_old_step(l: Line, x: F32) -> Line {
  var s = Rack { line: l, n: 0 }
  guard_after_old(inout s, x)
  s.line
}

pub rt fn arm_step(l: Line, x: F32) -> Line {
  var s = Rack { line: l, n: 0 }
  guard_arm(inout s, x)
  s.line
}

pub rt fn back_read_step(l: Line, x: F32) -> Line {
  var m = l
  back_read(inout m, x)
  m
}
"#;

const SRC: &str = r#"use ring.{N, Line, push, read, code, between_step, between_old_step, after_step, after_old_step, arm_step, back_read_step}

flow p_between(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = between_step(old, x)
  code(line)
}

flow p_between_old(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = between_old_step(old, x)
  code(line)
}

flow p_after(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = after_step(old, x)
  code(line)
}

flow p_after_old(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = after_old_step(old, x)
  code(line)
}

flow p_arm_flow(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = if x > 6.0 { panic("the arm of the flow") } else { push(old, x) }
  code(line)
}

flow p_arm_fn(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = arm_step(old, x)
  code(line)
}

flow p_arm_match(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = match U32.trunc(x) {
    7 => panic("the arm 7"),
    _ => push(old, x),
  }
  code(line)
}

flow p_tup(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let (line, g) = (push(old, x), if x > 6.0 { panic("the second element") } else { 1.0 })
  g * code(line)
}

flow p_tup_read(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let (line, r) = (push(old, x), read(old, U32.trunc(x)))
  100000.0 * r + code(line)
}

flow p_back(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = back_read_step(old, x)
  code(line)
}

test "p_between" {
  let o = p_between.render([1.0, 2.0, 101.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_between_old" {
  let o = p_between_old.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_after" {
  let o = p_after.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_after_old" {
  let o = p_after_old.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_arm_flow" {
  let o = p_arm_flow.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_arm_fn" {
  let o = p_arm_fn.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_arm_match" {
  let o = p_arm_match.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_tup" {
  let o = p_tup.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_tup_read" {
  let o = p_tup_read.render([1.0, 2.0, 64.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_back" {
  let o = p_back.render([1.0, 2.0, 64.0], 8.0)
  assert o.out[0] == 0.0
}
"#;

/// A position of one line: (file without the extension, (line, column, end column)).
type At = (&'static str, (u64, u64, u64));

/// A test, its message, its kind, the `span` of its failure and each of its `calls`.
type Case = (&'static str, Option<&'static str>, &'static str, At, &'static [At]);

#[test]
fn a_panic_around_a_write_of_a_large_aggregate_is_reported_where_the_written_order_reports_it() {
    let d = Dir::pkg("copy_omission");
    d.write("ring.onsa", RING);
    d.write("m.onsa", SRC);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let at = |(file, (line, col, end_col)): At| span(&format!("{file}.onsa"), line, col, line, end_col);
    // The test, the message (§18.1 promises it only for `assert` and `panic`), the kind, the `span` of the failure and each of `calls`.
    let cases: [Case; 10] = [
        (
            "p_between",
            Some("assert x < 100.0"),
            "assert",
            ("ring", (32, 3, 19)),
            &[("ring", (72, 3, 28)), ("m", (5, 14, 34)), ("m", (67, 11, 51))],
        ),
        (
            "p_between_old",
            Some("assert read(s.line, s.line.w) != 3.0"),
            "assert",
            ("ring", (40, 3, 39)),
            &[("ring", (78, 3, 24)), ("m", (11, 14, 38)), ("m", (72, 11, 73))],
        ),
        (
            "p_after",
            Some("after the write"),
            "panic",
            ("ring", (48, 5, 29)),
            &[("ring", (84, 3, 26)), ("m", (17, 14, 32)), ("m", (77, 11, 67))],
        ),
        (
            "p_after_old",
            Some("the old slot is 3"),
            "panic",
            ("ring", (56, 5, 31)),
            &[("ring", (90, 3, 30)), ("m", (23, 14, 36)), ("m", (82, 11, 71))],
        ),
        ("p_arm_flow", Some("the arm of the flow"), "panic", ("m", (29, 27, 55)), &[("m", (87, 11, 70))]),
        (
            "p_arm_fn",
            Some("the arm of a place"),
            "panic",
            ("ring", (61, 25, 52)),
            &[("ring", (96, 3, 24)), ("m", (35, 14, 30)), ("m", (92, 11, 68))],
        ),
        ("p_arm_match", Some("the arm 7"), "panic", ("m", (42, 10, 28)), &[("m", (97, 11, 71))]),
        ("p_tup", Some("the second element"), "panic", ("m", (50, 47, 74)), &[("m", (102, 11, 65))]),
        ("p_tup_read", None, "panic", ("ring", (21, 3, 11)), &[("m", (56, 34, 57)), ("m", (107, 11, 51))]),
        (
            "p_back",
            None,
            "panic",
            ("ring", (21, 3, 11)),
            &[("ring", (67, 15, 36)), ("ring", (102, 3, 24)), ("m", (62, 14, 36)), ("m", (112, 11, 47))],
        ),
    ];
    for (name, message, kind, want, calls) in cases {
        let f = failure_of(record(&doc, "m", name));
        assert_eq!(str_of(f, "kind"), kind, "{name}: {f}");
        if let Some(message) = message {
            assert_eq!(str_of(f, "message"), message, "{name}: {f}");
        }
        assert_eq!(span_of(&f["span"]), at(want), "{name}: {f}");
        let got: Vec<_> = array_of(f, "calls").iter().map(|c| span_of(&c["span"])).collect();
        let want: Vec<_> = calls.iter().map(|&c| at(c)).collect();
        assert_eq!(got, want, "{name}: {f}");
    }
}
