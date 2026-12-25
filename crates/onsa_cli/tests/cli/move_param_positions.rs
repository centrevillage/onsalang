//! M11-02 U3/t: the place of a panic in a function that got a Copy aggregate by `move` and wrote it before (§18.1: the `span` and the `calls`), written from the spec alone (§3.5, §5.2, §9.2,
//! §11.4, §12.7, §18.1). The callees panic after a write: an `assert`, a `panic` in an arm, after a literal of the argument, an index out of range on the left of an assignment, two `move` parameters
//! of one value, a `move self` method, a call that passes the argument on, a callee that reads its argument after it gave it away, and through a function value and a `fn!` closure.
//! The same shapes as `tests/host/move_param_panics_c.onsa`, which sees only the line; here the callees are in another module.

use crate::test_support;

use test_support::*;

const RING: &str = r#"pub const N: U32 = 64

pub struct Line: Default {
  buf: [F32; N],
  w: U32,
}

impl Line {
  pub rt fn add(inout self, x: F32) {
    self.buf[self.w] = x
    self.w = (self.w + 1) % 4
  }

  /// A `move self` method that asserts after it writes.
  pub rt fn checked(move self, x: F32) -> Line {
    self.add!(x)
    assert self.buf[1] != 6.0
    self
  }
}

/// The whole state as one number: w * 10000 + buf[0] + 10 * buf[1] + 100 * buf[2] + 1000 * buf[3].
pub rt fn code(l: Line) -> F32 {
  F32.from(l.w) * 10000.0 + l.buf[0] + 10.0 * l.buf[1] + 100.0 * l.buf[2] + 1000.0 * l.buf[3]
}

/// An `assert` after a write.
pub rt fn q_assert(move h: Line, x: F32, k: U32) -> Line {
  h.add!(x)
  assert h.buf[0] != 5.0
  h
}

/// A `panic` in an arm of a `match`, after a write.
pub rt fn q_arm(move h: Line, x: F32, k: U32) -> Line {
  h.add!(x)
  match k {
    0 => {
      if h.buf[1] == 6.0 {
        panic("slot one")
      }
      h
    },
    1 => Line { buf: h.buf, w: h.w },
    _ => h,
  }
}

/// A `panic` after a literal that reads the written argument.
pub rt fn q_lit(move h: Line, x: F32, k: U32) -> Line {
  h.buf[h.w] = x
  let n = Line { buf: h.buf, w: (h.w + 1) % 4 }
  if n.buf[3] == 4.0 && x > 6.0 {
    panic("old slot three")
  }
  n
}

/// An index out of range on the left of an assignment, after a write.
pub rt fn q_index(move h: Line, x: F32, k: U32) -> Line {
  h.add!(x)
  h.buf[U32.trunc(x) * 13] = x
  h
}

/// Two `move` parameters that are given the same value.
pub rt fn q_two(move a: Line, move b: Line, x: F32) -> Line {
  a.add!(x)
  b.add!(x + 1.0)
  assert b.buf[0] != 6.0 || a.buf[0] != 5.0
  a
}

/// Writes its argument and passes it on to `q_assert`.
pub rt fn q_outer(move h: Line, x: F32, k: U32) -> Line {
  h.buf[3] = h.buf[3] + 1.0
  q_assert(h, x, k)
}

pub rt fn q_keep(move h: Line, x: F32) -> Line {
  h.add!(x)
  h
}

/// Reads its own argument after it gave it to `q_keep`.
pub rt fn q_own(move h: Line, x: F32, k: U32) -> Line {
  let g = q_keep(h, x)
  assert h.buf[1] != g.buf[1] || x != 6.0
  assert g.buf[2] != 7.0
  g
}

pub rt fn via(f: rt fn(move Line, F32, U32) -> Line, l: Line, x: F32, k: U32) -> Line {
  f.(l, x, k)
}

pub rt fn q_fn(l: Line, x: F32, k: U32) -> Line {
  via(q_assert, l, x, k)
}

pub rt fn bang(f: rt fn!(move Line) -> Line, l: Line) -> Line {
  f.(l)
}

pub rt fn q_closure(l: Line, x: F32, k: U32) -> Line {
  bang(fn(move h: Line) -> Line {
    h.add!(x)
    assert h.buf[0] != 5.0
    h
  }, l)
}
"#;

const SRC: &str = r#"use ring.{Line, code, q_assert, q_arm, q_lit, q_index, q_two, q_outer, q_own, q_fn, q_closure}

flow p_assert(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_assert(old, x, U32.trunc(x) % 3)
  100.0 * code(old) + code(line)
}

flow p_arm(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_arm(old, x, U32.trunc(x) % 3)
  100.0 * code(old) + code(line)
}

flow p_lit(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_lit(old, x, U32.trunc(x) % 3)
  100.0 * code(old) + code(line)
}

flow p_index(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_index(old, x, U32.trunc(x) % 3)
  100.0 * code(old) + code(line)
}

flow p_two(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_two(old, old, x)
  100.0 * code(old) + code(line)
}

flow p_self(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = old.checked(x)
  100.0 * code(old) + code(line)
}

flow p_outer(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_outer(old, x, U32.trunc(x) % 3)
  100.0 * code(old) + code(line)
}

flow p_own(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_own(old, x, U32.trunc(x) % 3)
  100.0 * code(old) + code(line)
}

flow p_fn(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_fn(old, x, U32.trunc(x) % 3)
  100.0 * code(old) + code(line)
}

flow p_closure(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_closure(old, x, U32.trunc(x) % 3)
  100.0 * code(old) + code(line)
}

test "p_assert" {
  let o = p_assert.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_arm" {
  let o = p_arm.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_lit" {
  let o = p_lit.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_index" {
  let o = p_index.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_two" {
  let o = p_two.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_self" {
  let o = p_self.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_outer" {
  let o = p_outer.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_own" {
  let o = p_own.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_fn" {
  let o = p_fn.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_closure" {
  let o = p_closure.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0], 8.0)
  assert o.out[0] == 0.0
}
"#;

/// A position: (file without the extension, (line, column, end line, end column)).
type At = (&'static str, (u64, u64, u64, u64));

/// A test, its message, its kind, the `span` of its failure and each of its `calls`.
type Case = (&'static str, Option<&'static str>, &'static str, At, &'static [At]);

#[test]
fn a_panic_after_a_write_in_a_callee_with_a_move_parameter_is_reported_where_the_written_order_reports_it() {
    let d = Dir::pkg("move_param");
    d.write("ring.onsa", RING);
    d.write("m.onsa", SRC);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let at = |(file, (line, col, end_line, end_col)): At| span(&format!("{file}.onsa"), line, col, end_line, end_col);
    // The test, the message (§18.1 promises it only for `assert` and `panic`), the kind, the `span` of the failure and each of `calls`.
    let cases: [Case; 10] = [
        (
            "p_assert",
            Some("assert h.buf[0] != 5.0"),
            "assert",
            ("ring", (30, 3, 30, 25)),
            &[("m", (5, 14, 5, 48)), ("m", (64, 11, 64, 73))],
        ),
        (
            "p_arm",
            Some("slot one"),
            "panic",
            ("ring", (40, 9, 40, 26)),
            &[("m", (11, 14, 11, 45)), ("m", (69, 11, 69, 70))],
        ),
        (
            "p_lit",
            Some("old slot three"),
            "panic",
            ("ring", (54, 5, 54, 28)),
            &[("m", (17, 14, 17, 45)), ("m", (74, 11, 74, 70))],
        ),
        ("p_index", None, "panic", ("ring", (62, 3, 62, 27)), &[("m", (23, 14, 23, 47)), ("m", (79, 11, 79, 72))]),
        (
            "p_two",
            Some("assert b.buf[0] != 6.0 || a.buf[0] != 5.0"),
            "assert",
            ("ring", (70, 3, 70, 44)),
            &[("m", (29, 14, 29, 32)), ("m", (84, 11, 84, 70))],
        ),
        (
            "p_self",
            Some("assert self.buf[1] != 6.0"),
            "assert",
            ("ring", (17, 5, 17, 30)),
            &[("m", (35, 14, 35, 28)), ("m", (89, 11, 89, 71))],
        ),
        (
            "p_outer",
            Some("assert h.buf[0] != 5.0"),
            "assert",
            ("ring", (30, 3, 30, 25)),
            &[("ring", (77, 3, 77, 20)), ("m", (41, 14, 41, 47)), ("m", (94, 11, 94, 72))],
        ),
        (
            "p_own",
            Some("assert g.buf[2] != 7.0"),
            "assert",
            ("ring", (89, 3, 89, 25)),
            &[("m", (47, 14, 47, 45)), ("m", (99, 11, 99, 70))],
        ),
        (
            "p_fn",
            Some("assert h.buf[0] != 5.0"),
            "assert",
            ("ring", (30, 3, 30, 25)),
            &[("ring", (94, 3, 94, 14)), ("ring", (98, 3, 98, 25)), ("m", (53, 14, 53, 44)), ("m", (104, 11, 104, 69))],
        ),
        (
            "p_closure",
            Some("assert h.buf[0] != 5.0"),
            "assert",
            ("ring", (108, 5, 108, 27)),
            &[
                ("ring", (102, 3, 102, 8)),
                ("ring", (106, 3, 110, 8)),
                ("m", (59, 14, 59, 49)),
                ("m", (109, 11, 109, 74)),
            ],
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
