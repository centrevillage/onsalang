//! M11-02 K3/t: the `span`, the `calls`, the message and the kind of a panic inside a function that borrows
//! an aggregate and returns one of the same type (§3.5, §9.2, §18.1). The lowering may build the result in the
//! storage of the argument only when the result stays the same (§12.7), so the failure is the one of the
//! written order: an `assert` or a `panic` after the old value is read in an arm, after an early `return`, in a
//! loop, after the write into a `var`, an out-of-range read in the argument of the tail call, and the calls
//! through a wrapper, through a function value and as `m = f(m)`. The same shapes as
//! `tests/host/callee_in_place_panics_c.onsa`, which sees only the line; here the functions are in another module.

use crate::test_support;

use test_support::*;

const RING: &str = r#"pub const N: U32 = 64

pub struct Line: Default {
  buf: [F32; N],
  w: U32,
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

/// An arm reads the old value, then an `assert`.
pub rt fn q_assert(l: Line, x: F32, k: U32) -> Line {
  if k == 0 {
    l
  } else {
    let y = l.buf[0]
    assert y + x != 8.0
    push(l, x + y)
  }
}

/// A `panic` arm of a `match`, after the old value is read in another arm.
pub rt fn q_arm(l: Line, x: F32, k: U32) -> Line {
  match k {
    0 => {
      if l.buf[1] == 2.0 && x > 5.0 {
        panic("arm zero")
      }
      l
    },
    1 => push(l, x),
    _ => {
      let y = l.buf[3]
      push(l, x + y)
    },
  }
}

/// A `panic` after an early `return`.
pub rt fn q_early(l: Line, x: F32, k: U32) -> Line {
  if k == 0 {
    return l
  }
  if l.buf[3] == 5.0 {
    panic("old slot 3")
  }
  push(l, x)
}

/// An `assert` before a `return` inside a loop.
pub rt fn q_loop(l: Line, x: F32, k: U32) -> Line {
  for i in 0 ..< 2 {
    if i == k {
      assert l.buf[2] != 5.0
      return push(l, x + F32.from(i))
    }
  }
  l
}

/// An `assert` reads the argument after the write into a `var`.
pub rt fn q_var(l: Line, x: F32, k: U32) -> Line {
  var n = push(l, x)
  assert l.buf[l.w] != 2.0
  n.w = n.w % 4
  n
}

/// The argument of the tail call reads out of range.
pub rt fn q_index(l: Line, x: F32, k: U32) -> Line {
  if k == 0 {
    l
  } else {
    push(l, x + l.buf[U32.trunc(x)])
  }
}

/// A wrapper of `q_arm`.
pub rt fn q_outer(l: Line, x: F32, k: U32) -> Line {
  q_arm(l, x, k)
}

pub rt fn through(f: rt fn(Line, F32, U32) -> Line, l: Line, x: F32, k: U32) -> Line {
  f.(l, x, k)
}

pub rt fn via_early(l: Line, x: F32, k: U32) -> Line {
  through(q_early, l, x, k)
}

pub rt fn back_assert(l: Line, x: F32, k: U32) -> Line {
  var m = l
  m = q_assert(m, x, k)
  m
}

pub rt fn back_var(l: Line, x: F32, k: U32) -> Line {
  var m = l
  m = q_var(m, x, k)
  m
}
"#;

const SRC: &str = r#"use ring.{Line, code, q_assert, q_arm, q_early, q_loop, q_var, q_index, q_outer, via_early, back_assert, back_var}

flow p_assert(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_assert(old, x, U32.trunc(x) % 3)
  code(line)
}

flow p_arm(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_arm(old, x, U32.trunc(x) % 3)
  code(line)
}

flow p_early(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_early(old, x, U32.trunc(x) % 3)
  code(line)
}

flow p_loop(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_loop(old, x, U32.trunc(x) % 3)
  code(line)
}

flow p_var(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_var(old, x, U32.trunc(x) % 3)
  code(line)
}

flow p_index(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_index(old, x, U32.trunc(x) % 3)
  code(line)
}

flow p_outer(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = q_outer(old, x, U32.trunc(x) % 3)
  code(line)
}

flow p_fn(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = via_early(old, x, U32.trunc(x) % 3)
  code(line)
}

flow p_back_assert(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = back_assert(old, x, U32.trunc(x) % 3)
  code(line)
}

flow p_back_var(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let line = back_var(old, x, U32.trunc(x) % 3)
  code(line)
}

test "p_assert" {
  let o = p_assert.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_arm" {
  let o = p_arm.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_early" {
  let o = p_early.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_loop" {
  let o = p_loop.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_var" {
  let o = p_var.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_index" {
  let o = p_index.render([1.0, 2.0, 64.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_outer" {
  let o = p_outer.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_fn" {
  let o = p_fn.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_back_assert" {
  let o = p_back_assert.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0], 8.0)
  assert o.out[0] == 0.0
}

test "p_back_var" {
  let o = p_back_var.render([1.0, 2.0, 3.0, 4.0, 5.0, 6.0], 8.0)
  assert o.out[0] == 0.0
}
"#;

/// A position of one line: (file without the extension, (line, column, end column)).
type At = (&'static str, (u64, u64, u64));

/// A test, its message, its kind, the `span` of its failure and each of its `calls`.
type Case = (&'static str, Option<&'static str>, &'static str, At, &'static [At]);

#[test]
fn a_panic_in_a_callee_that_may_build_in_its_argument_is_reported_where_the_written_order_reports_it() {
    let d = Dir::pkg("callee_in_place");
    d.write("ring.onsa", RING);
    d.write("m.onsa", SRC);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let at = |(file, (line, col, end_col)): At| span(&format!("{file}.onsa"), line, col, line, end_col);
    // The test, the message (§18.1 promises it only for `assert` and `panic`), the kind, the `span` of the failure and each of `calls`.
    let cases: [Case; 10] = [
        (
            "p_assert",
            Some("assert y + x != 8.0"),
            "assert",
            ("ring", (30, 5, 24)),
            &[("m", (5, 14, 48)), ("m", (64, 11, 68))],
        ),
        ("p_arm", Some("arm zero"), "panic", ("ring", (40, 9, 26)), &[("m", (11, 14, 45)), ("m", (69, 11, 60))]),
        ("p_early", Some("old slot 3"), "panic", ("ring", (58, 5, 24)), &[("m", (17, 14, 47)), ("m", (74, 11, 67))]),
        (
            "p_loop",
            Some("assert l.buf[2] != 5.0"),
            "assert",
            ("ring", (67, 7, 29)),
            &[("m", (23, 14, 46)), ("m", (79, 11, 61))],
        ),
        (
            "p_var",
            Some("assert l.buf[l.w] != 2.0"),
            "assert",
            ("ring", (77, 3, 27)),
            &[("m", (29, 14, 45)), ("m", (84, 11, 60))],
        ),
        ("p_index", None, "panic", ("ring", (87, 17, 36)), &[("m", (35, 14, 47)), ("m", (89, 11, 48))]),
        (
            "p_outer",
            Some("arm zero"),
            "panic",
            ("ring", (40, 9, 26)),
            &[("ring", (93, 3, 17)), ("m", (41, 14, 47)), ("m", (94, 11, 62))],
        ),
        (
            "p_fn",
            Some("old slot 3"),
            "panic",
            ("ring", (58, 5, 24)),
            &[("ring", (97, 3, 14)), ("ring", (101, 3, 28)), ("m", (47, 14, 49)), ("m", (99, 11, 64))],
        ),
        (
            "p_back_assert",
            Some("assert y + x != 8.0"),
            "assert",
            ("ring", (30, 5, 24)),
            &[("ring", (106, 7, 24)), ("m", (53, 14, 51)), ("m", (104, 11, 73))],
        ),
        (
            "p_back_var",
            Some("assert l.buf[l.w] != 2.0"),
            "assert",
            ("ring", (77, 3, 27)),
            &[("ring", (112, 7, 21)), ("m", (59, 14, 48)), ("m", (109, 11, 65))],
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
