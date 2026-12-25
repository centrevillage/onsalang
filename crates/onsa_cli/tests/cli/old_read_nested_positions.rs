//! M11-02 K4/t: the position and the `calls` of a panic in a flow that writes the old value of a state with a function
//! and reads the old value after that, in nested blocks (loops, arms, `par`, closures), under conditions that alone show
//! an index in range, with a constant index out of range, and in a callee that writes its borrowed argument's copy and
//! reads the argument after. A compiler that reads the old value before the write (§12.7 allows it only when the
//! result stays the same) must report the same failure: the first expression that panics in the order of evaluation
//! (§3.5), with the calls from it to the body of the test, from the inside out (§18.1). The write is `n[i] = x` in
//! `put` (its panic is at the target `n[i]`). The same shapes as `tests/host/old_read_nested_panics_c.onsa`, which
//! sees only the line. The input of a flow is a code of the indices: c = i + 100 * j (+ 10000 * k); 64 is out of range.

use crate::test_support;

use test_support::*;

/// The shapes beside one another in one module.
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

rt fn apply(f: rt fn!(U32) -> F32, q: U32) -> F32 {
  f.(q)
}

rt fn step(l: Line, i: U32, j: U32) -> Line {
  var n = l
  n.buf[i] = 1.0
  n.w = l.w + 1
  n.buf[10] = l.buf[j]
  n
}

rt fn via(f: rt fn(Line, U32, U32) -> Line, l: Line, i: U32, j: U32) -> Line {
  f.(l, i, j)
}

rt fn step_value(l: Line, i: U32, j: U32) -> Line {
  via(step, l, i, j)
}

rt fn back(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = Line { buf: m, w: 0 }
  s = step(s, i, j)
  s.buf[10] * 10.0 + s.buf[i]
}

rt fn elsewhere(m: [F32; N], i: U32, j: U32) -> F32 {
  let s = Line { buf: m, w: 0 }
  let t = step(s, i, j)
  s.buf[5] * 100.0 + t.buf[10] * 10.0 + t.buf[i]
}

rt fn through(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = Line { buf: m, w: 0 }
  s = step_value(s, i, j)
  s.buf[10] * 10.0 + s.buf[i]
}

rt fn in_for(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  var y: F32 = 0.0
  for q in j ..< j + 1 {
    y = old[q]
  }
  s = new
  y * 10.0 + s[i]
}

rt fn in_while(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  var y: F32 = 0.0
  var q: U32 = j
  while q < j + 1 {
    let p = q
    y = old[p]
    q = q + 1
  }
  s = new
  y * 10.0 + s[i]
}

rt fn in_arm(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  var y: F32 = 0.0 - 1.0
  if i != 7 {
    let old = s
    let new = put(old, i, 1.0)
    y = old[j]
    s = new
  }
  y * 10.0 + s[5]
}

rt fn in_loop(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  var y: F32 = 0.0
  for r in 0 ..< 3 {
    let old = s
    let new = put(old, i + r, 1.0)
    y = y + old[j + r]
    s = new
  }
  y * 10.0 + s[i]
}

rt fn assert_before(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  assert j < N
  let new = put(old, i, 1.0)
  let y = old[j]
  s = new
  y * 10.0 + s[i]
}

rt fn assert_after(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  assert j < N
  let y = old[j]
  s = new
  y * 10.0 + s[i]
}

rt fn between(m: [F32; N], i: U32, j: U32, k: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  let q = 100 / k
  let y = old[j]
  s = new
  F32.from(q) * 1000.0 + y * 10.0 + s[i]
}

rt fn guard_between(m: [F32; N], i: U32, j: U32, k: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  let q = 100 / k
  let y = if j < N { old[j] } else { 7.0 }
  s = new
  F32.from(q) * 1000.0 + y * 10.0 + s[i]
}

rt fn guard_then_bare(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  let a = if j < N { old[j] } else { 7.0 }
  let b = old[j]
  s = new
  a * 100.0 + b * 10.0 + s[i]
}

rt fn const_mixed(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  let a = old[5]
  let b = if j < N { old[j] } else { 7.0 }
  let c = old[64]
  s = new
  a * 1000.0 + b * 100.0 + c * 10.0 + s[i]
}

rt fn const_untaken(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  let y = if j == 9 { old[64] } else { old[63] }
  s = new
  y * 10.0 + s[i]
}

rt fn zero_loop(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  var y: F32 = 0.0
  for q in 64 ..< j {
    y = y + old[q]
  }
  s = new
  y * 10.0 + s[i]
}

rt fn in_par(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  let a: [F32; 2] = par r in 0 ..< 2 { old[j + r] }
  s = new
  a[0] * 100.0 + a[1] * 10.0 + s[i]
}

rt fn in_closure(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  let y = apply(fn(q: U32) -> F32 { old[q] }, j)
  s = new
  y * 10.0 + s[i]
}

rt fn in_match_guard(m: [F32; N], i: U32, j: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  let y = match j {
    q if q < N => old[q],
    _ => 7.0,
  }
  s = new
  y * 10.0 + s[i]
}

flow p_in_for(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  in_for(m, i, j)
}

flow p_in_while(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  in_while(m, i, j)
}

flow p_in_arm(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  in_arm(m, i, j)
}

flow p_in_loop(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  in_loop(m, i, j)
}

flow p_assert_before(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  assert_before(m, i, j)
}

flow p_assert_after(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  assert_after(m, i, j)
}

flow p_between(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let k = c / 10000
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  between(m, i, j, k)
}

flow p_guard_between(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let k = c / 10000
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  guard_between(m, i, j, k)
}

flow p_guard_then_bare(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  guard_then_bare(m, i, j)
}

flow p_const_mixed(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  const_mixed(m, i, j)
}

flow p_const_untaken(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  const_untaken(m, i, j)
}

flow p_zero_loop(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  zero_loop(m, i, j)
}

flow p_in_par(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  in_par(m, i, j)
}

flow p_in_closure(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  in_closure(m, i, j)
}

flow p_in_match_guard(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  in_match_guard(m, i, j)
}

flow p_back(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  back(m, i, j)
}

flow p_elsewhere(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  elsewhere(m, i, j)
}

flow p_through(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  through(m, i, j)
}

/// The reads are in the flow body itself.
flow p_body_const(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  (if j < N { old[j] } else { 7.0 }) + 1000.0 * old[64]
}

flow p_body_par(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  let a: [F32; 2] = par r in 0 ..< 2 { old[j + r] }
  a[0] * 1000.0 + a[1]
}

flow p_body_arm(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let j = (c / 100) % 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  match i {
    7 => 7.0,
    _ => if j < N { old[j] } else { old[j] },
  }
}

test "in_for_read" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_in_for.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_for_write" {
  let c: [U32; 3] = [503, 504, 6464]
  let o = p_in_for.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_while_read" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_in_while.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_while_write" {
  let c: [U32; 3] = [503, 504, 364]
  let o = p_in_while.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_arm_read" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_in_arm.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_arm_write" {
  let c: [U32; 3] = [503, 504, 6464]
  let o = p_in_arm.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_arm_skipped" {
  let c: [U32; 3] = [503, 504, 6407]
  let o = p_in_arm.render(c, 8.0)
  assert o.out[0] == 0.0
  assert o.out[1] == 5533.0
  assert o.out[2] == 494.0
}

test "in_loop_read" {
  let c: [U32; 3] = [503, 504, 6362]
  let o = p_in_loop.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_loop_write" {
  let c: [U32; 3] = [503, 504, 63]
  let o = p_in_loop.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_loop_write_first" {
  let c: [U32; 3] = [503, 504, 6262]
  let o = p_in_loop.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "assert_before_assert" {
  let c: [U32; 3] = [503, 504, 6464]
  let o = p_assert_before.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "assert_before_write" {
  let c: [U32; 3] = [503, 504, 364]
  let o = p_assert_before.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "assert_after_write" {
  let c: [U32; 3] = [503, 504, 6464]
  let o = p_assert_after.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "assert_after_assert" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_assert_after.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "between_div" {
  let c: [U32; 3] = [10503, 20504, 6403]
  let o = p_between.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "between_read" {
  let c: [U32; 3] = [10503, 20504, 16403]
  let o = p_between.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "between_write" {
  let c: [U32; 3] = [10503, 20504, 6464]
  let o = p_between.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "guard_between_div" {
  let c: [U32; 3] = [10503, 20504, 6403]
  let o = p_guard_between.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "guard_between_write" {
  let c: [U32; 3] = [10503, 20504, 364]
  let o = p_guard_between.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "guard_between_ok" {
  let c: [U32; 3] = [10503, 20504, 26403]
  let o = p_guard_between.render(c, 8.0)
  assert o.out[0] == 100001.0
  assert o.out[1] == 155031.0
  assert o.out[2] == 50071.0
}

test "guard_then_bare_bare" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_guard_then_bare.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "guard_then_bare_write" {
  let c: [U32; 3] = [503, 504, 6464]
  let o = p_guard_then_bare.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "const_mixed_const" {
  let c: [U32; 1] = [6403]
  let o = p_const_mixed.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "const_mixed_const_ok_j" {
  let c: [U32; 1] = [503]
  let o = p_const_mixed.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "const_mixed_write" {
  let c: [U32; 1] = [364]
  let o = p_const_mixed.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "const_untaken_untaken" {
  let c: [U32; 3] = [503, 504, 303]
  let o = p_const_untaken.render(c, 8.0)
  assert o.out[0] == 1.0
  assert o.out[1] == 1.0
  assert o.out[2] == 1.0
}

test "const_untaken_const" {
  let c: [U32; 3] = [503, 504, 903]
  let o = p_const_untaken.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "const_untaken_write" {
  let c: [U32; 3] = [503, 504, 964]
  let o = p_const_untaken.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "zero_loop_zero" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_zero_loop.render(c, 8.0)
  assert o.out[0] == 1.0
  assert o.out[1] == 1.0
  assert o.out[2] == 1.0
}

test "zero_loop_read" {
  let c: [U32; 3] = [503, 504, 6503]
  let o = p_zero_loop.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "zero_loop_write" {
  let c: [U32; 3] = [503, 504, 6564]
  let o = p_zero_loop.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_par_read" {
  let c: [U32; 3] = [503, 504, 6303]
  let o = p_in_par.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_par_write" {
  let c: [U32; 3] = [503, 504, 6364]
  let o = p_in_par.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_closure_read" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_in_closure.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_closure_write" {
  let c: [U32; 3] = [503, 504, 6464]
  let o = p_in_closure.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "in_match_guard_guarded" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_in_match_guard.render(c, 8.0)
  assert o.out[0] == 1.0
  assert o.out[1] == 5031.0
  assert o.out[2] == 71.0
}

test "in_match_guard_write" {
  let c: [U32; 3] = [503, 504, 364]
  let o = p_in_match_guard.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "back_read" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_back.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "back_write" {
  let c: [U32; 3] = [503, 504, 6464]
  let o = p_back.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "elsewhere_read" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_elsewhere.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "elsewhere_write" {
  let c: [U32; 3] = [503, 504, 6464]
  let o = p_elsewhere.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "through_read" {
  let c: [U32; 3] = [503, 504, 6403]
  let o = p_through.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "through_write" {
  let c: [U32; 3] = [503, 504, 6464]
  let o = p_through.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "body_const_const" {
  let c: [U32; 1] = [6403]
  let o = p_body_const.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "body_const_const2" {
  let c: [U32; 1] = [503]
  let o = p_body_const.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "body_const_write" {
  let c: [U32; 1] = [6464]
  let o = p_body_const.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "body_par_read" {
  let c: [U32; 3] = [505, 504, 6303]
  let o = p_body_par.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "body_par_write" {
  let c: [U32; 3] = [505, 504, 6364]
  let o = p_body_par.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "body_arm_read" {
  let c: [U32; 3] = [505, 504, 6403]
  let o = p_body_arm.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "body_arm_write" {
  let c: [U32; 3] = [505, 504, 364]
  let o = p_body_arm.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "body_arm_seven" {
  let c: [U32; 3] = [505, 504, 6407]
  let o = p_body_arm.render(c, 8.0)
  assert o.out[0] == 0.0
  assert o.out[1] == 505.0
  assert o.out[2] == 7.0
}
"#;

/// A read of a constant index out of range that is alone in its module.
const SOLO: &str = r#"const N: U32 = 64

rt fn put(m: [F32; N], i: U32, x: F32) -> [F32; N] {
  var n = m
  n[i] = x
  n
}

rt fn solo(m: [F32; N], i: U32) -> F32 {
  var s = m
  let old = s
  let new = put(old, i, 1.0)
  let y = old[64]
  s = new
  y + s[i]
}

flow p_solo_fn(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let m: [F32; N] = prev~(^next)
  let next = put(m, 5, F32.from(c))
  solo(m, i)
}

flow p_solo_body(c: U32 at sample) -> F32 at sample {
  let i = c % 100
  let old: [F32; N] = prev~(^new)
  let new = put(old, i, F32.from(c))
  old[64]
}

test "solo_fn_const" {
  let c: [U32; 1] = [6403]
  let o = p_solo_fn.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "solo_fn_write" {
  let c: [U32; 1] = [64]
  let o = p_solo_fn.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "solo_body_const" {
  let c: [U32; 1] = [3]
  let o = p_solo_body.render(c, 8.0)
  assert o.out[0] == 0.0
}

test "solo_body_write" {
  let c: [U32; 1] = [64]
  let o = p_solo_body.render(c, 8.0)
  assert o.out[0] == 0.0
}
"#;

/// A position of one line: (line, column, end column).
type At = (u64, u64, u64);

/// (module, test, `kind`, `span`, `calls`).
type Failure = (&'static str, &'static str, &'static str, At, &'static [At]);

#[test]
fn a_panic_after_a_write_is_reported_where_the_written_order_reports_it_in_nested_blocks() {
    let d = Dir::pkg("old_read_nested");
    d.write("m.onsa", SRC);
    d.write("solo.onsa", SOLO);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    // The tests that reach their asserts (no panic) pass.
    let passing: [(&str, &str); 6] = [
        ("m", "in_arm_skipped"),
        ("m", "guard_between_ok"),
        ("m", "const_untaken_untaken"),
        ("m", "zero_loop_zero"),
        ("m", "in_match_guard_guarded"),
        ("m", "body_arm_seven"),
    ];
    for (module, name) in passing {
        let r = record(&doc, module, name);
        assert_eq!(r["status"].as_str(), Some("ok"), "{module} {name}: {r}");
    }
    let failures: [Failure; 49] = [
        ("m", "in_for_read", "panic", (58, 9, 15), &[(220, 3, 18), (392, 11, 34)]),
        ("m", "in_for_write", "panic", (10, 3, 7), &[(55, 13, 29), (220, 3, 18), (398, 11, 34)]),
        ("m", "in_while_read", "panic", (72, 9, 15), &[(228, 3, 20), (404, 11, 36)]),
        ("m", "in_while_write", "panic", (10, 3, 7), &[(67, 13, 29), (228, 3, 20), (410, 11, 36)]),
        ("m", "in_arm_read", "panic", (85, 9, 15), &[(236, 3, 18), (416, 11, 34)]),
        ("m", "in_arm_write", "panic", (10, 3, 7), &[(84, 15, 31), (236, 3, 18), (422, 11, 34)]),
        ("m", "in_loop_read", "panic", (97, 13, 23), &[(244, 3, 19), (436, 11, 35)]),
        ("m", "in_loop_write", "panic", (10, 3, 7), &[(96, 15, 35), (244, 3, 19), (442, 11, 35)]),
        ("m", "in_loop_write_first", "panic", (10, 3, 7), &[(96, 15, 35), (244, 3, 19), (448, 11, 35)]),
        ("m", "assert_before_assert", "assert", (106, 3, 15), &[(252, 3, 25), (454, 11, 41)]),
        ("m", "assert_before_write", "panic", (10, 3, 7), &[(107, 13, 29), (252, 3, 25), (460, 11, 41)]),
        ("m", "assert_after_write", "panic", (10, 3, 7), &[(116, 13, 29), (260, 3, 24), (466, 11, 40)]),
        ("m", "assert_after_assert", "assert", (117, 3, 15), &[(260, 3, 24), (472, 11, 40)]),
        ("m", "between_div", "panic", (127, 11, 18), &[(269, 3, 22), (478, 11, 35)]),
        ("m", "between_read", "panic", (128, 11, 17), &[(269, 3, 22), (484, 11, 35)]),
        ("m", "between_write", "panic", (10, 3, 7), &[(126, 13, 29), (269, 3, 22), (490, 11, 35)]),
        ("m", "guard_between_div", "panic", (137, 11, 18), &[(278, 3, 28), (496, 11, 41)]),
        ("m", "guard_between_write", "panic", (10, 3, 7), &[(136, 13, 29), (278, 3, 28), (502, 11, 41)]),
        ("m", "guard_then_bare_bare", "panic", (148, 11, 17), &[(286, 3, 27), (516, 11, 43)]),
        ("m", "guard_then_bare_write", "panic", (10, 3, 7), &[(146, 13, 29), (286, 3, 27), (522, 11, 43)]),
        ("m", "const_mixed_const", "panic", (159, 11, 18), &[(294, 3, 23), (528, 11, 39)]),
        ("m", "const_mixed_const_ok_j", "panic", (159, 11, 18), &[(294, 3, 23), (534, 11, 39)]),
        ("m", "const_mixed_write", "panic", (10, 3, 7), &[(156, 13, 29), (294, 3, 23), (540, 11, 39)]),
        ("m", "const_untaken_const", "panic", (168, 23, 30), &[(302, 3, 25), (554, 11, 41)]),
        ("m", "const_untaken_write", "panic", (10, 3, 7), &[(167, 13, 29), (302, 3, 25), (560, 11, 41)]),
        ("m", "zero_loop_read", "panic", (179, 13, 19), &[(310, 3, 21), (574, 11, 37)]),
        ("m", "zero_loop_write", "panic", (10, 3, 7), &[(176, 13, 29), (310, 3, 21), (580, 11, 37)]),
        ("m", "in_par_read", "panic", (189, 40, 50), &[(318, 3, 18), (586, 11, 34)]),
        ("m", "in_par_write", "panic", (10, 3, 7), &[(188, 13, 29), (318, 3, 18), (592, 11, 34)]),
        ("m", "in_closure_read", "panic", (198, 37, 43), &[(15, 3, 8), (198, 11, 49), (326, 3, 22), (598, 11, 38)]),
        ("m", "in_closure_write", "panic", (10, 3, 7), &[(197, 13, 29), (326, 3, 22), (604, 11, 38)]),
        ("m", "in_match_guard_write", "panic", (10, 3, 7), &[(206, 13, 29), (334, 3, 26), (618, 11, 42)]),
        ("m", "back_read", "panic", (22, 15, 23), &[(36, 7, 20), (342, 3, 16), (624, 11, 32)]),
        ("m", "back_write", "panic", (20, 3, 11), &[(36, 7, 20), (342, 3, 16), (630, 11, 32)]),
        ("m", "elsewhere_read", "panic", (22, 15, 23), &[(42, 11, 24), (350, 3, 21), (636, 11, 37)]),
        ("m", "elsewhere_write", "panic", (20, 3, 11), &[(42, 11, 24), (350, 3, 21), (642, 11, 37)]),
        (
            "m",
            "through_read",
            "panic",
            (22, 15, 23),
            &[(27, 3, 14), (31, 3, 21), (48, 7, 26), (358, 3, 19), (648, 11, 35)],
        ),
        (
            "m",
            "through_write",
            "panic",
            (20, 3, 11),
            &[(27, 3, 14), (31, 3, 21), (48, 7, 26), (358, 3, 19), (654, 11, 35)],
        ),
        ("m", "body_const_const", "panic", (367, 49, 56), &[(660, 11, 38)]),
        ("m", "body_const_const2", "panic", (367, 49, 56), &[(666, 11, 38)]),
        ("m", "body_const_write", "panic", (10, 3, 7), &[(366, 13, 37), (672, 11, 38)]),
        ("m", "body_par_read", "panic", (375, 40, 50), &[(678, 11, 36)]),
        ("m", "body_par_write", "panic", (10, 3, 7), &[(374, 13, 37), (684, 11, 36)]),
        ("m", "body_arm_read", "panic", (386, 37, 43), &[(690, 11, 36)]),
        ("m", "body_arm_write", "panic", (10, 3, 7), &[(383, 13, 37), (696, 11, 36)]),
        ("solo", "solo_fn_const", "panic", (13, 11, 18), &[(22, 3, 13), (34, 11, 35)]),
        ("solo", "solo_fn_write", "panic", (5, 3, 7), &[(12, 13, 29), (22, 3, 13), (40, 11, 35)]),
        ("solo", "solo_body_const", "panic", (29, 3, 10), &[(46, 11, 37)]),
        ("solo", "solo_body_write", "panic", (5, 3, 7), &[(28, 13, 37), (52, 11, 37)]),
    ];
    for (module, name, kind, want, calls) in failures {
        let file = format!("{module}.onsa");
        let at = |(line, col, end_col): At| span(&file, line, col, line, end_col);
        let f = failure_of(record(&doc, module, name));
        assert_eq!(f["kind"].as_str(), Some(kind), "{name}: {f}");
        assert_eq!(span_of(&f["span"]), at(want), "{name}: {f}");
        let got: Vec<_> = array_of(f, "calls").iter().map(|c| span_of(&c["span"])).collect();
        let want: Vec<_> = calls.iter().map(|&c| at(c)).collect();
        assert_eq!(got, want, "{name}: {f}");
    }
}
