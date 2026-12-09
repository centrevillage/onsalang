//! W8-09 U2a: the values of the functions whose Core signature is not their
//! type (F2: a member a flow generates of a parameter in Core alone, F3:
//! the `default` of a type of no declaration), called through the wrapper
//! of their type and by name, to the same value (spec §5.3, §6.3, §11.6).

use super::all_pass;

#[test]
fn a_flow_member_and_a_default_are_values_of_their_type() {
    all_pass(
        r#"
pub flow acc(x: F32 at sample) -> F32 at sample {
  let s = prev~(^s) + x
  s
}

fn make(mk: fn(F32) -> acc.State) -> acc.State {
  mk.(48000.0)
}

fn reset_all(r: fn(inout acc.State), inout st: acc.State) {
  r.(inout st)
}

fn run(p: fn(inout acc.State, Span[F32], inout Span[F32]), inout st: acc.State, xs: Span[F32], inout out: Span[F32]) {
  p.(inout st, xs, inout out)
}

fn gen[T: Default]() -> T {
  let d = T.default
  d.()
}

test "a flow member through its value is the member called by name" {
  var st = make(acc.init)
  let xs: [F32; 3] = [1.0, 2.0, 3.0]
  var out: [F32; 3] = [0.0; 3]
  run(acc.process, inout st, xs, inout out)
  assert out == [1.0, 3.0, 6.0]
  acc.process(inout st, xs, inout out)
  assert out == [7.0, 9.0, 12.0]
  reset_all(acc.reset, inout st)
  let p = acc.process
  p.(inout st, xs, inout out)
  assert out == [1.0, 3.0, 6.0]
  var by_name = acc.init(48000.0)
  acc.process(inout by_name, xs, inout out)
  assert out == [1.0, 3.0, 6.0]
}

test "the default of a type of no declaration through its value" {
  assert gen::[U32]() == U32.default()
  assert gen::[F32]() == 0.0
  assert gen::[Bool]() == false
  assert gen::[(U32, Bool)]() == (0, false)
  assert gen::[[U8; 3]]() == [0, 0, 0]
}
"#,
    );
}

/// §3.5: the callee of a call through a value is evaluated before the
/// arguments, also where an argument waits to be dropped if a later one
/// leaves (`?`), which names the arguments before the call.
#[test]
fn the_callee_comes_before_an_argument_that_waits() {
    all_pass(
        r#"
fn first(move b: Buf[U32], k: U32) -> U32 uses {Alloc} {
  b[0] + k
}

fn callee_mark(inout log: U32, d: U32) -> fn(move Buf[U32], U32) -> U32 uses {Alloc} {
  log = log * 10 + d
  first
}

fn mk(inout log: U32, d: U32) -> Buf[U32] uses {Alloc} {
  log = log * 10 + d
  Buf::[U32].zeroed(1)
}

fn some(inout log: U32, d: U32) -> Option[U32] {
  log = log * 10 + d
  Some(d)
}

fn run(inout log: U32) -> Option[U32] uses {Alloc} {
  Some(callee_mark(inout log, 1).(mk(inout log, 2), some(inout log, 3)?))
}

test "the callee before an argument that waits" {
  var log: U32 = 0
  assert run(inout log) == Some(3)
  assert log == 123
}
"#,
    );
}

/// W8-09 U3b: a closure that captures runs in the interpreter of the Core
/// the lowering makes: an array and a struct captured are read in their
/// place (E2) as they are when the closure is made, a scalar as its value,
/// the captures of an outer closure by an inner one, an array an arm
/// declares read after the arm (H4), and the destination of a `from_fn`
/// read from before the assignment by a closure made in its body (H1).
#[test]
fn closures_that_capture_read_what_they_capture() {
    all_pass(
        r#"
use std.array

pub struct Q {
  a: [U32; 3],
  n: U32,
}

fn takeb(f: fn!(U32) -> U32, x: U32) -> U32 {
  f.(x)
}

fn inc(x: U32) -> U32 {
  x + 1
}

fn kinds(k: U32, w: [U32; 3], q: Q) -> U32 {
  takeb(fn(i: U32) -> U32 { w[i] * 100 + q.a[i] * 10 + q.n + k }, 1)
}

fn nest(k: U32, w: [U32; 3]) -> U32 {
  takeb(fn(i: U32) -> U32 { takeb(fn(j: U32) -> U32 { w[j] + k * i }, 2) }, 3)
}

fn arm(c: Bool, x: U32) -> U32 {
  takeb(if c {
    let a: [U32; 3] = [7, 8, 9]
    fn(i: U32) -> U32 { a[i] }
  } else {
    inc
  }, x)
}

test "captures by place and by value, nested, of an arm, of a destination" {
  var w: [U32; 3] = [1, 2, 3]
  let first = kinds(4, w, Q { a: [5, 6, 7], n: 8 })
  w[1] = 9
  assert first == 200 + 60 + 8 + 4
  assert kinds(4, w, Q { a: [5, 6, 7], n: 8 }) == 900 + 60 + 8 + 4
  assert nest(5, w) == 3 + 15
  assert arm(true, 2) == 9
  assert arm(false, 2) == 3
  var ys: [U32; 4] = [10, 20, 30, 40]
  ys = array.from_fn(fn(i) { takeb(fn(j: U32) -> U32 { ys[3 - j] + i }, i) })
  assert ys == [40, 31, 22, 13]
}
"#,
    );
}

/// W8-09 U4 (N1, stage B's F6): a function value passed to `array.from_fn`
/// that is not a literal is evaluated once, not of each element; one that
/// exits by `return` or `?` (lifted) leaves itself, its element its value;
/// the destination it captures is read from before the assignment (H1).
#[test]
fn from_fn_evaluates_its_value_once_and_a_lifted_one_returns_its_element() {
    all_pass(
        r#"
use std.array

fn inc(x: U32) -> U32 {
  x + 1
}

fn pick(inout log: U32) -> fn(U32) -> U32 {
  log = log + 1
  inc
}

fn half(n: U32) -> Option[U32] {
  if n < 2 {
    Some(n)
  } else {
    None
  }
}

test "the value once, the lifted one of each element" {
  var log: U32 = 0
  let xs: [U32; 4] = array.from_fn(pick(inout log))
  assert log == 1
  assert xs == [1, 2, 3, 4]
  var ys: [U32; 3] = [10, 20, 30]
  ys = array.from_fn(fn(i: U32) -> U32 {
    if i == 1 {
      return 7
    }
    ys[2 - i] + log
  })
  assert ys == [31, 7, 11]
  let os: [Option[U32]; 3] = array.from_fn(fn(i: U32) -> Option[U32] {
    let h = half(i)?
    Some(h + 5)
  })
  assert os == [Some(5), Some(6), None]
}
"#,
    );
}

/// W8-09 U4, spec §12.5 (S-229): the body of an anonymous function
/// `from_fn` expands is no call; the one it lifts is called of each element,
/// and so is a function value: one call each. The limit is 128 calls: the
/// last depth that passes and the first that panics, of each.
#[test]
fn from_fn_counts_a_call_of_a_lifted_function_and_of_a_value() {
    let src = r#"
use std.array

fn expand(n: U32) -> U32 {
  if n == 0 {
    0
  } else {
    let xs: [U32; 1] = array.from_fn(fn(i: U32) -> U32 { expand(n - 1) + i })
    xs[0]
  }
}

fn lift(n: U32) -> U32 {
  if n == 0 {
    0
  } else {
    let xs: [U32; 1] = array.from_fn(fn(i: U32) -> U32 {
      if i > 5 {
        return 0
      }
      lift(n - 1)
    })
    xs[0]
  }
}

fn through(f: fn!(U32) -> U32) -> U32 {
  let xs: [U32; 1] = array.from_fn(f)
  xs[0]
}

fn value(n: U32) -> U32 {
  if n == 0 {
    0
  } else {
    through(fn(i: U32) -> U32 { value(n - 1) + i })
  }
}

test "expand 127" {
  assert expand(127) == 0
}

test "expand 128" {
  assert expand(128) == 0
}

test "lift 63" {
  assert lift(63) == 0
}

test "lift 64" {
  assert lift(64) == 0
}

test "value 42" {
  assert value(42) == 0
}

test "value 43" {
  assert value(43) == 0
}
"#;
    let (tests, _) = super::run(src);
    let depth = |m: &Option<String>| m.as_deref().is_some_and(|m| m.contains("call depth reached its limit of 128"));
    let got: Vec<(String, bool, bool)> = tests.iter().map(|(n, m)| (n.clone(), m.is_none(), depth(m))).collect();
    let want = |n: &str, ok: bool| (n.to_string(), ok, !ok);
    let want = [
        want("expand 127", true),
        want("expand 128", false),
        want("lift 63", true),
        want("lift 64", false),
        want("value 42", true),
        want("value 43", false),
    ];
    assert_eq!(got, want);
}
