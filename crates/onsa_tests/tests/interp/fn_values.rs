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
