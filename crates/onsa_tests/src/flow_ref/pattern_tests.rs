//! The tests of the choices (`p | q`) of a pattern with a guard (S-623, (3a)): the alternatives are tried from the
//! left and the first that matches binds, the guard is evaluated once with those bindings, and a false guard goes to
//! the next arm, not to the next alternative (§7). A guard that reads a name two alternatives able to match one value
//! bind to different parts is the E0504 of the checker, so the inputs here are of the forms that pass it: the guard
//! reads a name bound at one part, or no name of the choice, or the alternatives never match one value. The values
//! are derived by hand from §7. The patterns read the types of the fields and the elements from the type of the value.

use super::expr_tests::{flow, i32v, is, panic_at};
use super::scalar::PanicKind;
use super::value::Value;

const CHOICES: &str = "
struct P { x: I32, y: I32 }
enum Mode { Off, Gain(I32), Pair(I32, I32) }
flow guarded(k: I32 at sample, a: I32 at sample, b: I32 at sample) -> I32 at sample {
  match (k, a, b) { (0, x, _) | (1, _, x) if x == 2 => x * 10, _ => -1 }
}
flow plain(a: I32 at sample, b: I32 at sample) -> I32 at sample {
  match (a, b) { (x, _) | (_, x) => x }
}
flow first(a: I32 at sample, b: I32 at sample, g: I32 at sample) -> I32 at sample {
  match (a, b) { (x, 0) | (0, x) if g > 0 => x, _ => -1 }
}
flow arms(a: I32 at sample, b: I32 at sample) -> I32 at sample {
  match (a, b) {
    (x, y) if x + y > 100 => 1,
    (x, y) if x == y => 2,
    (x, 0) | (x, 1) if x > 5 => 3,
    _ => 4,
  }
}
flow nested(p: I32 at sample, q: I32 at sample, r: I32 at sample, s: I32 at sample, g: I32 at sample) -> I32 at sample {
  match ((p, q), (r, s)) {
    ((x, 0) | (0, x), (y, 0) | (0, y)) if g > 0 => x * 10 + y,
    _ => -1,
  }
}
flow payload(c: I32 at sample, a: I32 at sample, b: I32 at sample) -> I32 at sample {
  let m = if c == 0 { Mode.Pair(a, b) } else { Mode.Gain(a) }
  match m { Mode.Pair(x, 0) | Mode.Gain(x) if x > 5 => x, _ => -1 }
}
flow fields(a: I32 at sample, b: I32 at sample) -> I32 at sample {
  let p = P { x: a, y: b }
  match p { P { x: 1 | 2, y: n } if n > 5 => n, P { x: x, y: 0 | 1 } => x, _ => 0 }
}
flow panics(a: I32 at sample, b: I32 at sample) -> I32 at sample {
  match (a, b) { (x, 0) | (x, 1) if 10 / x > 3 => x, _ => -1 }
}
flow after(a: I32 at sample, b: I32 at sample, z: I32 at sample) -> I32 at sample {
  match (a, b) { (x, 0) | (x, 1) if x == 2 => x, _ => 100 / z }
}
";

fn run(name: &'static str, ins: &[i128]) -> super::expr::Eval {
    let named =
        |s: &[&'static str]| -> Vec<(&'static str, Value)> { s.iter().zip(ins).map(|(n, v)| (*n, i32v(*v))).collect() };
    match name {
        "nested" => flow(CHOICES, name, named(&["p", "q", "r", "s", "g"])),
        "payload" => flow(CHOICES, name, named(&["c", "a", "b"])),
        "after" => flow(CHOICES, name, named(&["a", "b", "z"])),
        "guarded" => flow(CHOICES, name, named(&["k", "a", "b"])),
        "first" => flow(CHOICES, name, named(&["a", "b", "g"])),
        _ => flow(CHOICES, name, named(&["a", "b"])),
    }
}

#[test]
fn the_first_alternative_that_matches_binds_and_the_guard_reads_it() {
    // (0, 2, 9): the first alternative, x = 2: 20. (1, 9, 2): the second, x = 2. (0, 9, 2): the first, x = 9, false.
    for (ins, want) in [([0, 2, 9], 20), ([1, 9, 2], 20), ([0, 9, 2], -1), ([1, 2, 9], -1), ([2, 2, 2], -1)] {
        let r = run("guarded", &ins);
        assert!(is(&r, &i32v(want)), "{ins:?}: {r:?}");
    }
    // Without a guard the first alternative that matches binds: (1, 2) is 1, not 2.
    for (ins, want) in [([1, 2], 1), ([5, 6], 5)] {
        let r = run("plain", &ins);
        assert!(is(&r, &i32v(want)), "{ins:?}: {r:?}");
    }
    // A guard that reads no name of the choice: (0, 0) matches both alternatives and the first binds x = 0.
    for (ins, want) in [([5, 0, 1], 5), ([0, 7, 1], 7), ([0, 0, 1], 0), ([0, 0, 0], -1), ([3, 4, 1], -1)] {
        let r = run("first", &ins);
        assert!(is(&r, &i32v(want)), "{ins:?}: {r:?}");
    }
}

#[test]
fn a_false_guard_goes_to_the_next_arm() {
    // (9, 1): the arms of `x + y` and of `x == y` are false, the choice binds x = 9 at one part: 3. (3, 0): x = 3,
    // the guard is false and the last arm is taken. (1, 1): the arm of `x == y`. (9, 2): no alternative matches.
    for (ins, want) in [([9, 1], 3), ([9, 0], 3), ([3, 0], 4), ([1, 1], 2), ([9, 2], 4), ([60, 60], 1)] {
        let r = run("arms", &ins);
        assert!(is(&r, &i32v(want)), "{ins:?}: {r:?}");
    }
}

#[test]
fn each_choice_one_inside_another_binds_the_first_that_matches() {
    // ((1, 0), (3, 0)): x = 1, y = 3. ((0, 0), (0, 4)): (x, 0) matches (0, 0) first, x = 0; (y, 0) does not match
    // (0, 4), (0, y) does, y = 4. ((2, 3), …): no alternative matches. g = 0: the guard is false.
    for (ins, want) in
        [([1, 0, 3, 0], 13), ([0, 0, 0, 4], 4), ([0, 5, 6, 0], 56), ([2, 3, 0, 0], -1), ([0, 0, 0, 0], 0)]
    {
        let mut ins = ins.to_vec();
        ins.push(1);
        let r = run("nested", &ins);
        assert!(is(&r, &i32v(want)), "{ins:?}: {r:?}");
    }
    assert!(is(&run("nested", &[1, 0, 3, 0, 0]), &i32v(-1)));
}

#[test]
fn the_choices_in_a_variant_and_in_a_struct() {
    // `Mode.Pair(x, 0) | Mode.Gain(x)`: (0, 9, 0) is `Pair(9, 0)`, (1, 9, _) is `Gain(9)`, `Pair(9, 1)` matches none.
    for (ins, want) in [([0, 9, 0], 9), ([0, 9, 1], -1), ([1, 9, 1], 9), ([1, 3, 0], -1), ([0, 6, 0], 6)] {
        let r = run("payload", &ins);
        assert!(is(&r, &i32v(want)), "{ins:?}: {r:?}");
    }
    // `P { x: 1 | 2, y: n } if n > 5`: the literal choices that do not match are skipped, the guard reads `n`.
    for (ins, want) in [([2, 9], 9), ([1, 9], 9), ([2, 3], 0), ([3, 9], 0), ([4, 1], 4)] {
        let r = run("fields", &ins);
        assert!(is(&r, &i32v(want)), "{ins:?}: {r:?}");
    }
}

#[test]
fn a_panic_in_a_guard_stops_at_the_alternative_that_matched() {
    // (0, 0): the first alternative binds x = 0, and `10 / x` panics.
    assert_eq!(panic_at(&run("panics", &[0, 0]), CHOICES), (PanicKind::DivZero, "10 / x".to_string()));
    // (0, 5): no alternative matches, the guard is not evaluated: no panic.
    assert!(is(&run("panics", &[0, 5]), &i32v(-1)));
    // (2, 1): the second alternative, the guard is true. (20, 0): false (10 / 20 is 0), the next arm.
    assert!(is(&run("panics", &[2, 1]), &i32v(2)));
    assert!(is(&run("panics", &[20, 0]), &i32v(-1)));
    // Once an arm is taken the arms after it are not evaluated: `100 / z` with z = 0 is never reached.
    assert!(is(&run("after", &[2, 1, 0]), &i32v(2)));
}

#[test]
fn a_struct_pattern_reads_the_fields_from_the_type_of_the_value() {
    // The struct a pattern names is the struct of the type of the value: a generic struct whose field is a type
    // argument, the struct inside a variant and inside a tuple (the type arguments are followed), and an alias.
    let src = "
struct P { x: I32, y: F32 }
struct W[T] { a: T, b: I32 }
type PA = P
struct W2[T] { a: Option[T] }
struct Id[T] { v: T }
struct Twice[T] { w: Id[T] }
flow h(a: I32 at sample) -> I32 at sample {
  let t = Twice { w: Id { v: P { x: a, y: 1.5 } } }
  let Twice { w: Id { v: P { x: px, _ } } } = t
  px
}
flow g(a: I32 at sample) -> I32 at sample {
  let w = W2 { a: Some(P { x: a, y: 1.5 }) }
  match w { W2 { a: Some(P { x: px, _ }) } => px, W2 { a: None } => 0 }
}
flow f(a: I32 at sample) -> F32 at sample {
  let w = W { a: P { x: a, y: 2.5 }, b: 7 }
  let W { a: P { y: py, _ }, b: wb } = w
  let o = Some((P { x: wb, y: py }, 1))
  let u = match o { Some((PA { x: ox, y: oy }, _)) => if ox == a + 4 { oy } else { 0.0 }, None => 0.0 }
  u
}
";
    assert!(is(&flow(src, "f", vec![("a", i32v(3))]), &Value::F32(2.5)));
    // A parameter of a type that is written in a parameter of another: `a: Option[T]` of `W2[P]`, the `P` is reached
    // through the arguments of the `Option` and then those of the `W2`.
    assert!(is(&flow(src, "g", vec![("a", i32v(4))]), &i32v(4)));
    // A struct whose argument is the argument of the struct around it: the `T` of `Id[T]` in `Twice[T]`.
    assert!(is(&flow(src, "h", vec![("a", i32v(5))]), &i32v(5)));
}
