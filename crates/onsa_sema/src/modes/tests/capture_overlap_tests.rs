//! W8-22, S-1305 (§5.2): a variable that an anonymous function in an
//! argument or in the callee of a call captures counts, whole, as a borrowed
//! argument of that call: with an `inout` of it or a change in another
//! argument it is E0702, whatever the order (`Walker::pass_captures`, the
//! one judgment of both walks). At the later of the two, noted at the
//! other (a capture at the first name of its variable in the body), with a
//! note of how to read the value from before the call and no candidate.

use onsa_diag::{Code, FileId};

use super::super::check::check_all;
use super::{PRELUDE, analyzed};

const CALLEES: &str = "fn app(f: fn!(U32) -> F32, inout b: [F32; 4]) -> F32 { f.(0) }
fn app_r(inout b: [F32; 4], f: fn!(U32) -> F32) -> F32 { f.(0) }
fn apply2(f: fn!(U32) -> F32, c: Bool) -> F32 { f.(0) }
fn apply2r(c: Bool, f: fn!(U32) -> F32) -> F32 { f.(0) }
fn bump(inout b: [F32; 4]) -> Bool { true }
fn bumpk(inout k: F32) -> Bool { true }
fn outer2(inout b: [F32; 4], x: F32) -> F32 { x }
fn two(f: fn!(U32) -> F32, g: fn!(U32) -> F32) -> F32 { f.(0) + g.(0) }
fn both(f: fn!(U32) -> F32, b: [F32; 4]) -> F32 { f.(0) }
fn mk4(f: fn!(U32) -> F32) -> [F32; 4] { [f.(0), f.(1), f.(2), f.(3)] }
fn hv(ys: [F32; 4], inout b: [F32; 4]) -> F32 { ys[0] }
fn reset(inout o: Option[F32]) -> Bool { true }
pub struct Pr { a: [F32; 4], b: [F32; 4] }
fn hab(a: [F32; 4], inout b: [F32; 4]) -> F32 { a[0] }
pub struct Bx { v: [F32; 4] }
impl Bx {
  pub fn upd(inout self, f: fn!(U32) -> F32) { self.v[0] = f.(1) }
}
";

/// A diagnostic: its code, line and column (from 1) in `body`, the notes
/// at a position (line, column, text), those without one, and the number
/// of its candidates.
type Seen = (Code, (usize, usize), Vec<(usize, usize, String)>, Vec<String>, usize);

/// What the stage reports for the functions `body` after [`PRELUDE`] and [`CALLEES`].
fn seen(body: &str) -> Vec<Seen> {
    let src = format!("{PRELUDE}{CALLEES}{body}");
    let (pkg, mut a) = analyzed(&src);
    let before = a.diagnostics.len();
    check_all(&pkg, &mut a);
    let start = PRELUDE.len() + CALLEES.len();
    let at = |o: u32| {
        let text = &src[start..o as usize];
        (text.matches('\n').count() + 1, text.len() - text.rfind('\n').map_or(0, |n| n + 1) + 1)
    };
    (a.diagnostics[before..].iter())
        .filter(|d| d.span.file == FileId(0))
        .map(|d| {
            let placed = d.notes.iter().filter_map(|n| n.span.map(|s| (at(s.start), n.message.clone())));
            let rules = d.notes.iter().filter(|n| n.span.is_none()).map(|n| n.message.clone()).collect();
            let message = d.message.clone();
            let mut notes: Vec<_> = placed.map(|((l, c), m)| (l, c, m)).collect();
            notes.insert(0, (0, 0, message));
            (d.code, at(d.span.start), notes, rules, d.fixes.len())
        })
        .collect()
}

/// The code and the line of each diagnostic of `body`.
fn lines(body: &str) -> Vec<(Code, usize)> {
    seen(body).into_iter().map(|(c, (l, _), ..)| (c, l)).collect()
}

/// A1, A3, A4 (§5.2, §3.5): an `inout` of a captured variable in the same
/// call, before or after the anonymous function, and a change of it in
/// another argument, before or after; the `inout self` receiver of a
/// method (A2); a scalar (A5). Each is E0702 at the later of the two.
#[test]
fn a_capture_is_a_borrowed_argument_of_its_call() {
    let src = "pub fn a1() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  app(fn(i: U32) -> F32 { xs[i] }, inout xs)
}
pub fn a1r() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  app_r(inout xs, fn(i: U32) -> F32 { xs[i] })
}
pub fn a3() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  apply2(fn(i: U32) -> F32 { xs[i] }, bump(inout xs))
}
pub fn a4() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  apply2r(bump(inout xs), fn(i: U32) -> F32 { xs[i] })
}
pub fn a2() {
  var b = Bx { v: [1.0, 2.0, 3.0, 4.0] }
  b.upd!(fn(i: U32) -> F32 { b.v[i] })
}
pub fn a5() -> F32 {
  var k: F32 = 1.0
  apply2r({ k = 2.0
    true }, fn(i: U32) -> F32 { k })
}
";
    assert_eq!(lines(src), [3, 7, 11, 15, 19, 24].map(|l| (Code::E0702, l)));
}

/// The callee of a call (F1, F2, F4): what an anonymous function there,
/// at a tail too, captures counts as a borrowed argument; a change in the
/// callee is out of the window (F9, S-806), a `fn!` parameter called is a
/// value read before the arguments (F14), and one that captures nothing has
/// nothing to count (F15).
#[test]
fn a_capture_in_the_callee_is_counted() {
    let src = "pub fn f1() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  (fn(b: Bool) -> F32 { if b { xs[0] } else { 0.0 } }).(bump(inout xs))
}
pub fn f2(c: Bool) -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  (if c { fn(b: Bool) -> F32 { xs[0] } } else { fn(b: Bool) -> F32 { 0.0 } }).(bump(inout xs))
}
pub fn f4() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  (fn(inout y: [F32; 4]) -> F32 { xs[0] }).(inout xs)
}
pub fn f9() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  ({ let _ = bump(inout xs)
    fn(b: Bool) -> F32 { xs[0] } }).(true)
}
pub fn f14(f: fn!(Bool) -> F32) -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  f.(bump(inout xs))
}
pub fn f15() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  (fn(b: Bool) -> F32 { 1.0 }).(bump(inout xs))
}
";
    assert_eq!(lines(src), [3, 7, 11].map(|l| (Code::E0702, l)));
}

/// "位置を継ぐ" (§5.2): an anonymous function at a tail of an `if`, a
/// `match` and a block of an argument; one inside another, whose capture
/// the outer one has too (the names stage's record), noted at the name in
/// the inner one.
#[test]
fn a_capture_at_a_tail_and_inside_another() {
    let src = "pub fn arm(c: Bool) -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  app(if c { fn(i: U32) -> F32 { xs[i] } } else { fn(i: U32) -> F32 { 0.0 } }, inout xs)
}
pub fn arm_match(o: Option[F32]) -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  app(match o { Some(_) => fn(i: U32) -> F32 { 0.0 }, None => fn(i: U32) -> F32 { xs[i] } }, inout xs)
}
pub fn block() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  app({ let k = 1.0
    fn(i: U32) -> F32 { xs[i] * k } }, inout xs)
}
pub fn nested() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  app(fn(i: U32) -> F32 { apply2(fn(j: U32) -> F32 { xs[j] }, true) }, inout xs)
}
";
    let found = seen(src);
    let at: Vec<_> = found.iter().map(|(c, at, ..)| (*c, *at)).collect();
    assert_eq!(at, [(Code::E0702, (3, 86)), (Code::E0702, (7, 100)), (Code::E0702, (12, 46)), (Code::E0702, (16, 78))]);
    // The capture's note is at the name in the inner function.
    assert_eq!(found[3].2[1], (16, 54, "captured here".to_string()));
}

/// The whole variable (§5.2): a field the body reads overlaps another
/// field passed as `inout`, unlike two fields passed (`hab(s.a, inout
/// s.b)` passes); an `inout` of a partial view of it.
#[test]
fn a_capture_is_of_the_whole_variable() {
    let src = "pub fn fields() -> F32 {
  var s = Pr { a: [1.0, 2.0, 3.0, 4.0], b: [1.0, 2.0, 3.0, 4.0] }
  app(fn(i: U32) -> F32 { s.a[i] }, inout s.b)
}
pub fn passed() -> F32 {
  var s = Pr { a: [1.0, 2.0, 3.0, 4.0], b: [1.0, 2.0, 3.0, 4.0] }
  hab(s.a, inout s.b)
}
";
    let found = seen(src);
    assert_eq!(found.len(), 1, "{found:?}");
    let (code, at, notes, ..) = &found[0];
    assert_eq!((*code, *at), (Code::E0702, (3, 43)));
    let message = &notes[0].2;
    assert!(message.contains("`s.b` is passed as `inout` and `s` is captured by an anonymous function"), "{message}");
}

/// The forms that pass: a call inside an argument that ends first (N1,
/// F10), two reads (N2), a Copy borrow binding captured (N4, the value when
/// it was bound), the target of an assignment (C1), a change in the same
/// argument before the function, and the expression of a `par` (no
/// anonymous function: an argument that makes a value).
#[test]
fn the_forms_with_no_overlap_pass() {
    let src = "pub fn n1() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  outer2(inout xs, apply2(fn(i: U32) -> F32 { xs[i] }, true))
}
pub fn f10() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  outer2(inout xs, (fn(b: Bool) -> F32 { xs[0] }).(true))
}
pub fn n2() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  xs[0] = 2.0
  two(fn(i: U32) -> F32 { xs[i] }, fn(i: U32) -> F32 { xs[i] }) + both(fn(i: U32) -> F32 { xs[i] }, xs)
}
pub fn n4() -> F32 {
  var p: Option[F32] = Some(1.0)
  match p { Some(b) => apply2(fn(i: U32) -> F32 { b }, reset(inout p)), None => 0.0 }
}
pub fn c1() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  xs = mk4(fn(i: U32) -> F32 { xs[3 - i] })
  xs[0]
}
pub fn same_argument() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  apply2({ xs[0] = 5.0
    fn(i: U32) -> F32 { xs[i] } }, true)
}
pub fn par_value() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  hv(par i in 0 ..< 4 { xs[i] }, inout xs)
}
";
    assert_eq!(lines(src), []);
}

/// The diagnostic (S-1305): at the later of the two, the other noted (the
/// capture at the name in the body), a note of how to read the value from
/// before the call (`let old = xs`), and no candidate (one may mean that
/// value or the one after the change).
#[test]
fn the_note_shows_a_copy_and_there_is_no_candidate() {
    let src = "pub fn later_inout() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  app(fn(i: U32) -> F32 { xs[i] }, inout xs)
}
pub fn later_capture() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  app_r(inout xs, fn(i: U32) -> F32 { xs[i] })
}
pub fn changed() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  apply2(fn(i: U32) -> F32 { xs[i] }, bump(inout xs))
}
";
    let copy = "to read the value from before the call, copy it first (`let old = xs`) and capture `old`".to_string();
    let found = seen(src);
    let shape: Vec<_> = found
        .iter()
        .map(|(c, at, notes, rules, fixes)| (*c, *at, notes[1..].to_vec(), rules.clone(), *fixes))
        .collect();
    assert_eq!(
        shape,
        [
            (Code::E0702, (3, 42), vec![(3, 27, "captured here".to_string())], vec![copy.clone()], 0),
            (Code::E0702, (7, 39), vec![(7, 15, "`inout` here".to_string())], vec![copy.clone()], 0),
            (Code::E0702, (11, 50), vec![(11, 30, "captured here".to_string())], vec![copy], 0),
        ]
    );
    let messages: Vec<_> = found.iter().map(|f| f.2[0].2.as_str()).collect();
    assert!(
        messages[0].starts_with("`xs` is passed as `inout` and captured by an anonymous function"),
        "{}",
        messages[0]
    );
    assert!(messages[2].contains("while `xs` is captured by an anonymous function"), "{}", messages[2]);
}

/// Where the capture is noted (`Walker::spot`): the first name of the
/// variable in the body, not a name of another local before it (`i`), nor a
/// later one of the variable (`xs[0]`), nor one outside the function.
#[test]
fn the_capture_is_noted_at_the_first_name_of_its_variable() {
    let src = "pub fn first_name() -> F32 {
  var xs = [1.0, 2.0, 3.0, 4.0]
  xs[1] = 2.0
  app(fn(i: U32) -> F32 { F32.round_from(i) + xs[i] + xs[0] }, inout xs)
}
";
    let found = seen(src);
    let at: Vec<_> = found.iter().map(|(c, at, notes, ..)| (*c, *at, notes[1..].to_vec())).collect();
    assert_eq!(at, [(Code::E0702, (4, 70), vec![(4, 47, "captured here".to_string())])]);
}
