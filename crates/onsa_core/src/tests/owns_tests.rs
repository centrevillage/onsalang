//! W8-04 U1: of the Core of the lowering, which values are Copy
//! (`TyFacts::copy`, from sema's kind of each declaration), a binding sema
//! makes a borrow of one place of a type not Copy named by an `alias` of
//! that place (an arm, a destructuring `let`, a borrowing `for`), and a
//! `let` that names a value not Copy it does not own marked `unowned`
//! (`owns::let_kind`: tails that all read places, an owned tail named
//! `__owned` in its arm first; of the lowering and of the normalization's
//! `order::tree::hold`). The dump shows the mark.

const SRC: &str = "pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\n\
pub struct C {\n  a: U32,\n  f: fn(U32) -> U32,\n}\n\
pub struct W[T: ?Dup] {\n  x: T,\n}\n\
fn len_of(b: Buf[F32]) -> U32 {\n  b.len()\n}\n\
fn two(b: Buf[F32], k: U32) -> U32 {\n  b.len() + k\n}\n\
fn eat(move b: Buf[F32], k: U32) -> U32 uses {Alloc} {\n  b.len() + k\n}\n\
fn bump(inout k: U32) -> U32 {\n  k = k + 1\n  k\n}\n\
fn pick(p: (U32, U32), k: U32) -> U32 {\n  p.0 + k\n}\n\
fn mkh(n: U32) -> H uses {Alloc} {\n  H { b: Buf.zeroed(n), n: n }\n}\n\
fn eat_ref(h: H) -> U32 {\n  h.n\n}\n\
pub fn kinds(s: Span[F32], f: fn(U32) -> U32, c: C, h: H, wu: W[U32], wb: W[Buf[F32]], o: Option[U32], oh: Option[H]) -> U32 {\n  0\n}\n\
pub fn arm(o: Option[H]) -> U32 {\n  match o {\n    Some(h) => len_of(h.b) + h.n,\n    None => 0,\n  }\n}\n\
pub fn arm_copy(o: Option[U32]) -> U32 {\n  match o {\n    Some(v) => v,\n    None => 0,\n  }\n}\n\
pub fn destr(p: (H, U32)) -> U32 {\n  let (a, k) = p\n  len_of(a.b) + k\n}\n\
pub fn each(hs: [H; 2]) -> U32 {\n  var s: U32 = 0\n  for h in hs {\n    s = s + len_of(h.b)\n  }\n  s\n}\n\
pub fn multi(c: Bool, p: (H, U32), q: (H, U32)) -> U32 {\n  let (a, k) = if c { p } else { q }\n  len_of(a.b) + k\n}\n\
pub fn e2(c: Bool, h1: H, h2: H) -> U32 {\n  let t = if c { h1.b } else { h2.b }\n  t.len()\n}\n\
pub fn e7(c: Bool, n: U32, h2: H) -> U32 uses {Alloc} {\n  eat_ref(if c { mkh(n) } else { h2 })\n}\n\
pub fn held(c: Bool, h1: H, h2: H, inout k: U32) -> U32 {\n  two(if c { h1.b } else { h2.b }, bump(inout k))\n}\n\
pub fn held_copy(c: Bool, p: (U32, U32), q: (U32, U32), inout k: U32) -> U32 {\n  pick(if c { p } else { q }, bump(inout k))\n}\n\
pub fn owned(c: Bool, n: U32) -> U32 uses {Alloc} {\n  eat(if c { Buf.zeroed(n) } else { Buf.zeroed(n) }, 1)\n}\n\
pub fn or_panic(c: Bool, h1: H) -> U32 {\n  let t = if c { h1.b } else { panic(\"no\") }\n  t.len()\n}\n\
pub fn seq(hs: [H; 2], i: U32) -> F32 {\n  var s: F32 = 0.0\n  for x in hs[i].b {\n    s = s + x\n  }\n  s\n}\n";

fn module() -> &'static crate::ir::Module {
    use std::sync::OnceLock;
    static M: OnceLock<crate::ir::Module> = OnceLock::new();
    M.get_or_init(|| crate::tests::core(SRC))
}

/// The Core of the function `t.<name>` of [`SRC`], its lines trimmed.
fn item(name: &str) -> Vec<String> {
    let d = crate::dump::dump_item(module(), &format!("t.{name}"));
    assert!(!d.is_empty(), "no function t.{name}");
    d.lines().map(|l| l.trim().to_string()).collect()
}

/// Whether a line of the Core of `t.<name>` begins with `line`.
fn has(name: &str, line: &str) -> bool {
    item(name).iter().any(|l| l.starts_with(line))
}

/// `TyFacts::copy`: a view and a function pointer are Copy (sema gives them
/// no kind), a struct of Copy fields is, one that holds a `Buf` is not, and
/// of a generic struct, each instance by its arguments; an enum by its payloads.
#[test]
fn a_type_is_copy_by_its_declaration_and_its_parts() {
    let m = module();
    let f = m.fns.iter().find(|f| f.name == "t.kinds").expect("t.kinds");
    let copy: Vec<bool> = f.params.iter().map(|p| m.facts(p.ty).copy).collect();
    assert_eq!(copy, [true, true, true, false, true, false, true, false], "s f c h wu wb o oh");
}

/// A binding sema makes a borrow, of one place of a type not Copy: an
/// `alias` of the place (of a payload, a field, an element); of a Copy
/// type, a `let` of the value.
#[test]
fn a_borrowing_binding_of_one_place_not_copy_is_an_alias() {
    assert!(has("arm", "alias h: t.H = payload(o, Some, 0)"), "{:#?}", item("arm"));
    assert!(has("arm_copy", "let v: U32 = payload(o, Some, 0)"), "{:#?}", item("arm_copy"));
    assert!(has("destr", "alias a: t.H = p.0") && has("destr", "let k: U32 = p.1"), "{:#?}", item("destr"));
    assert!(has("each", "alias h: t.H = hs[known __i]"), "{:#?}", item("each"));
}

/// `materialize` names a place of a type not Copy by an `alias`, a `Buf`
/// too (no aggregate): the sequence of a `for`.
#[test]
fn a_place_not_copy_is_named_by_an_alias() {
    assert!(has("seq", "alias __seq: Buf[F32] = hs[i].0"), "{:#?}", item("seq"));
}

/// A `let` of a value not Copy it does not own is `unowned`: tails that
/// read places (`e2`; the tuple a destructuring reads, its parts aliases),
/// one owned tail named in its arm first (`e7`, the temporary its call
/// borrows, W8-04 U4-2), and a value the
/// normalization holds (`held`). Of a Copy type or of owned tails, a `let`.
#[test]
fn a_let_of_a_value_it_does_not_own_is_unowned() {
    assert!(has("e2", "let unowned t: Buf[F32] = if c {"), "{:#?}", item("e2"));
    let multi = item("multi");
    assert!(multi.iter().any(|l| l.starts_with("let unowned __tuple: (t.H, U32) = if c {")), "{multi:#?}");
    assert!(multi.iter().any(|l| l == "alias a: t.H = __tuple.0"), "{multi:#?}");
    let e7 = item("e7");
    let at =
        e7.iter().position(|l| l.starts_with("let unowned __t: t.H = if c {")).unwrap_or_else(|| panic!("{e7:#?}"));
    assert_eq!(e7[at + 1..at + 3], ["let __tmp: t.H = t.mkh(n)", "__tmp"], "{e7:#?}");
    assert!(has("held", "let unowned __t") && !has("held_copy", "let unowned"), "{:#?}", item("held"));
    assert!(has("held_copy", "let __t"), "{:#?}", item("held_copy"));
    assert!(has("owned", "let __t: Buf[F32] = if c {") && !has("owned", "let unowned"), "{:#?}", item("owned"));
    // A tail that panics gives no value: nothing to own.
    let or_panic = item("or_panic");
    assert!(or_panic.iter().any(|l| l == "let unowned t: Buf[F32] = if c {"), "{or_panic:#?}");
    assert!(!or_panic.iter().any(|l| l.contains("__owned")), "{or_panic:#?}");
}

/// `owns::let_kind` of a place itself: `Unowned`, of a type not Copy; of
/// one Copy, `Value`. Nothing is named.
#[test]
fn a_place_itself_is_unowned_unless_copy() {
    use crate::ir::{Expr, ExprKind, LocalId, LocalKind, Types};
    let place = || Expr::new(Types::U32, onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0), ExprKind::Local(LocalId(0)));
    let mut temp = |_| -> LocalId { panic!("named a part of a place") };
    assert_eq!(crate::owns::let_kind(&mut place(), false, &mut temp), LocalKind::Unowned);
    assert_eq!(crate::owns::let_kind(&mut place(), true, &mut temp), LocalKind::Value);
}

/// W8-04 U3-1: the one mouth of the lowering (`lower_expr`, the outcomes of
/// sema): a value taken of a type not Copy, as made, is a `Move` of its
/// place (of an instance of a generic too: a Copy one reads, a `Release`
/// and a `Dup` too, decision 1, 3); a head stays a place, not taken; the
/// array of `from_fn` is given; a place moved to itself is folded to a read.
const TAKEN: &str = "use std.array\n\
pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\n\
fn mk(n: U32) -> Buf[F32] uses {Alloc} {\n  Buf.zeroed(n)\n}\n\
fn take(move b: Buf[F32]) -> U32 uses {Alloc} {\n  b.len()\n}\n\
fn keep[T: ?Dup](move x: T) -> T {\n  x\n}\n\
fn dupit[T](move x: T) -> (T, T) {\n  (x, x)\n}\n\
pub flow cnt() -> F32 at sample {\n  let n = prev~(^n) + 1.0\n  n\n}\n\
pub struct Poly {\n  voices: [cnt.State; 2],\n  n: U32,\n}\n\
pub fn generic(n: U32) -> U32 uses {Alloc} {\n  let k = keep(n)\n  let b = keep(mk(n))\n  let p = dupit(n)\n  k + b.len() + p.0\n}\n\
pub fn heads(move o: Option[Buf[F32]], move xs: [Buf[F32]; 2], move t: (Buf[F32], U32)) -> U32 uses {Alloc} {\n  \
var s: U32 = 0\n  match move o {\n    Some(b) => {\n      s = take(move b)\n    },\n    None => {},\n  }\n  \
for x in move xs {\n    s = s + take(move x)\n  }\n  let (a, k) = move t\n  s + take(move a) + k\n}\n\
pub fn tried(move o: Option[Buf[F32]]) -> Option[U32] uses {Alloc} {\n  let b = o?\n  Some(take(move b))\n}\n\
pub fn poly(n: U32) -> U32 {\n  let p = Poly { voices: array.from_fn(fn(_) { cnt.init(48000.0) }), n: n }\n  p.n\n}\n\
pub fn self_move(n: U32) -> U32 uses {Alloc} {\n  var b = mk(n)\n  b = move b\n  b.len()\n}\n";

#[test]
fn a_value_taken_is_a_move_and_a_head_stays_a_place() {
    let m = crate::tests::core_unnormalized(TAKEN);
    let item = |name: &str| crate::dump::dump_item(&m, &format!("t.{name}"));
    // The instances: of `U32` reads, of `Buf[F32]` a `Move`.
    assert!(item("keep__U32").contains("-> U32 {\n  x\n}"), "{}", item("keep__U32"));
    assert!(item("keep__Buf_F32").contains("\n  move x\n}"), "{}", item("keep__Buf_F32"));
    assert!(item("dupit__U32").contains("(x, x)"), "{}", item("dupit__U32"));
    let g = item("generic");
    assert!(g.contains("t.keep__U32(move n)") && g.contains("t.keep__Buf_F32(move t.mk(n))"), "{g}");
    // The heads: no `__match`, `__seq`, `__tuple` nor `__try` of a `Move`;
    // the owned bindings of a type not Copy, and `?`, move the paths (U3-2).
    let h = format!("{}{}", item("heads"), item("tried"));
    assert!(h.contains("switch o {") && h.contains("let b: Buf[F32] = move payload(o, Some, 0)"), "{h}");
    assert!(h.contains("let x: Buf[F32] = move xs[known __i]") && h.contains("let a: Buf[F32] = move t.0"), "{h}");
    assert!(h.contains("let k: U32 = t.1") && h.contains("t.take(move move b)"), "{h}");
    assert!(item("tried").contains("      move payload(o, Some, 0)\n"), "{}", item("tried"));
    assert!(["__match", "__seq", "__tuple", "__try"].iter().all(|t| !h.contains(t)), "{h}");
    // `from_fn` builds where its value goes, of no local taken (W8-07).
    let poly = item("poly");
    assert!(poly.contains("t.Poly { voices: build __i < 2 call {") && !poly.contains("move"), "{poly}");
    // `b = move b` folded: a read of `b`, which stays live (V-11 passes),
    // dropped at the end of the body after its value (U4-1).
    let f = item("self_move");
    assert!(f.contains("\n  b\n  let __v: U32 = len(span(b))\n  drop b\n") && !f.contains("b = "), "{f}");
}

/// W8-04 U3-2: of an arm with a guard, an owned binding of a type not Copy
/// is bound once the guard passes, which reads it by an alias of its place
/// (§7, E0715); a binding of a type Copy is bound before it. `?` moves the
/// payload it returns too. A head of tails that are places owns nothing.
const GUARDED: &str = "pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\n\
fn take(move b: Buf[F32]) -> U32 uses {Alloc} {\n  b.len()\n}\n\
fn eat(move o: Option[Buf[F32]]) -> U32 uses {Alloc} {\n  0\n}\n\
pub fn guarded(move o: Option[Buf[F32]], k: U32) -> U32 uses {Alloc} {\n  var r: U32 = 0\n  match move o {\n    \
x if k > 3 => {\n      r = eat(move x)\n    },\n    Some(b) if b.len() > 2 => {\n      r = take(move b)\n    },\n    \
y => {\n      r = eat(move y)\n    },\n  }\n  r\n}\n\
pub fn paths(move h: H) -> U32 uses {Alloc} {\n  var r: U32 = 0\n  match move h {\n    \
H { b: b, n: k } if k > b.len() => {\n      r = take(move b)\n    },\n    H { b: b, n: _ } => {\n      r = take(move b)\n    },\n  }\n  r\n}\n\
pub fn err(move r: Result[Buf[F32], Buf[F32]]) -> Result[U32, Buf[F32]] uses {Alloc} {\n  let b = r?\n  Ok(take(move b))\n}\n\
pub fn tails(c: Bool, xs: [Buf[F32]; 2], ys: [Buf[F32]; 2]) -> U32 {\n  var s: U32 = 0\n  \
for b in if c { xs } else { ys } {\n    s = s + b.len()\n  }\n  s\n}\n";

#[test]
fn the_owned_bindings_of_an_arm_with_a_guard_are_bound_once_it_passes() {
    let m = crate::tests::core_unnormalized(GUARDED);
    let item = |name: &str| crate::dump::dump_item(&m, &format!("t.{name}"));
    let g = item("guarded");
    // The whole: no `Move` before the guard, nor an alias of it, which the
    // guard does not read.
    let at = |s: &str| g.find(s).unwrap_or_else(|| panic!("no {s:?} in {g}"));
    assert!(!g.contains("alias x@") && at("if (k > 3:U32) {") < at("= move o\n"), "{g}");
    // A path: the guard reads the alias, then the payload moves.
    assert!(g.contains("alias b@") && g.contains("if (len(span(b@"), "{g}");
    assert!(at("if (len(span(b@") < at("= move payload(o, Some, 0)\n"), "{g}");
    assert_eq!(g.matches("move o\n").count(), 2, "{g}");
    let p = item("paths");
    // Of a type Copy, before the guard; the guard reads both.
    let pat = |s: &str| p.find(s).unwrap_or_else(|| panic!("no {s:?} in {p}"));
    assert!(pat("let k: U32 = h.1") < pat("if (k > len(span(b@") && pat("if (k >") < pat("= move h.0\n"), "{p}");
    let e = item("err");
    assert!(e.contains("move payload(r, Ok, 0)") && e.contains(".Err(move payload(r, Err, 0))"), "{e}");
    assert!(item("tails").contains("let unowned __seq: [Buf[F32]; 2] = if c {"), "{}", item("tails"));
    assert_eq!(crate::verify::verify_form(&m, m.form), Ok(()));
}
