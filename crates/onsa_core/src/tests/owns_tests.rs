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
pub fn owned(c: Bool, n: U32) -> U32 uses {Alloc} {\n  two(if c { Buf.zeroed(n) } else { Buf.zeroed(n) }, 1)\n}\n\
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
/// one owned tail named in its arm first (`e7`), and a value the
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
    assert_eq!(e7[at + 1..at + 3], ["let __owned: t.H = t.mkh(n)", "__owned"], "{e7:#?}");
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
