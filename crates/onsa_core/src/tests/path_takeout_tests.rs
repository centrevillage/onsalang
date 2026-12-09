//! W8-04 U8: a path of fields taken out of an owned binding (sema's `Rest`
//! point, S-85, S-1034, §5.2). The lowering drops the rest of the root there
//! (each sibling of each step of a kind of drop at the instance, the outer
//! step first) and takes the path (its `Move`, of a Copy one its read), with
//! nothing between, and names no root; a head of such a path is a value
//! made. The root has no drop at its end where every path took it out, one
//! `if_live` where one did; a take-out a use after reverts leaves the drop of
//! the whole. A read of the rest before it, of an operand before, is named
//! before the drop (the normalization, N1).

const SRC: &str = "pub struct H { a: Buf[F32], b: Buf[F32], n: U32 }
pub struct V { h: H, c: Buf[F32] }
pub struct O { o: Option[Buf[F32]], b: Buf[F32] }
pub struct A { xs: [Buf[F32]; 2], b: Buf[F32] }
pub struct RW { r: Result[Buf[F32], U32], b: Buf[F32] }
pub struct PR { p: (Buf[F32], Buf[F32]), b: Buf[F32] }
pub struct W[T] { x: T, b: Buf[F32] }
pub flow lp(x: F32 at sample) -> F32 at sample { x * 0.5 }
pub struct S { a: [lp.State; 2], n: U32 }
fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
fn mkh(n: U32) -> H uses {Alloc} { H { a: mk(n), b: mk(n), n: n } }
fn take(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }
fn f1[T](n: U32, move x: T) -> U32 uses {Alloc} { n }
fn tail(move h: H) -> Buf[F32] uses {Alloc} { h.a }
fn arg(move h: H) -> U32 uses {Alloc} { take(move h.a) }
fn bound(move h: H) -> U32 uses {Alloc} {
  let x = move h.a
  take(move x)
}
fn nested(move v: V) -> U32 uses {Alloc} { take(move v.h.a) }
fn heads(move o: O, move a: A, move pr: PR) -> U32 uses {Alloc} {
  var s: U32 = match move o.o { Some(b) => take(move b), None => 0 }
  for x in move a.xs { s = s + take(move x) }
  let (x, y) = move pr.p
  s + take(move x) + take(move y)
}
fn tried(move rw: RW) -> Result[U32, U32] uses {Alloc} {
  let b = rw.r?
  Ok(take(move b))
}
fn one_side(move h: H, c: Bool) -> U32 uses {Alloc} { if c { take(move h.a) } else { 7 } }
fn brk(move h: H, k: U32) -> U32 uses {Alloc} {
  var t: U32 = 0
  for i in 0..<k {
    if i == 1 {
      t = t + take(move h.a)
      break
    }
  }
  t
}
fn again(k: U32) -> U32 uses {Alloc} {
  var h = mkh(1)
  var t: U32 = 0
  for i in 0..<k {
    t = t + take(move h.a)
    h = mkh(i)
  }
  t
}
fn g[T](move w: W[T]) -> T uses {Alloc} { w.x }
fn gr[T](move w: W[T]) -> (T, U32) uses {Alloc} { (w.x, w.b.len()) }
fn pre[T](move w: W[T]) -> U32 uses {Alloc} { f1(w.b.len(), w.x) }
fn eat(move s: lp.State) -> U32 { 7 }
fn no_drop(move w: S) -> U32 {
  var t: U32 = 0
  for s in move w.a { t = t + eat(move s) }
  t
}
pub fn use_all() -> U32 uses {Alloc} {
  let a = g(W { x: 1, b: mk(1) })
  let (b, n) = gr(W { x: 2, b: mk(1) })
  a + b + n + pre(W { x: 3, b: mk(2) })
}
";

fn module() -> &'static crate::ir::Module {
    use std::sync::OnceLock;
    static M: OnceLock<crate::ir::Module> = OnceLock::new();
    M.get_or_init(|| super::core(SRC))
}

/// The Core of the function `name`, its lines trimmed and joined by `; `.
fn body(name: &str) -> String {
    let d = crate::dump::dump_item(module(), name);
    assert!(!d.is_empty(), "no function {name}:\n{}", crate::dump::dump(module()));
    d.lines().skip(1).map(str::trim).filter(|l| !l.is_empty() && *l != "}").collect::<Vec<_>>().join("; ")
}

/// Of each position (a tail, an argument, a `let`, a nested path), the rest
/// dropped there, surely, then the path taken; no drop of the root after.
#[test]
fn the_rest_of_a_binding_is_dropped_where_its_path_is_taken() {
    assert_eq!(body("t.tail"), "drop h.1; move h.0");
    assert_eq!(body("t.arg"), "drop h.1; t.take(move move h.0)");
    assert_eq!(body("t.bound"), "drop h.1; let x: Buf[F32] = move h.0; t.take(move move x)");
    assert_eq!(body("t.nested"), "drop v.1; drop v.0.1; t.take(move move v.0.0)");
}

/// A head of a path taken out (`match move`, `for … in move`, a `let` that
/// takes a value apart, `?`) is a value made: named by a `let` that owns it
/// after the rest is dropped, its parts moved by the bindings.
#[test]
fn a_head_of_a_path_of_a_binding_is_a_value_made() {
    let h = body("t.heads");
    for want in [
        "drop o.1; let __match: std.core.Option__Buf_F32 = move o.0; let s: U32 = switch __match {",
        "drop a.1; let __seq: [Buf[F32]; 2] = move a.0; for __i in 0:U32..2:U32 {",
        "drop pr.1; let __tuple: (Buf[F32], Buf[F32]) = move pr.0; let x@6: Buf[F32] = move __tuple.0",
    ] {
        assert!(h.contains(want), "{want}\n{h}");
    }
    assert_eq!(h.matches("drop ").count(), 3, "the rests alone, no drop of a root: {h}");
    let t = body("t.tried");
    assert!(t.starts_with("drop rw.1; let __try: std.core.Result__Buf_F32__U32 = move rw.0;"), "{t}");
}

/// Taken out on one path (a branch, before a `break`): the root dropped
/// at its end if live; taken out in each iteration of a loop that assigns
/// it again: dropped at its end surely.
#[test]
fn a_root_taken_out_on_one_path_is_dropped_if_live() {
    let o = body("t.one_side");
    assert!(o.contains("if c {; drop h.1; t.take(move move h.0); } else {"), "{o}");
    assert!(o.ends_with("drop if_live h via __drop.N3_t.H; __v"), "{o}");
    let b = body("t.brk");
    assert!(b.contains("drop h.1; let __t: U32 = t.take(move move h.0); t = (t + __t); break"), "{b}");
    assert!(b.ends_with("drop if_live h via __drop.N3_t.H; t"), "{b}");
    let a = body("t.again");
    assert!(a.contains("drop h.1; let __t: U32 = t.take(move move h.0); t = (t + __t); h = t.mkh(i)"), "{a}");
    assert!(a.ends_with("drop h via __drop.N3_t.H; t"), "{a}");
}

/// An instance of a generic at a Copy type (the one Dup value taken out of
/// a binding that reaches Core): the path read after the rest is dropped;
/// a take-out reverted by a use after (`w.b.len()`) keeps the drop of the
/// whole and drops no rest; a read of the rest in an operand before the
/// path is named before the drop (the normalization, N1).
#[test]
fn an_instance_takes_a_path_of_a_binding_by_its_type() {
    assert_eq!(body("t.g__U32"), "drop w.1; w.0");
    assert_eq!(body("t.gr__U32"), "let __v: (U32, U32) = (w.0, len(span(w.1))); drop w via __drop.N8_t.W__U32; __v");
    assert_eq!(body("t.pre__I32"), "let __t: U32 = len(span(w.1)); drop w.1; t.f1__I32(__t, move w.0)");
}

/// A path taken out of a root of no kind of drop (the state of a flow):
/// `drops::take_out` lets it be, and it is read where it is taken (a `Move`
/// of the path would be on the base of an index, which V-11 refuses).
#[test]
fn a_path_of_a_root_of_no_drop_is_read() {
    let b = body("t.no_drop");
    assert!(b.contains("let s: t.lp.State = w.0[known __i];") && !b.contains("drop"), "{b}");
}
