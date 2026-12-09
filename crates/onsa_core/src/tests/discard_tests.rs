//! W8-04 U5-3: what the patterns and the `move _` parameters bind to no
//! name (sema's `Discard`, §5.4, S-1036) is dropped by its place at the end
//! of a `let`, of an arm, of an iteration and of the body, and at an exit:
//! a value made is named first, a choice is dropped once by its place, a
//! struct pattern's last `_` drops the fields it leaves; none of a type of
//! no kind of drop at the instance. A pattern that drops a part takes the
//! element of a `for` apart by its place, not an alias (`pat::whole`).

const SRC: &str = "fn mk(n: U32) -> Buf[F32] uses {Alloc} {\n\
  Buf.zeroed(n)\n\
}\n\
fn ok(n: U32) -> Option[U32] {\n\
  if n == 0 { None } else { Some(n) }\n\
}\n\
struct P { a: Buf[F32], b: Buf[F32], c: U32 }\n\
enum E { A(Buf[F32]), B(U32), C }\n\
fn wild_let(n: U32) -> U32 uses {Alloc} {\n\
  let _ = mk(n)\n\
  n\n\
}\n\
fn pair_let(n: U32) -> U32 uses {Alloc} {\n\
  let p = (mk(n), mk(2))\n\
  let (a, _) = move p\n\
  a.len()\n\
}\n\
fn copy_let(n: U32) -> U32 {\n\
  let (a, _) = (n, 2)\n\
  a\n\
}\n\
fn rest_let(n: U32) -> U32 uses {Alloc} {\n\
  let p = P { a: mk(1), b: mk(n), c: 3 }\n\
  let P { a: a, _ } = move p\n\
  a.len()\n\
}\n\
fn param(move _: Buf[F32], n: U32) -> Option[U32] uses {Alloc} {\n\
  Some(ok(n)?)\n\
}\n\
fn some_arm(n: U32) -> U32 uses {Alloc} {\n\
  let o = Some(mk(n))\n\
  match move o {\n\
    Some(_) => 1,\n\
    None => 0,\n\
  }\n\
}\n\
fn wild_arm(n: U32) -> U32 uses {Alloc} {\n\
  let o = Some(mk(n))\n\
  var r: U32 = 0\n\
  match move o {\n\
    Some(b) if b.len() > 9 => {\n\
      r = b.len()\n\
    },\n\
    _ => {\n\
      r = 1\n\
    },\n\
  }\n\
  r\n\
}\n\
fn choice(n: U32) -> U32 uses {Alloc} {\n\
  let e = E.A(mk(n))\n\
  var r: U32 = 0\n\
  match move e {\n\
    E.A(_) | E.C => {\n\
      r = 1\n\
    },\n\
    E.B(k) => {\n\
      r = k\n\
    },\n\
  }\n\
  r\n\
}\n\
fn arm_exit(n: U32) -> Option[U32] uses {Alloc} {\n\
  let o = Some((mk(n), mk(2)))\n\
  var r: U32 = 0\n\
  match move o {\n\
    Some((a, _)) => {\n\
      r = ok(a.len())?\n\
    },\n\
    None => {},\n\
  }\n\
  Some(r)\n\
}\n\
fn for_kw(n: U32) -> U32 uses {Alloc} {\n\
  let xs = [(n, mk(n)), (n, mk(2))]\n\
  var s: U32 = 0\n\
  for (k, _) in move xs {\n\
    s = s + k\n\
  }\n\
  s\n\
}\n\
fn for_wild(n: U32) -> U32 uses {Alloc} {\n\
  let xs = [mk(n), mk(2)]\n\
  var s: U32 = 0\n\
  for _ in move xs {\n\
    s = s + 1\n\
  }\n\
  s\n\
}\n\
fn gen[T: ?Dup](move xs: [(U32, T); 2]) -> U32 uses {Alloc} {\n\
  var s: U32 = 0\n\
  for (k, _) in move xs {\n\
    s = s + k\n\
  }\n\
  s\n\
}\n\
fn uses_gen(n: U32) -> U32 uses {Alloc} {\n\
  gen([(n, n), (n, n)]) + gen([(n, mk(1)), (n, mk(n))])\n\
}\n";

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

/// A `let`: `_` of a value made names it and drops it after the statement,
/// a part of a place left by a tuple pattern or a struct pattern's last `_`
/// is dropped by its place (the fields of a type to drop alone); a part of
/// a Copy type, nothing.
#[test]
fn a_let_drops_the_parts_it_binds_to_no_name_at_its_end() {
    let f = body("t.wild_let");
    assert!(f.starts_with("let __discard: Buf[F32] = t.mk(n); drop __discard; n"), "{f}");
    let f = body("t.pair_let");
    assert!(f.contains("let a: Buf[F32] = move p.0; p.1; drop p.1; let __v"), "{f}");
    let f = body("t.rest_let");
    assert!(f.contains("let a: Buf[F32] = move p.0; drop p.1; let __v"), "{f}");
    assert!(!f.contains("p.2"), "{f}");
    assert!(!body("t.copy_let").contains("drop"), "{}", body("t.copy_let"));
}

/// A `move _` parameter is dropped at the end of the body and at an exit.
#[test]
fn a_move_wild_parameter_is_dropped_at_the_end_and_at_an_exit() {
    let f = body("t.param");
    assert!(f.contains("None => {; drop _; return std.core.Option__U32.None"), "{f}");
    assert!(f.ends_with("drop _; __v"), "{f}");
}

/// The arms: of `Some(_)` the payload at the end of the arm; of a `_` arm
/// the whole head there, after a guard that is false too (the arm with the
/// guard drops nothing of it before its body); of a choice, its place once.
#[test]
fn an_arm_drops_what_it_binds_to_no_name_at_its_end() {
    let f = body("t.some_arm");
    assert!(f.contains("Some => {; drop payload(o, Some, 0); 1:U32"), "{f}");
    let f = body("t.wild_arm");
    assert!(f.contains("} or {; r = 1:U32; drop o via __drop.N24_std.core.Option__Buf_F32; leave"), "{f}");
    assert_eq!(f.matches("drop o").count(), 1, "{f}");
    let f = body("t.choice");
    assert!(f.contains("r = 1:U32; drop e via __drop.N3_t.E; leave"), "{f}");
    assert_eq!(f.matches("drop e").count(), 1, "{f}");
}

/// An exit in an arm drops the part its pattern binds to no name, after
/// its bindings (sema's order), and the end of the arm too.
#[test]
fn an_exit_drops_the_parts_bound_to_no_name() {
    let f = body("t.arm_exit");
    assert!(f.contains("drop a; drop payload(o, Some, 0).1; return std.core.Option__U32.None"), "{f}");
    assert_eq!(f.matches("drop payload(o, Some, 0).1").count(), 2, "{f}");
}

/// An owned `for` drops at the end of each iteration the element `for _`
/// binds to no name and the part `for (k, _)` leaves, of the element by its
/// place (no alias, whose root V-11 refuses); of an instance where the part
/// is Copy, nothing, the element read by an alias as before.
#[test]
fn an_owned_for_drops_the_parts_at_the_end_of_an_iteration() {
    let f = body("t.for_kw");
    assert!(f.contains("let k: U32 = xs[known __i].0; s = (s + k); drop xs[known __i].1"), "{f}");
    assert!(!f.contains("__tuple"), "{f}");
    let f = body("t.for_wild");
    assert!(f.contains("s = (s + 1:U32); drop xs[known __i]"), "{f}");
    let f = body("t.gen__Buf_F32");
    assert!(f.contains("drop xs[known __i].1") && !f.contains("__tuple"), "{f}");
    let f = body("t.gen__U32");
    assert!(f.contains("alias __tuple: (U32, U32) = xs[known __i]") && !f.contains("drop"), "{f}");
}
