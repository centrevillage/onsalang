//! W8-04 U5-2: the rest of an owned `for` an exit leaves (S-1037): the
//! elements after `__i` of an array of elements to drop at the instance,
//! of each owned `for` the exit leaves; the container of a `Buf` at a
//! `return` and after the loop, not at a `break`; and the head of an owned
//! `for` or `match` taken first where sema records that it is written
//! while it is open (R-548): of a Copy head in the body of a `for` or a
//! guard alone.

const SRC: &str = "fn mk(n: U32) -> Buf[F32] uses {Alloc} {\n  Buf.zeroed(n)\n}\n\
fn ok(n: U32) -> Option[U32] {\n  if n == 0 { None } else { Some(n) }\n}\n\
fn brk(n: U32) -> U32 uses {Alloc} {\n  let xs = [mk(1), mk(n), mk(5)]\n  var s: U32 = 0\n  \
for x in move xs {\n    if x.len() == n {\n      break\n    }\n    s = s + x.len()\n  }\n  s\n}\n\
fn ret(n: U32) -> U32 uses {Alloc} {\n  let xs = [mk(1), mk(n)]\n  for x in move xs {\n    \
if x.len() == n {\n      return 9\n    }\n  }\n  0\n}\n\
fn tried(n: U32) -> Option[U32] uses {Alloc} {\n  let xs = [mk(1), mk(n)]\n  var s: U32 = 0\n  \
for x in move xs {\n    s = s + ok(x.len())?\n  }\n  Some(s)\n}\n\
fn nested(n: U32) -> U32 uses {Alloc} {\n  let xs = [[mk(1), mk(2)], [mk(3), mk(n)]]\n  for row in move xs {\n    \
for x in move row {\n      if x.len() == n {\n        return 9\n      }\n    }\n  }\n  0\n}\n\
fn buf_brk(n: U32) -> F32 uses {Alloc} {\n  let b = mk(n)\n  var s: F32 = 0.0\n  for x in move b {\n    \
if x == 1.0 {\n      break\n    }\n    s = s + x\n  }\n  s\n}\n\
fn buf_ret(n: U32) -> F32 uses {Alloc} {\n  let b = mk(n)\n  for x in move b {\n    \
if x == 1.0 {\n      return x\n    }\n  }\n  0.0\n}\n\
fn made(n: U32) -> U32 uses {Alloc} {\n  for x in [mk(1), mk(n)] {\n    if x.len() == n {\n      \
break\n    }\n  }\n  0\n}\n\
fn made_buf(n: U32) -> F32 uses {Alloc} {\n  var s: F32 = 0.0\n  for x in mk(n) {\n    s = s + x\n  }\n  s\n}\n\
fn one[T: ?Dup](x: T) -> U32 {\n  1\n}\n\
fn gen[T: ?Dup](move xs: [T; 2]) -> U32 uses {Alloc} {\n  var s: U32 = 0\n  for x in move xs {\n    \
if s == 1 {\n      break\n    }\n    s = s + one(x)\n  }\n  s\n}\n\
fn uses_gen(n: U32) -> U32 uses {Alloc} {\n  gen([n, n]) + gen([mk(1), mk(n)])\n}\n\
fn pairs(n: U32) -> U32 uses {Alloc} {\n  let xs = [(mk(1), mk(2)), (mk(n), mk(4))]\n  var s: U32 = 0\n  \
for (a, b) in move xs {\n    if a.len() == n {\n      break\n    }\n    s = s + b.len()\n  }\n  s\n}\n\
fn copy_for() -> U32 {\n  var xs: [U32; 2] = [1, 2]\n  var s: U32 = 0\n  for x in move xs {\n    \
xs[1] = 50\n    s = s + x\n  }\n  s\n}\n\
fn copy_arm() -> U32 {\n  var o: Option[U32] = Some(3)\n  var r: U32 = 0\n  match move o {\n    \
Some(v) => {\n      o = None\n      r = v\n    },\n    None => {},\n  }\n  r\n}\n\
fn affine_arm(n: U32) -> U32 uses {Alloc} {\n  var o = Some(mk(n))\n  var r: U32 = 0\n  match move o {\n    \
Some(b) => {\n      o = None\n      r = b.len()\n    },\n    None => {},\n  }\n  r\n}\n";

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

/// The rest loop of the elements of `seq` after `i`, to `n`.
fn rest(seq: &str, i: &str, n: u32) -> String {
    format!("let __from: U32 = ({i} +% 1:U32); for __j in __from..{n}:U32 {{; drop {seq}[known __j]; ")
}

/// A `break`, a `return` and a `?` of an owned `for` over an array of
/// elements to drop drop those after `__i`, before the binding (sema's
/// order), the index of the element known in range.
#[test]
fn an_exit_drops_the_elements_not_iterated() {
    let f = body("t.brk");
    assert!(f.contains(&format!("{}drop x; break", rest("xs", "__i", 3))), "{f}");
    let f = body("t.ret");
    assert!(f.contains(&format!("{}drop x; return 9:U32", rest("xs", "__i", 2))), "{f}");
    let f = body("t.tried");
    assert!(f.contains(&format!("{}drop x; return std.core.Option__U32.None", rest("xs", "__i", 2))), "{f}");
    // The end of the loop leaves no element: nothing after it.
    assert!(body("t.brk").ends_with("s = (s + len(span(x))); drop x; s"), "{}", body("t.brk"));
}

/// A `return` in two owned `for`s drops the rest of each, the outer first
/// (sema's order), each by its own `__i`.
#[test]
fn a_return_in_two_owned_fors_drops_the_rest_of_each() {
    let f = body("t.nested");
    let outer = "let __from@6: U32 = (__i@4 +% 1:U32); for __j@7 in __from@6..2:U32 {; \
drop xs[known __j@7] via __drop.A2_Buf_F32; ";
    let inner = "let __from@8: U32 = (__i@5 +% 1:U32); for __j@9 in __from@8..2:U32 {; drop row[known __j@9]; ";
    assert!(f.contains(&format!("{outer}{inner}drop x; return 9:U32")), "{f}");
}

/// The container of a `Buf` is dropped once: after the loop, which a
/// `break` reaches (none at it), and at a `return`.
#[test]
fn the_container_of_a_buf_is_dropped_after_the_loop_and_at_a_return() {
    let f = body("t.buf_brk");
    assert_eq!(f.matches("drop b").count(), 1, "{f}");
    assert!(f.contains("{; break; s = (s + x); drop b; s"), "{f}");
    let f = body("t.buf_ret");
    assert_eq!(f.matches("drop b").count(), 2, "{f}");
    assert!(f.contains("{; drop b; return x; drop b; 0.0:F32"), "{f}");
}

/// A value made is iterated as `__seq`, whose rest and container are dropped the same way.
#[test]
fn the_rest_of_a_value_made_is_of_its_name() {
    let f = body("t.made");
    assert!(f.contains(&format!("{}drop x; break", rest("__seq", "__i", 2))), "{f}");
    let f = body("t.made_buf");
    assert!(f.starts_with("let s: F32 = 0.0:F32; let __seq: Buf[F32] = t.mk(n)"), "{f}");
    assert!(f.ends_with("s = (s + x); drop __seq; s"), "{f}");
}

/// No rest loop of elements of no kind of drop at the instance: of an
/// instance of a generic at `U32` none, at `Buf[F32]` one.
#[test]
fn no_rest_of_elements_not_to_drop() {
    let f = body("t.gen__U32");
    assert!(!f.contains("__from") && !f.contains("drop"), "{f}");
    let f = body("t.gen__Buf_F32");
    assert!(f.contains(&format!("{}drop x; break", rest("xs", "__i", 2))), "{f}");
}

/// The rest of a `for` of a pair is the whole of each element left (U3-2
/// from): its bindings of the iteration are dropped by their own points.
#[test]
fn the_rest_of_a_pair_is_of_whole_elements() {
    let f = body("t.pairs");
    let r = "let __from: U32 = (__i +% 1:U32); for __j in __from..2:U32 {; drop xs[known __j] via __drop.T2_Buf_F32_Buf_F32; ";
    assert!(f.contains(&format!("{r}drop a; drop b; break")), "{f}");
}

/// The head is taken first where it is written while it is open (R-548): a
/// Copy head in the body of a `for`, an Affine head in an arm's body; a
/// Copy head an arm's body writes is not (its bindings are made before).
#[test]
fn a_head_written_while_it_is_open_is_taken_first() {
    let f = body("t.copy_for");
    assert!(f.contains("let __seq: [U32; 2] = xs; for __i in 0:U32..2:U32 {; let x: U32 = __seq[known __i]"), "{f}");
    let f = body("t.affine_arm");
    assert!(f.contains("let __match: std.core.Option__Buf_F32 = move o; switch __match"), "{f}");
    assert!(f.contains("let b: Buf[F32] = move payload(__match, Some, 0)"), "{f}");
    let f = body("t.copy_arm");
    assert!(!f.contains("let __match"), "{f}");
}

/// R-612: an element with no drop point on any path is taken before
/// the diverging body. A path out still drops the unnamed part once.
#[test]
fn unnamed_elements_of_diverging_loops_are_taken() {
    let cases = [
        ("empty", "Buf[F32]", 0, "_", "panic(\"x\")"),
        ("one", "Buf[F32]", 1, "_", "panic(\"x\")"),
        ("pair", "(Buf[F32], U32)", 2, "(_, _)", "while true {}"),
        ("parts", "Parts", 2, "Parts { b: _, n: _ }", "if c { panic(\"a\") } else { panic(\"b\") }"),
        ("ret", "Buf[F32]", 2, "_", "return"),
        ("brk", "Buf[F32]", 2, "_", "break"),
        ("cont", "Buf[F32]", 2, "_", "continue"),
        ("falls", "Buf[F32]", 2, "_", "if c { panic(\"x\") }"),
    ];
    let mut src = String::from(
        "struct Parts { b: Buf[F32], n: U32 }
fn gen[T: ?Dup](move xs: [T; 2]) uses {Alloc} { for _ in move xs { panic(\"x\") } }
fn nested(move rows: [[Buf[F32]; 2]; 2]) uses {Alloc} {
  for xs in move rows { for _ in move xs { panic(\"x\") } }
}
fn call(move xs: [Buf[F32]; 2]) uses {Alloc} { gen(move xs) }
",
    );
    for (name, ty, n, pat, body) in cases {
        src.push_str(&format!(
            "fn {name}(move xs: [{ty}; {n}], c: Bool) uses {{Alloc}} {{ for {pat} in move xs {{ {body} }} }}\n"
        ));
    }
    let m = super::core(&src);
    let empty = crate::dump::dump_item(&m, "t.empty");
    assert!(empty.contains("fn t.empty") && !empty.contains("xs["), "{empty}");
    for name in ["one", "pair", "parts", "nested", "gen__Buf_F32"] {
        let d = crate::dump::dump_item(&m, &format!("t.{name}"));
        assert_eq!(d.matches("move xs[known __i").count(), 1, "{name}: {d}");
        assert!(!d.contains("drop xs["), "{d}");
    }
    for name in ["ret", "brk", "cont", "falls"] {
        let d = crate::dump::dump_item(&m, &format!("t.{name}"));
        assert_eq!(d.matches("drop xs[known __i").count(), 1, "{d}");
        assert!(!d.contains("move xs["), "{d}");
    }
}
