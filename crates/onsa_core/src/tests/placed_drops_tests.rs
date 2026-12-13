//! W8-04 U4-1: the `Drop`s the lowering places of sema's drop points of the
//! owned locals: at the end of a scope (`End`, found by the binding) and at
//! an exit (`Exit`, found by the exit), in sema's order, after the value
//! (named first unless no drop changes it), `IfLive` where sema is not sure;
//! none of a type of no kind of drop, nor of the other kinds of point yet.

const SRC: &str = "pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\n\
fn mk(n: U32) -> Buf[F32] uses {Alloc} {\n  Buf.zeroed(n)\n}\n\
fn mkh(n: U32) -> H uses {Alloc} {\n  H { b: mk(n), n: n }\n}\n\
fn take(move b: Buf[F32]) -> U32 uses {Alloc} {\n  b.len()\n}\n\
fn len_of(b: Buf[F32]) -> U32 {\n  b.len()\n}\n\
fn ok(n: U32) -> Option[U32] {\n  if n == 0 { None } else { Some(n) }\n}\n\
fn order(move p: Buf[F32], n: U32) -> U32 uses {Alloc} {\n  let a = mk(n)\n  let b = mk(n)\n  a.len() + b.len()\n}\n\
fn lit(move b: Buf[F32]) -> U32 uses {Alloc} {\n  7\n}\n\
fn keep(move b: Buf[F32]) -> Buf[F32] uses {Alloc} {\n  let c = mk(1)\n  let _ = c.len()\n  b\n}\n\
fn field_of(n: U32) -> U32 uses {Alloc} {\n  let h = mkh(n)\n  h.n\n}\n\
fn arm(move o: Option[Buf[F32]]) -> U32 uses {Alloc} {\n  match move o {\n    Some(b) => {\n      \
let c = mk(1)\n      b.len() + c.len()\n    },\n    None => 0,\n  }\n}\n\
fn ret(move b: Buf[F32], c: Bool) -> U32 uses {Alloc} {\n  if c {\n    return b.len()\n  }\n  0\n}\n\
fn brk(n: U32) -> U32 uses {Alloc} {\n  var s: U32 = 0\n  for i in 0..<n {\n    let b = mk(i)\n    \
if i == 1 {\n      continue\n    }\n    if i == 3 {\n      break\n    }\n    s = s + b.len()\n  }\n  s\n}\n\
fn tried(move a: Buf[F32], o: Option[U32]) -> Option[U32] uses {Alloc} {\n  let k = o?\n  Some(k + a.len())\n}\n\
fn erred(move a: Buf[F32], x: Result[U32, U32]) -> Result[U32, U32] uses {Alloc} {\n  let k = x?\n  \
Ok(k + a.len())\n}\n\
fn maybe(move b: Buf[F32], c: Bool) -> U32 uses {Alloc} {\n  var s: U32 = 0\n  if c {\n    s = take(move b)\n  \
}\n  s\n}\n\
fn guarded(move o: Option[Buf[F32]], k: U32) -> Option[U32] uses {Alloc} {\n  var r: U32 = 0\n  match move o {\n    \
Some(b) if b.len() + ok(k)? > 2 => { r = b.len() },\n    _ => { r = 1 },\n  }\n  Some(r)\n}\n\
fn gen[T: ?Dup](move x: T) -> U32 uses {Alloc} {\n  0\n}\n\
fn uses_gen(n: U32) -> U32 uses {Alloc} {\n  gen(n) + gen(mk(n)) + len_of(mk(n))\n}\n\
fn pairs(move xs: [(Buf[F32], Buf[F32]); 2]) -> U32 uses {Alloc} {\n  var s: U32 = 0\n  for (a, b) in move xs {\n    \
s = s + a.len() + b.len()\n  }\n  s\n}\n\
fn take2(move a: Buf[F32], move b: Buf[F32], x: U32) -> U32 uses {Alloc} {\n  a.len() + b.len() + x\n}\n\
fn waits(move a: Buf[F32], k: U32) -> Option[U32] uses {Alloc} {\n  Some(take2(move a, mk(k), ok(k)?))\n}\n\
fn rewritten(move a: Buf[F32], k: U32) -> Option[U32] uses {Alloc} {\n  var a2 = move a\n  \
let p = (move a2, { a2 = mk(7)\n    ok(k)? })\n  Some(p.0.len() + p.1 + a2.len())\n}\n\
fn copied(k: U32) -> Option[U32] uses {Alloc} {\n  var p = (k, k)\n  let t = (p, mk(1), { p.0 = 9\n    ok(k)? })\n  \
Some(t.0.0 + p.0 + t.2)\n}\n\
pub struct A {\n  h: H,\n  k: U32,\n}\n\
fn mka(n: U32) -> A uses {Alloc} {\n  A { h: mkh(n), k: n }\n}\n\
fn two(a: Buf[F32], b: Buf[F32], x: U32) -> U32 {\n  a.len() + b.len() + x\n}\n\
fn own1(move a: Buf[F32], b: Buf[F32], x: U32) -> U32 uses {Alloc} {\n  a.len() + b.len() + x\n}\n\
fn gid[T: ?Dup](move x: T) -> T {\n  x\n}\n\
fn glen[T: ?Dup](x: T) -> U32 {\n  1\n}\n\
fn gw[T: ?Dup](move a: T) -> U32 uses {Alloc} {\n  glen(gid(move a))\n}\n\
fn uses_gw(n: U32) -> U32 uses {Alloc} {\n  gw(n) + gw(mk(n))\n}\n\
fn borrowed(k: U32) -> Option[U32] uses {Alloc} {\n  Some(two(mk(1), mk(2), ok(k)?))\n}\n\
fn as_is(move pa: Buf[F32], k: U32) -> Option[U32] uses {Alloc} {\n  Some(own1(mk(1), pa, ok(k)?) + pa.len())\n}\n\
fn not_copy(n: U32) -> U32 uses {Alloc} {\n  mka(n).h.n + mka(n).k\n}\n\
fn ow_whole(n: U32) -> U32 uses {Alloc} {\n  var b = mk(1)\n  b = mk(n)\n  b.len()\n}\n\
fn ow_field(n: U32) -> U32 uses {Alloc} {\n  var h = mkh(1)\n  h.b = mk(n)\n  h.n = 4\n  h.b.len() + h.n\n}\n\
fn ow_elem(n: U32, i: U32) -> U32 uses {Alloc} {\n  var xs = [mk(1), mk(2)]\n  xs[i] = mk(n)\n  xs[0].len()\n}\n\
fn ow_inout(inout h: H, n: U32) uses {Alloc} {\n  h = mkh(n)\n  h.b = mk(n)\n}\n\
fn ow_moved(n: U32) -> U32 uses {Alloc} {\n  var b = mk(1)\n  let t = take(move b)\n  b = mk(n)\n  b.len() + t\n}\n\
fn ow_maybe(c: Bool, n: U32) -> U32 uses {Alloc} {\n  var b = mk(1)\n  var s: U32 = 0\n  if c {\n    \
s = take(move b)\n  }\n  b = mk(n)\n  b.len() + s\n}\n\
fn ow_gen[T: ?Dup](move a: T, move b: T) -> T uses {Alloc} {\n  var x = move a\n  x = move b\n  x\n}\n\
fn uses_ow_gen(n: U32) -> U32 uses {Alloc} {\n  ow_gen(n, n) + ow_gen(mk(1), mk(n)).len()\n}\n\
fn ow_loop(n: U32) -> U32 uses {Alloc} {\n  var b = mk(1)\n  for i in 0..<n {\n    b = mk(i)\n  }\n  b.len()\n}\n\
fn ow_exit(n: U32, k: U32) -> Option[U32] uses {Alloc} {\n  var xs = [mk(1), mk(2)]\n  xs[ok(k)? % 2] = mk(n)\n  \
Some(xs[0].len())\n}\n\
fn ow_two(n: U32, i: U32, j: U32) -> U32 uses {Alloc} {\n  var xs = [[mk(1), mk(2)], [mk(3), mk(4)]]\n  \
xs[i][j] = mk(n)\n  xs[0][0].len()\n}\n\
fn ow_three(i: U32, j: U32) -> U32 uses {Alloc} {\n  var hs = [[mkh(1), mkh(2)], [mkh(3), mkh(4)]]\n  \
hs[i][j].b = mk(i)\n  hs[0][0].n\n}\n\
pub struct H2 {\n  a: Buf[F32],\n  b: Buf[F32],\n}\n\
fn named_path(move h: H2, c: Bool) -> U32 uses {Alloc} {\n  match h {\n    H2 { a: aa, b: _ } => \
take2(move h.a, mk(1), {\n      if c {\n        return 7\n      }\n      aa.len()\n    }),\n  }\n}\n";

fn module() -> &'static crate::ir::Module {
    use std::sync::OnceLock;
    static M: OnceLock<crate::ir::Module> = OnceLock::new();
    M.get_or_init(|| super::core(SRC))
}

/// The Core of the function `name`, its lines trimmed and joined by `; `.
fn body(name: &str) -> String {
    body_of(module(), name)
}

/// [`body`] of the module `m`.
fn body_of(m: &crate::ir::Module, name: &str) -> String {
    let d = crate::dump::dump_item(m, name);
    assert!(!d.is_empty(), "no function {name}:\n{}", crate::dump::dump(m));
    d.lines().skip(1).map(str::trim).filter(|l| !l.is_empty() && *l != "}").collect::<Vec<_>>().join("; ")
}

/// The bindings of a scope are dropped at its end in sema's order (the
/// `let`s of the body's block, then the parameters), after its value; a
/// block in an arm first, then the arm's bindings.
#[test]
fn the_drops_of_a_scope_are_at_its_end_in_the_order_of_sema() {
    assert_eq!(
        body("t.order"),
        "let a: Buf[F32] = t.mk(n); let b: Buf[F32] = t.mk(n); let __v: U32 = (len(span(a)) + len(span(b))); \
         drop a; drop b; drop p; __v"
    );
    let arm = body("t.arm");
    let want = "let b: Buf[F32] = move payload(o, Some, 0); let c: Buf[F32] = t.mk(1:U32); \
                let __v: U32 = (len(span(b)) + len(span(c))); drop c; drop b; __v";
    assert!(arm.contains(want), "{arm}");
    // A drop of parts by its `__drop`.
    assert_eq!(body("t.field_of"), "let h: t.H = t.mkh(n); let __v: U32 = h.1; drop h via __drop.N3_t.H; __v");
}

/// The value of a scope is named before the drops (`__v`), unless no drop
/// changes it: a literal, a variant of no payload, a whole local not
/// dropped there (its `Move` too, which stays the value).
#[test]
fn a_value_no_drop_changes_is_not_named() {
    assert_eq!(body("t.lit"), "drop b; 7:U32");
    assert_eq!(body("t.keep"), "let c: Buf[F32] = t.mk(1:U32); len(span(c)); drop c; move b");
    let t = body("t.tried");
    assert!(t.contains("None => {; drop a; return std.core.Option__U32.None"), "{t}");
}

/// An exit drops what it leaves before it, after its value: `return` the
/// locals of the function, `break` and `continue` those of the loop's body,
/// `?` in its arm that leaves alone (none in the arm that keeps); a local
/// a path may have moved is dropped `IfLive`.
#[test]
fn an_exit_drops_what_it_leaves_first() {
    assert_eq!(body("t.ret"), "if c {; let __v: U32 = len(span(b)); drop b; return __v; drop b; 0:U32");
    let brk = body("t.brk");
    assert!(brk.contains("if (i == 1:U32) {; drop b; continue; if (i == 3:U32) {; drop b; break"), "{brk}");
    assert!(brk.contains("s = (s + len(span(b))); drop b"), "{brk}");
    let e = body("t.erred");
    assert!(e.contains("Ok => {; payload(x, Ok, 0); Err => {; let __v@3"), "{e}");
    assert!(e.contains("= std.core.Result__U32__U32.Err(payload(x, Err, 0)); drop a; return __v@3"), "{e}");
    assert!(body("t.maybe").contains("s = t.take(move move b); drop if_live b; s"), "{}", body("t.maybe"));
}

/// An exit in the guard of an owned arm drops its bindings bound once the
/// guard passes by their places (not bound yet), and the end of the arm
/// drops them by their locals, in the guard's `If`.
#[test]
fn an_exit_in_a_guard_drops_the_bindings_by_their_places() {
    let g = body("t.guarded");
    assert!(g.contains("None => {; drop payload(o, Some, 0); return std.core.Option__U32.None"), "{g}");
    assert!(g.contains("= move payload(o, Some, 0); r = len(span(b@"), "{g}");
    assert!(g.contains(")); drop b@") && g.contains("; leave"), "{g}");
}

/// The kind of drop of the instance decides (decision 1, 3): of a generic
/// at `U32`, none; at `Buf[F32]`, a `Drop`. A value made and borrowed (a
/// `Temp`) is dropped after its call (W8-04 U4-2), and nothing else.
#[test]
fn an_instance_at_a_type_not_to_drop_drops_nothing() {
    assert_eq!(body("t.gen__U32"), "0:U32");
    assert_eq!(body("t.gen__Buf_F32"), "drop x; 0:U32");
    let uses = body("t.uses_gen");
    assert_eq!(uses.matches("drop").count(), 1, "{uses}");
    assert!(uses.contains("let __r: U32 = t.len_of(__tmp); drop __tmp;"), "{uses}");
}

/// The bindings of an owned `for` of a pattern of a pair are dropped at the
/// end of each iteration, in the loop's body (U4-1 of W8-04: the mutant
/// that lets go the `close` of `lower_for`'s pair is killed here).
#[test]
fn the_bindings_of_a_pair_of_an_owned_for_are_dropped_in_its_body() {
    let f = body("t.pairs");
    assert!(f.ends_with("s = (__t + len(span(b))); drop a; drop b; s"), "{f}");
}

/// A consumer an operand waits at (U4-3): its operands are named left to
/// right before it, a literal not; an exit in a later one drops those
/// owned, which the consumer takes (`move`); of a call, a place it owns is
/// not named, its `Move` the call's (R-576), and the exit drops the place;
/// a variable a later operand of a literal writes is taken before (its new
/// value dropped at the exit as its own); a Copy value is copied before,
/// not read after the write.
#[test]
fn the_operands_of_a_consumer_a_value_waits_at_are_named_before_it() {
    let w = body("t.waits");
    assert!(w.starts_with("let __w@2: Buf[F32] = t.mk(k); let __try"), "{w}");
    assert!(w.contains("None => {; drop a; drop __w@2; return"), "{w}");
    assert!(w.contains("t.take2(move move a, move move __w@2, __w@4)"), "{w}");
    // The rest is dropped where the path is taken out, not at the call; the exit drops the field, then the value named.
    let n = body("t.named_path");
    let path = "alias aa: Buf[F32] = h.0; drop h.1; let __w@3: Buf[F32] = t.mk(1:U32); if c {; drop h.0; drop __w@3; return 7:U32";
    assert!(n.contains(path), "{n}");
    assert!(n.contains("t.take2(move move h.0, move move __w@3, __w@4)") && !n.contains("= move h"), "{n}");
    let r = body("t.rewritten");
    assert!(r.contains("let __w@4: Buf[F32] = move a2; a2 = t.mk(7:U32);"), "{r}");
    assert!(r.contains("None => {; drop a2; drop __w@4; return"), "{r}");
    let c = body("t.copied");
    assert!(c.contains("let __w@3: (U32, U32) = p; let __w@4: Buf[F32] = t.mk(1:U32); p.0 = 9:U32;"), "{c}");
    assert!(c.contains("None => {; drop __w@4; return"), "{c}");
}

/// Of the cases of W8-04 U4 (the values of the exits, the temporaries, the
/// values that wait) and U5-1 (the overwrites), each value sema says an
/// exit leaves is held there (`drops::check`, run at each exit the
/// lowering makes).
#[test]
fn the_values_an_exit_leaves_are_held_there() {
    let cases = [
        include_str!("../../../../tests/spec/values/exit_pending_temps_run.onsa"),
        include_str!("../../../../tests/spec/values/exit_loops_guards_run.onsa"),
        include_str!("../../../../tests/spec/values/temps_dropped_run.onsa"),
        include_str!("../../../../tests/spec/values/waiting_values_run.onsa"),
        include_str!("../../../../tests/spec/values/drop_partly_moved_root.onsa"),
        include_str!("../../../../tests/spec/values/moved_path_both_ways_run.onsa"),
        include_str!("../../../../tests/spec/values/overwrite_values_run.onsa"),
    ];
    for src in cases {
        onsa_diag::stack::run(|| super::core(src));
    }
}

/// Of a consumer an operand waits at (U4-3; W8-04 U4-2・U4-3's break): no
/// temporary at an instance at a type not to drop (`name`'s filter); a
/// consumer that borrows its temporaries names no operand (no `Value`
/// point of a temporary); a place borrowed of no index stays as it is; a
/// temporary read where it is made is not ended by an expression of a type
/// not Copy (`end`), but by the Copy one that reads it.
#[test]
fn the_temporaries_and_the_operands_are_named_where_they_drop_alone() {
    assert_eq!(body("t.gw__U32"), "let __t: U32 = t.gid__U32(move a); t.glen__U32(__t)");
    assert!(body("t.gw__Buf_F32").starts_with("let __tmp: Buf[F32] = t.gid__Buf_F32(move move a);"));
    let b = body("t.borrowed");
    assert!(b.contains("None => {; drop __tmp@1; drop __tmp@2; return"), "{b}");
    // The `drop`s of the arm of the `?` write them, so the reads before it are named (W8-04 U8, N1).
    assert!(b.contains("let unowned __t@6: Buf[F32] = __tmp@1; let unowned __t@7: Buf[F32] = __tmp@2;"), "{b}");
    assert!(
        b.contains("let __r: U32 = t.two(__t@6, __t@7, __t@5); drop __tmp@1; drop __tmp@2;") && !b.contains("__w"),
        "{b}"
    );
    let a = body("t.as_is");
    assert!(a.contains("t.own1(move move __w@2, pa, __w@4)") && !a.contains("unowned"), "{a}");
    assert_eq!(
        body("t.not_copy"),
        "let __tmp@1: t.A = t.mka(n); let __r@2: U32 = __tmp@1.0.1; drop __tmp@1 via __drop.N3_t.A; \
         let __tmp@3: t.A = t.mka(n); let __r@4: U32 = __tmp@3.1; drop __tmp@3 via __drop.N3_t.A; (__r@2 + __r@4)"
    );
}

/// An overwrite (W8-04 U5-1, S-1265): of a place that may hold a value to
/// drop, the indices of the place once, then the value, the drop of
/// the value it held (`IfLive` where a path moved the whole), then the
/// write; whole, a field, an element (through an alias written through,
/// once), an `inout` parameter alike. None after a move, nor at a type not
/// to drop (an instance too). In a loop, the value is moved each turn; an
/// exit in the target precedes its creation.
#[test]
fn an_overwrite_drops_the_value_held_after_the_new_one_is_made() {
    assert_eq!(
        body("t.ow_whole"),
        "let b: Buf[F32] = t.mk(1:U32); let __new: Buf[F32] = t.mk(n); drop b; b = move __new; \
         let __v: U32 = len(span(b)); drop b; __v"
    );
    let f = body("t.ow_field");
    assert!(f.contains("let __new: Buf[F32] = t.mk(n); drop h.0; h.0 = move __new; h.1 = 4:U32;"), "{f}");
    let e = body("t.ow_elem");
    assert!(
        e.contains(
            "let __index: U32 = i; alias inout __to: Buf[F32] = xs[__index]; \
             let __new: Buf[F32] = t.mk(n); drop __to; __to = move __new;"
        ),
        "{e}"
    );
    assert_eq!(
        body("t.ow_inout"),
        "let __new@2: t.H = t.mkh(n); drop h via __drop.N3_t.H; h = move __new@2; \
         let __new@3: Buf[F32] = t.mk(n); drop h.0; h.0 = move __new@3"
    );
    let m = body("t.ow_moved");
    assert!(m.contains("; b = t.mk(n);") && !m.contains("__new"), "{m}");
    let c = body("t.ow_maybe");
    assert!(c.contains("let __new: Buf[F32] = t.mk(n); drop if_live b; b = move __new;"), "{c}");
    assert_eq!(body("t.ow_gen__U32"), "let x: U32 = a; x = b; x");
    assert!(body("t.ow_gen__Buf_F32").contains("let __new: Buf[F32] = move b; drop x; x = move __new; move x"));
    let l = body("t.ow_loop");
    assert!(l.contains("{; let __new: Buf[F32] = t.mk(i); drop b; b = move __new; let __v"), "{l}");
    assert!(!l.contains("drop __new"), "{l}");
    let x = body("t.ow_exit");
    assert!(!x.contains("drop __new"), "{x}");
    assert!(x.contains("None => {; drop xs via __drop.A2_Buf_F32; return"), "{x}");
    assert!(x.contains("alias inout __to: Buf[F32] = xs[known __index]; let __new: Buf[F32] = t.mk(n); drop __to; __to = move __new;"), "{x}");
}

/// An overwrite of a place of two indices not shown in range (W8-04
/// U5-1's break, its high 1): the place is named once, an alias written
/// through, which the normalization splits at the outer index (V-10)
/// before the pair, so its `Drop` and its `Assign` stay next to each other,
/// of the alias whole; the order is the outer index, the inner, the value.
#[test]
fn an_overwrite_of_two_indices_is_of_one_alias_named_before_the_pair() {
    let t = body("t.ow_two");
    let pair = "let __index@4: U32 = i; let __index@5: U32 = j; \
                alias inout __r: [Buf[F32]; 2] = xs[__index@4]; alias inout __to: Buf[F32] = __r[__index@5]; \
                let __new: Buf[F32] = t.mk(n); drop __to; __to = move __new;";
    assert!(t.contains(pair), "{t}");
    let h = body("t.ow_three");
    assert!(
        h.contains("alias inout __to: Buf[F32] = __r[__index@")
            && h.contains("].0; let __new: Buf[F32] = t.mk(i); drop __to; __to = move __new;"),
        "{h}"
    );
}

/// The pairs of the overwrites ([`crate::walk::overwritten`]) are as many
/// in the Core lowered as in the Core normalized: the normalization puts
/// no statement between the `Drop` and the `Assign` of one (W8-04 U5-1).
#[test]
fn the_normalization_keeps_the_pairs_of_the_overwrites() {
    use crate::walk::{Child, Role, block_children, expr_children, place_children, stmt_children};
    fn child(c: Child<'_>) -> usize {
        let mut n = 0;
        match c {
            Child::Block(b, ..) => n += pairs(b),
            Child::Expr(x, ..) => expr_children(x, &mut |c| n += child(c)),
            Child::Place(p, role) => place_children(p, role, &mut |c| n += child(c)),
        }
        n
    }
    fn pairs(b: &crate::ir::Block) -> usize {
        let mut n = (0..b.stmts.len()).filter(|&k| crate::walk::overwritten(&b.stmts, k)).count();
        block_children(b, Role::Read, &mut |p| match p {
            crate::walk::Part::Stmt(s) => stmt_children(s, &mut |c| n += child(c)),
            crate::walk::Part::Value(v, _) => n += child(Child::Expr(v, crate::walk::Eval::Always, Role::Read)),
        });
        n
    }
    let lowered = onsa_diag::stack::run(|| super::core_unnormalized(SRC));
    let of = |m: &crate::ir::Module, name: &str| {
        let f = m.fns.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no {name}"));
        pairs(f.body.as_ref().expect("a body"))
    };
    for (name, n) in [("t.ow_elem", 1), ("t.ow_two", 1), ("t.ow_three", 1), ("t.ow_exit", 1), ("t.ow_inout", 2)] {
        assert_eq!((of(&lowered, name), of(module(), name)), (n, n), "{name}");
    }
}

/// W8-04 U13-1 (§12.2, D3, R-483): a value made at the base of an index or
/// of a partial view (a tail of a block or an `if`, an element of a planar
/// literal too) is dropped at the end of the consumer that borrows it, not
/// after the operands after that consumer (`side(7)`), nor after a drop of
/// the scope (`drop xb`): sema's `Temp` point is at the consumer.
#[test]
fn a_value_made_under_an_index_is_dropped_at_the_end_of_its_consumer() {
    let src = "pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\n\
fn mk(n: U32) -> Buf[F32] uses {Alloc} {\n  Buf.zeroed(n)\n}\n\
fn two(move a: Buf[F32], move b: Buf[F32]) -> [Buf[F32]; 2] {\n  [move a, move b]\n}\n\
fn hs(n: U32) -> [H; 2] uses {Alloc} {\n  [H { b: mk(n), n: n }, H { b: mk(n + 1), n: n + 1 }]\n}\n\
fn side(n: U32) -> U32 uses {Alloc} {\n  mk(n).len()\n}\n\
fn g(a: U32, b: U32) -> U32 {\n  a + b\n}\n\
fn planes(xs: [Span[F32]; 2]) -> U32 {\n  xs[0].len() + xs[1].len()\n}\n\
fn if_tails(c: Bool) -> U32 uses {Alloc} {\n  \
let a = (if c { two(mk(1), mk(2))[1] } else { hs(1)[0].b }).len() + side(7)\n  a\n}\n\
fn before_scope(c: Bool, move xb: Buf[F32]) -> U32 uses {Alloc} {\n  \
(if c { two(mk(1), mk(2))[1] } else { hs(1)[0].b }).len()\n}\n\
fn receiver() -> U32 uses {Alloc} {\n  g(two(mk(1), mk(2))[0].len(), side(7))\n}\n\
fn block_tail() -> U32 uses {Alloc} {\n  ({ two(mk(1), mk(2))[1] }).len() + side(7)\n}\n\
fn if_tail(c: Bool, xb: [Buf[F32]; 2]) -> U32 uses {Alloc} {\n  \
(if c { two(mk(1), mk(2))[1] } else { xb[0] }).len() + side(7)\n}\n\
fn view_tail() -> U32 uses {Alloc} {\n  ({ two(mk(1), mk(2))[1].slice(0, 1) }).len() + side(7)\n}\n\
fn planar_tail(c: Bool, xb: Buf[F32]) -> U32 uses {Alloc} {\n  \
planes(if c { [two(mk(1), mk(2))[0], xb] } else { [xb, xb] }) + side(7)\n}\n";
    let m = super::core(src);
    // Each part is found after the one before it.
    let in_order = |name: &str, parts: &[&str]| {
        let b = body_of(&m, name);
        parts.iter().fold(0, |at, p| match b[at..].find(p) {
            Some(k) => at + k + p.len(),
            None => panic!("{name}: no `{p}` after {at}:\n{b}"),
        });
    };
    let (tmp2, tmp3) = ("drop if_live __tmp@2 via __drop.A2_Buf_F32", "drop if_live __tmp@3 via __drop.A2_N3_t.H");
    in_order("t.if_tails", &["= len(span(", tmp2, tmp3, "t.side(7:U32)"]);
    in_order("t.before_scope", &["= len(span(", tmp2, tmp3, "drop xb"]);
    let tmp = "drop __tmp via __drop.A2_Buf_F32";
    in_order("t.receiver", &["= len(span(__tmp[known 0:U32]))", tmp, "t.side(7:U32)", "t.g("]);
    in_order("t.block_tail", &["= len(span(", tmp, "t.side(7:U32)"]);
    in_order("t.if_tail", &["= len(span(", "drop if_live __tmp via __drop.A2_Buf_F32", "t.side(7:U32)"]);
    in_order("t.view_tail", &["= len(slice(span(__tmp[known 1:U32])", tmp, "t.side(7:U32)"]);
    in_order("t.planar_tail", &["= t.planes(", "drop if_live __tmp via __drop.A2_Buf_F32", "t.side(7:U32)"]);
}

/// W8-04 U13-2 (R-562, V-11): the base of a path or a view that is no place
/// is held by `lower::build::inside` alone. Of a type not Copy, a fork whose
/// tails are all reads of places (an `if`, a `match`, one at the end of
/// nested blocks) is named once by a `let unowned __base`, and the path is
/// of that place; nested blocks are flat, their statements before the path;
/// a base Copy is as it was (the normal form names it, no `__base`).
#[test]
fn a_base_that_is_no_place_is_held_as_a_place() {
    let src = "pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\n\
fn g(n: U32) -> U32 {\n  n\n}\n\
fn if_index(c: Bool, move xa: [Buf[F32]; 2], move xb: [Buf[F32]; 2]) -> U32 uses {Alloc} {\n  \
(if c { xa } else { xb })[1].len()\n}\n\
fn if_field(c: Bool, move ha: H, move hb: H) -> U32 uses {Alloc} {\n  (if c { ha } else { hb }).b.len()\n}\n\
fn match_view(o: Option[U32], move xa: Buf[F32], move xb: Buf[F32]) -> U32 uses {Alloc} {\n  \
(match o { Some(_) => xa, None => xb }).len()\n}\n\
fn flat(move xa: [Buf[F32]; 2]) -> U32 uses {Alloc} {\n  ({ let _ = g(1)\n    { let _ = g(2)\n      xa } })[0].len()\n}\n\
fn flat_fork(c: Bool, move xa: [Buf[F32]; 2], move xb: [Buf[F32]; 2]) -> U32 uses {Alloc} {\n  \
({ let _ = g(1)\n    { if c { xa } else { xb } } })[0].len()\n}\n\
fn copy_fork(c: Bool, xa: [U32; 2], xb: [U32; 2], i: U32) -> U32 {\n  (if c { xa } else { xb })[i]\n}\n";
    let m = super::core(src);
    let fork = |ty: &str, a: &str, b: &str| format!("let unowned __base: {ty} = if c {{; {a}; }} else {{; {b}; ");
    let drops = "drop xa via __drop.A2_Buf_F32; drop xb via __drop.A2_Buf_F32; __v";
    let ab = fork("[Buf[F32]; 2]", "xa", "xb");
    for (name, want) in [
        ("t.if_index", format!("{ab}let __v: U32 = len(span(__base[known 1:U32])); {drops}")),
        (
            "t.if_field",
            format!(
                "{}let __v: U32 = len(span(__base.0)); drop ha via __drop.N3_t.H; drop hb via __drop.N3_t.H; __v",
                fork("t.H", "ha", "hb")
            ),
        ),
        (
            "t.match_view",
            "let unowned __base: Buf[F32] = switch o {; Some => {; xa; None => {; xb; \
             let __v: U32 = len(span(__base)); drop xa; drop xb; __v"
                .into(),
        ),
        (
            "t.flat",
            "t.g(1:U32); t.g(2:U32); let __v: U32 = len(span(xa[known 0:U32])); drop xa via __drop.A2_Buf_F32; __v"
                .into(),
        ),
        ("t.flat_fork", format!("t.g(1:U32); {ab}let __v: U32 = len(span(__base[known 0:U32])); {drops}")),
        ("t.copy_fork", "let __t: [U32; 2] = if c {; xa; } else {; xb; __t[i]".into()),
    ] {
        assert_eq!(body_of(&m, name), want, "{name}");
    }
}

/// W8-06 U9h/t (R-576, S-1322): the argument of a call that is a `move` of
/// a path (a name, a field), where a later argument exits (`?`), stays the
/// operand of the call in the Core normalized: the call takes it where it is
/// (`move move w`), and the later argument, named before the call as `__w`
/// (§3.5: left to right, all before the call), is the one that waits; an
/// exit in it drops what the call has not taken yet (§12.2, §5.4). Of a
/// later argument that reads only (`o?`), and of one that writes another
/// place (`v`); of a name, a field, and a receiver; with no exit in the
/// later argument there is nothing to wait for and no name at all. No `let`
/// takes the path out first (`let __w: W = move w`).
#[test]
fn a_move_argument_written_as_a_path_stays_the_operand_of_the_call() {
    let src = "pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\npub struct W {\n  h: H,\n  buf: Buf[F32],\n}\n\
impl W {\n  pub fn fin(move self, k: U32) -> U32 uses {Alloc} {\n    self.buf.len() * 100 + k\n  }\n}\n\
fn mk(n: U32) -> W uses {Alloc} {\n  W { h: H { b: Buf.zeroed(n), n: n }, buf: Buf.zeroed(n) }\n}\n\
fn consume(move w: W, k: U32) -> U32 uses {Alloc} {\n  w.buf.len() * 100 + k\n}\n\
fn consume_h(move h: H, k: U32) -> U32 uses {Alloc} {\n  h.b.len() * 100 + k\n}\n\
fn read_only(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(consume(move w, o?))\n}\n\
fn writes_other(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  var v = 0\n  \
Some(consume(move w, { v = 3\n    o? + v }))\n}\n\
fn field_read_only(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(consume_h(move w.h, o?))\n}\n\
fn field_writes_other(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  var v = 0\n  \
Some(consume_h(move w.h, { v = 4\n    o? + v }))\n}\n\
fn receiver(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(w.fin(o?))\n}\n\
fn no_exit(n: U32) -> U32 uses {Alloc} {\n  var w = mk(n)\n  var v = 0\n  consume(move w, { v = 3\n    v })\n}\n";
    let m = super::core(src);
    // The call takes the path as it is, the later argument named before it, and nothing names the path.
    for (name, call) in [
        ("t.read_only", "Some(t.consume(move move w, __w))"),
        ("t.writes_other", "Some(t.consume(move move w, __w))"),
        ("t.field_read_only", "Some(t.consume_h(move move w.0, __w))"),
        ("t.field_writes_other", "Some(t.consume_h(move move w.0, __w))"),
        ("t.receiver", "Some(t.W.fin(move move w, __w))"),
    ] {
        let b = body_of(&m, name);
        let named = b.find("let __w: U32 = ").zip(b.find(call));
        assert!(
            named.is_some_and(|(later, at)| later < at),
            "{name}: the later argument is named before the call: {b}"
        );
        assert!(!b.contains("= move w") && !b.contains("let __w: t.") && !b.contains("let __w@"), "{name}: {b}");
        // The exit of the later argument drops the value the call has not taken.
        let none = if name.contains("field") { "drop w.0 via __drop." } else { "drop w via __drop." };
        assert!(b.contains(&format!("None => {{; {none}")), "{name}: {b}");
    }
    // The part the path leaves is dropped where the path is taken out, before the later argument.
    let b = body_of(&m, "t.field_read_only");
    assert!(b.contains("drop w.1; let __w: U32 = switch o"), "{b}");
    assert_eq!(
        body_of(&m, "t.no_exit"),
        "let w: t.W = t.mk(n); let v: U32 = 0:U32; v = 3:U32; t.consume(move move w, v)"
    );
}
