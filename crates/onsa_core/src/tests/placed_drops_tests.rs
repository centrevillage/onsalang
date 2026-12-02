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
Some(t.0.0 + p.0 + t.2)\n}\n";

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
    assert_eq!(body("t.field_of"), "let h: t.H = t.mkh(n); let __v: U32 = h.1; drop h via __drop.t_H; __v");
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
/// owned, which the consumer takes (`move`); a variable a later operand
/// writes is taken before (its new value dropped at the exit as its own);
/// a Copy value is copied before, not read after the write.
#[test]
fn the_operands_of_a_consumer_a_value_waits_at_are_named_before_it() {
    let w = body("t.waits");
    assert!(w.starts_with("let __w@2: Buf[F32] = move a; let __w@3: Buf[F32] = t.mk(k);"), "{w}");
    assert!(w.contains("None => {; drop __w@2; drop __w@3; return"), "{w}");
    assert!(w.contains("t.take2(move move __w@2, move move __w@3, __w@5)"), "{w}");
    let r = body("t.rewritten");
    assert!(r.contains("let __w@4: Buf[F32] = move a2; a2 = t.mk(7:U32);"), "{r}");
    assert!(r.contains("None => {; drop a2; drop __w@4; return"), "{r}");
    let c = body("t.copied");
    assert!(c.contains("let __w@3: (U32, U32) = p; let __w@4: Buf[F32] = t.mk(1:U32); p.0 = 9:U32;"), "{c}");
    assert!(c.contains("None => {; drop __w@4; return"), "{c}");
}

/// Of the cases of W8-04 U4 (the values of the exits, the temporaries, the
/// values that wait), each value sema says an exit leaves is held there
/// (`drops::check`, run at each exit the lowering makes).
#[test]
fn the_values_an_exit_leaves_are_held_there() {
    let cases = [
        include_str!("../../../../tests/spec/values/exit_pending_temps_run.onsa"),
        include_str!("../../../../tests/spec/values/exit_loops_guards_run.onsa"),
        include_str!("../../../../tests/spec/values/temps_dropped_run.onsa"),
        include_str!("../../../../tests/spec/values/waiting_values_run.onsa"),
        include_str!("../../../../tests/spec/values/drop_partly_moved_root.onsa"),
        include_str!("../../../../tests/spec/values/moved_path_both_ways_run.onsa"),
    ];
    for src in cases {
        onsa_diag::stack::run(|| super::core(src));
    }
}
