//! W8-04 U3-0: the normalization of a `Move` (the decided form of U3, 1.1
//! and 1.2), in a Core made by hand: a function `t.f` of a source after
//! [`HEAD`] is lowered as it is, each read of a local of `names` at a value
//! (no base of a link) and each `Move` of it made a `Move`, a `Dup` or a
//! read of it (the lowering places the `Move`s from U3-1), then normalized
//! and verified in the normal form (V-09, V-10 and V-11 among the rules).

use super::core_opts;
use super::order_tests::plain;
use crate::ir::*;
use crate::verify::{Form, verify_form};
use crate::walk::{ChildMut, Role, expr_children_mut, place_children_mut, stmt_children_mut};
use crate::{LowerOptions, dump_item};

const HEAD: &str = "pub struct H {
  b: Buf[F32],
  n: U32,
}
pub struct G {
  arr: [U32; 4],
  b: Buf[F32],
}
pub struct Two {
  a: H,
  b: H,
}
fn mk(n: U32) -> Buf[F32] uses {Alloc} {
  Buf.zeroed(n)
}
fn mkh(n: U32) -> H uses {Alloc} {
  H { b: mk(n), n: n }
}
fn take(move b: Buf[F32]) -> U32 uses {Alloc} {
  b.len()
}
fn eatn(move h: H) -> U32 uses {Alloc} {
  h.n
}
fn eatg(move g: G) -> U32 uses {Alloc} {
  g.arr[0]
}
fn fk(a: U32, b: U32) -> U32 {
  a +% b
}
";

/// `t.f` of `body` after [`HEAD`], its reads of `names` made `Move`s,
/// normalized: its Core without the numbers of the locals, or why the
/// normalization or the verifier stops.
fn normal(body: &str, names: &[&str]) -> Result<String, String> {
    made(body, names, Make::Move)
}

/// What a value of a local of `names` is made.
#[derive(Clone, Copy, PartialEq)]
enum Make {
    Move,
    Dup,
    Read,
}

/// [`normal`], of `Dup`s or of reads as `make` says, then not verified (a
/// `Dup` of a type of no `RefCount` is V-12's, and no type of the first
/// phase has one; a bare read where a value is taken is R13's).
fn made(body: &str, names: &[&str], make: Make) -> Result<String, String> {
    let src = format!("{HEAD}{body}");
    let mut m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    m.writes = crate::writes::module(&m);
    let g = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
    let mut def = m.fns[g].clone();
    let ls: Vec<LocalId> = names
        .iter()
        .map(|n| LocalId(def.locals.iter().position(|l| l.name == *n).unwrap_or_else(|| panic!("no {n}")) as u32))
        .collect();
    moves(def.body.as_mut().expect("a body"), &(ls, make));
    let (body, locals) = super::normalized_body(&m, &def).map_err(|h| h.to_string())?;
    (m.fns[g].body, m.fns[g].locals) = (body, [def.locals.clone(), locals].concat());
    m.form = Form::Normal;
    let core = plain(&dump_item(&m, "t.f"));
    if make == Make::Move {
        verify_form(&m, Form::Normal).map_err(|e| format!("{e:?}\n{core}"))?;
    }
    Ok(core)
}

/// [`normal`], which passes, its Core holding each of `parts` in order.
fn passes(body: &str, names: &[&str], parts: &[&str]) -> String {
    let core = normal(body, names).unwrap_or_else(|e| panic!("{e}"));
    let mut at = 0;
    for p in parts {
        let found = core[at..].find(p).unwrap_or_else(|| panic!("`{p}` not after {at} in:\n{core}"));
        at += found + p.len();
    }
    core
}

/// The locals whose values are made as the second says.
type Ls = (Vec<LocalId>, Make);

/// Each read of a local of `ls` in `b` at a value, and each `Move` of it,
/// made as `ls` says.
fn moves(b: &mut Block, ls: &Ls) {
    for s in &mut b.stmts {
        stmt_children_mut(s, &mut |c| child(c, ls));
    }
    if let Some(v) = b.value.as_deref_mut() {
        expr(v, Role::Read, ls);
    }
}

fn child(c: ChildMut<'_>, ls: &Ls) {
    match c {
        ChildMut::Expr(x, _, role) => expr(x, role, ls),
        ChildMut::Block(b, ..) => moves(b, ls),
        ChildMut::Place(p, role) => place_children_mut(p, role, &mut |c| child(c, ls)),
    }
}

fn expr(x: &mut Expr, role: Role, ls: &Ls) {
    let l = match &x.kind {
        ExprKind::Local(l) if role != Role::Base => Some(*l),
        ExprKind::Move(Place::Local(l)) => Some(*l),
        _ => None,
    };
    if let Some(l) = l.filter(|l| ls.0.contains(l)) {
        x.kind = match ls.1 {
            Make::Move => ExprKind::Move(Place::Local(l)),
            Make::Dup => ExprKind::Dup(Place::Local(l)),
            Make::Read => ExprKind::Local(l),
        };
        return;
    }
    expr_children_mut(x, &mut |c| child(c, ls));
}

/// A function `t.f(n: U32, i: U32, c: Bool) -> U32` of `body`.
fn f(body: &str) -> String {
    format!("pub fn f(n: U32, i: U32, c: Bool) -> U32 uses {{Alloc}} {{\n{body}\n}}\n")
}

#[test]
fn a_read_before_a_move_of_its_root_is_named_before() {
    // (b) of the root gone: the read of `h.n` goes to a `let` before the call
    // (a copy: a `U32`), the call after it (E1, (c)).
    let h = "  let h = mkh(n)\n";
    passes(
        &f(&format!("{h}  h.n + eatn(move h)")),
        &["h"],
        &["let __t: U32 = h.1", "t.eatn(move move h)", "(__t + __t)"],
    );
    // Of an arm of a form too: `gone` is a log the outer node reads.
    let b = "  let b = mk(n)\n";
    passes(
        &f(&format!("{b}  fk(b.len(), if c {{ take(move b) }} else {{ 0 }})")),
        &["b"],
        &["let __t: U32 = len(span(b))", "if c {", "t.take(move move b)", "t.fk(__t, __t)"],
    );
    // Of no other effect: no statement is put out but the read.
    passes(
        &f(&format!("{b}  b.len() +% take(move b)")),
        &["b"],
        &["let __t: U32 = len(span(b))", "(__t +% t.take(move move b))"],
    );
}

#[test]
fn the_condition_of_a_while_that_moves_is_opened() {
    // The condition puts the read out: the `while true` of `cond.rs`.
    let body =
        "  var h = mkh(n)\n  var t: U32 = 0\n  while h.n > eatn(move h) {\n    h = mkh(t)\n    t = t + 1\n  }\n  t";
    passes(&f(body), &["h"], &["while true {", "let __t: U32 = h.1", "if (!(__t > t.eatn(move move h))) {", "break"]);
}

#[test]
fn a_move_is_named_before_a_later_write_of_its_place() {
    // The value is the buffer before the write (§3.5), not the new one.
    let body = "  var a = mk(n)\n  let t = (move a, {\n    a = mk(2)\n    3\n  })\n  t.1 + a.len()";
    let core = passes(&f(body), &["a"], &["let __t: Buf[F32] = move a", "a = t.mk(2:U32)", "(move __t, 3:U32)"]);
    assert!(!core.contains("(move a, 3"), "{core}");
}

#[test]
fn what_no_later_child_writes_stays_in_the_tree() {
    // No element goes to a `let`: the `Move` acts on nothing (decided 1.1).
    let apart = "  let w = mkh(n)\n  let s = Two { a: mkh(n), b: move w }\n  s.a.n";
    let core = passes(&f(apart), &["w"], &["Two {", "t.mkh(n)", "move w"]);
    assert!(!core.contains("__t"), "{core}");
    // A later element that puts statements out takes no earlier `Move`.
    let form = "  let v = mkh(n)\n  let s = Two { a: move v, b: if c { mkh(1) } else { mkh(2) } }\n  s.a.n";
    let core = passes(&f(form), &["v"], &["let __t: t.H = if c", "Two {", "move v", "__t"]);
    assert!(!core.contains("= move v"), "{core}");
}

#[test]
fn an_assignment_at_an_index_of_a_move_passes_v10() {
    let body = "  var hs = [mk(1), mk(2)]\n  let b = mk(n)\n  hs[i] = move b\n  hs[0].len()";
    // An overwrite names its value first and its place of an index by an alias (W8-04 U5-1):
    // the normalization adds no `__t`.
    let parts = [
        "let b: Buf[F32] = t.mk(n)",
        "let __new: Buf[F32] = move b",
        "alias inout __to: Buf[F32] = hs[__index]",
        "__to = move __new",
    ];
    let core = passes(&f(body), &["b"], &parts);
    assert!(!core.contains("let __t: Buf[F32] = move b"), "{core}");
}

#[test]
fn a_read_of_an_aggregate_before_a_move_of_its_root_is_copied() {
    // `h.arr` is a value, its root gone after: a copy, no `__r` of it.
    let body = "  let h = G { arr: [1, 2, 3, 4], b: mk(n) }\n  let t = (h.arr, eatg(move h))\n  t.0[0] + t.1";
    let core = passes(&f(body), &["h"], &["let __t: [U32; 4] = h.0", "(__t, t.eatg(move move h))"]);
    assert!(!core.contains("__r"), "{core}");
}

/// The same source, the `Move` left out: none of the reads is taken.
#[test]
fn of_no_move_the_reads_stay() {
    let h = "  let h = mkh(n)\n";
    let core = made(&f(&format!("{h}  h.n + eatn(move h)")), &["h"], Make::Read).expect("normalized");
    assert!(core.contains("let __t: U32 = t.eatn(move h)") && core.contains("(h.1 + __t)"), "{core}");
    assert!(!core.contains("= h.1"), "{core}");
}

/// A `Dup` reads its place, so it is named before a later write of it, but
/// leaves it: an earlier read of it stays in the tree.
#[test]
fn a_dup_reads_its_place_and_leaves_it() {
    let b = "  let b = mk(n)\n";
    let core = made(&f(&format!("{b}  b.len() +% take(move b)")), &["b"], Make::Dup).expect("normalized");
    assert!(core.contains("(len(span(b)) +% t.take(move dup b))") && !core.contains("__t"), "{core}");
    let body = "  var a = mk(n)\n  let t = (move a, {\n    a = mk(2)\n    3\n  })\n  t.1 + a.len()";
    let core = made(&f(body), &["a"], Make::Dup).expect("normalized");
    assert!(core.contains("let __t: Buf[F32] = dup a") && core.contains("(move __t, 3:U32)"), "{core}");
}
