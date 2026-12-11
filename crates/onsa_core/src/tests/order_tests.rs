//! W8-03 C3a1a and C3a1b: the normalization (`order/`), its rule and how it
//! takes an earlier child. A function `t.f` of a source after [`HEAD`] is
//! lowered: written, its Core verified in the normal form by the lowering. The terms
//! that no source reaches (the closure, (w), a value a panic shows) are
//! tried on the rule itself, of summaries made by hand.

use super::core_opts;
use crate::ir::*;
use crate::order::{Halt, Left, Pending, Rest, Slot, Term, Walk};
use crate::walk::Role;
use crate::{LowerOptions, dump_item};
use std::time::Duration;

const HEAD: &str = "pub struct P {
  a: U32,
  b: U32,
}
pub struct W {
  a: U32,
  q: P,
}
fn bump(inout k: U32) -> U32 {
  k = k + 10
  k
}
fn one(x: U32) -> U32 {
  x
}
fn two(a: U32, b: U32) -> U32 {
  a +% b
}
fn put(inout k: U32, v: U32) -> U32 {
  k = v
  k
}
fn mkp(a: U32) -> P {
  P { a: a, b: a }
}
fn first(p: P, x: U32) -> U32 {
  p.a +% x
}
fn setp(inout p: P) -> U32 {
  p.a = 7
  1
}
fn firstt(t: (U32, P)) -> U32 {
  t.0
}
fn zs(inout s: Span[U32], v: U32) -> U32 {
  v
}
";

/// The function `t.f` of `body` after [`HEAD`], lowered with the new
/// normalization: its Core without the numbers of the locals (`__t@4` is
/// `__t`).
fn next(body: &str) -> String {
    let src = format!("{HEAD}{body}");
    let m = core_opts(&src, LowerOptions::default());
    plain(&dump_item(&m, "t.f"))
}

/// `text` without the numbers of the locals.
pub(super) fn plain(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '@' && chars.peek().is_some_and(|d| d.is_ascii_digit()) {
            while chars.next_if(|d| d.is_ascii_digit()).is_some() {}
        } else {
            out.push(c);
        }
    }
    out
}

/// `body` is written, its Core holding each of `parts` in order.
fn written(body: &str, parts: &[&str]) -> String {
    let core = next(body);
    let mut at = 0;
    for p in parts {
        let found = core[at..].find(p).unwrap_or_else(|| panic!("`{p}` not after {at} in:\n{core}"));
        at += found + p.len();
    }
    core
}

const XS: &str = "pub fn f(xs: [U32; 4], i: U32, j: U32, c: Bool, p: P) -> U32 {\n";

/// `t.f` of [`XS`] of `body`.
fn f(body: &str) -> String {
    format!("{XS}{body}\n}}\n")
}

/// [`f`], a local `k` written by `bump` first.
fn fk(body: &str) -> String {
    f(&format!("  var k: U32 = 0\n{body}"))
}

#[test]
fn acts_takes_an_earlier_effect_before_what_acts() {
    // (a): `xs[i]` may panic, and the call that writes `k` goes out before.
    written(&fk("  two(xs[i], bump(inout k))"), &["let __t: U32 = xs[i]", "= t.bump(inout k)", "t.two(__t, __t)"]);
    written(&fk("  two(i, bump(inout k))"), &["let __t: U32 = t.bump(inout k)", "t.two(i, __t)"]);
}

#[test]
fn acts_counts_a_write_seen_out_of_what_was_put_out() {
    // (a) by the write alone: `k = 1` is no node of effects, but `k` is seen
    // out of it, so `xs[i]` (which may panic) goes before (C1 から (4)).
    written(&fk("  xs[i] +% ({\n    k = 1\n    k\n  })"), &["let __t: U32 = xs[i]", "k = 1:U32", "(__t +% k)"]);
    // A write to a local the block declares is not seen out of it.
    written(&f("  xs[i] +% ({\n    var l = j\n    l = 1\n    l\n  })"), &["l = 1", "(xs[i] +% l)"]);
}

#[test]
fn apart_takes_an_earlier_effect_before_an_element_made_apart() {
    // (a'): C makes `mkp(1)` before the literal (D2).
    written(&f("  let w = W { a: xs[i], q: mkp(1) }\n  w.a"), &["let __t: U32 = xs[i]", "W {", "__t", "t.mkp(1:U32)"]);
    // An element made apart first, the effect after it in the tree.
    written(&f("  let w = W { q: mkp(1), a: xs[i] }\n  w.a"), &["W {", "t.mkp(1:U32)", "xs[i]"]);
}

#[test]
fn reads_takes_an_earlier_read_of_a_place_written_after() {
    // (b): `k` is read before the call writes it.
    written(&fk("  k +% bump(inout k)"), &["let __t: U32 = k", "= t.bump(inout k)", "(__t +% __t)"]);
    written(&fk("  i +% bump(inout k)"), &["let __t: U32 = t.bump(inout k)", "(i +% __t)"]);
}

#[test]
fn reads_takes_a_read_before_a_call_that_writes_at_a_statement() {
    // H-1: the call at the root of a statement in a block flattened writes
    // `k`, seen once it is walked, so the earlier read of `k` goes before.
    let call = "({\n    let _ = bump(inout k)\n    1\n  })";
    let bump = "t.bump(inout k)";
    written(&fk(&format!("  k +% {call}")), &["let __t: U32 = k", bump, "(__t +% 1:U32)"]);
    written(&fk(&format!("  xs[k % 4] +% {call}")), &["let __t: U32 = xs[", bump, "(__t +% 1:U32)"]);
    let body = format!("  var s: U32 = 0\n  for _ in k ..< {call} {{\n    s = 1\n  }}\n  s");
    written(&fk(&body), &["let __t: U32 = k", bump, "for _ in __t..1:U32"]);
    written(
        &fk(&format!("  if k > {call} {{\n    return 1\n  }}\n  0")),
        &["let __t: U32 = k", bump, "if (__t > 1:U32)"],
    );
    written(&fk(&format!("  let q = P {{ a: k, b: {call} }}\n  q.a")), &["let __t: U32 = k", bump, "__t"]);
    // Of an earlier read of another place, nothing is taken.
    written(&fk(&format!("  j +% {call}")), &[bump, "(j +% 1:U32)"]);
}

#[test]
fn acts_counts_what_leaves_and_what_is_made_apart() {
    // M-1: a statement that leaves acts (`Walk::record`), and so does a
    // literal of an element made apart that a statement leaves in its tree.
    let leaves = "  xs[i] +% ({\n    if c {\n      return 1\n    }\n    3\n  })";
    written(&f(leaves), &["let __t: U32 = xs[i]", "return 1", "(__t +% 3:U32)"]);
    for jump in ["break", "continue"] {
        let body = format!("    s = s +% (xs[i] +% ({{\n      if c {{\n        {jump}\n      }}\n      3\n    }}))");
        let src = f(&format!("  var s: U32 = 0\n  for _ in 0 ..< j {{\n{body}\n  }}\n  s"));
        written(&src, &["let __t: U32 = xs[i]", jump, "(__t +% 3:U32)"]);
    }
    written(
        &f("  xs[i] +% ({\n    let t = (mkp(j), 1)\n    t.1\n  })"),
        &["let __t: U32 = xs[i]", "let t", "(__t +% t.1)"],
    );
    written(&f("  xs[i] +% ({\n    let t = (j, 1)\n    t.1\n  })"), &["let t", "(xs[i] +% t.1)"]);
}

/// A second `Let` of a local seen writes it (a Core made by hand: the
/// lowering makes one of a parameter in no source of this test), so in a
/// block flattened after `xs[i]` it acts.
#[test]
fn a_second_let_of_a_local_seen_writes_it() {
    let src = format!("{HEAD}{}", f("  xs[i] +% ({\n    let t = j\n    t\n  })"));
    let mut m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    m.writes = crate::writes::module(&m);
    let g = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
    let mut def = m.fns[g].clone();
    let j = def.params[2].local;
    let Some(ExprKind::Binary { rhs: block, .. }) =
        def.body.as_mut().and_then(|b| b.value.as_mut()).map(|v| &mut v.kind)
    else {
        panic!("a binary: {:?}", def.body)
    };
    let ExprKind::Block(b) = &mut block.kind else { panic!("a block: {block:?}") };
    let StmtKind::Let(t, _) = &mut b.stmts[0].kind else { panic!("a let: {:?}", b.stmts[0]) };
    // `let t = j` made `let j = j`, the value `j`.
    let t = std::mem::replace(t, j);
    let value = b.value.as_mut().expect("a value");
    assert!(matches!(value.kind, ExprKind::Local(l) if l == t), "{value:?}");
    value.kind = ExprKind::Local(j);
    let text = normalized(&mut m, g, &def);
    let (taken, again) = (text.find("let __t: U32 = xs[i]"), text.find("let j: U32 = j"));
    assert!(taken.zip(again).is_some_and(|(a, b)| a < b), "{text}");
}

/// V-24 (W8-03 U7b2): an end of a `for` that is a literal, a constant or a
/// local of a value nothing in the function writes is kept; another is held
/// in a `let __t` before the loop, `lo` first: a call, and a local written
/// anywhere in the function (after the loop, or by an `inout` argument of a
/// callee that does not write it, risk 1 of the advice A).
#[test]
fn a_for_keeps_its_ends_or_holds_them() {
    let look = "fn look(inout k: U32) -> U32 {\n  k\n}\n";
    let kept =
        written(&f("  var s: U32 = 0\n  for k in 1 ..< j {\n    s = s +% k\n  }\n  s"), &["for k in 1:U32..j {"]);
    assert!(!kept.contains("__t"), "{kept}");
    let after = "  var n = j\n  var s: U32 = 0\n  for k in 0 ..< n {\n    s = s +% k\n  }\n  n = 0\n  s +% n";
    written(&f(after), &["let __t: U32 = n", "for k in 0:U32..__t {"]);
    let touch = "  var n = j\n  var s: U32 = 0\n  for _ in 0 ..< n {\n    s = s +% look(inout n)\n  }\n  s";
    written(&format!("{look}{}", f(touch)), &["let __t: U32 = n", "for _ in 0:U32..__t {", "t.look(inout n)"]);
    let call = "  var n = j\n  var s: U32 = 0\n  for k in n ..< bump(inout n) {\n    s = s +% k\n  }\n  s";
    written(&f(call), &["let __t: U32 = n", "let __t: U32 = t.bump(inout n)", "for k in __t..__t {"]);
}

/// A local of a second `Let` (a Core made by hand: a flow binds one in
/// several blocks, R-523) is written: an end of it is held; of one, kept.
#[test]
fn an_end_of_a_local_of_two_lets_is_held() {
    let src = format!("{HEAD}{}", f("  let n = j\n  var s: U32 = 0\n  for k in 0 ..< n {\n    s = s +% k\n  }\n  s"));
    let mut m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    m.writes = crate::writes::module(&m);
    let g = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
    let once = normalized(&mut m.clone(), g, &m.fns[g].clone());
    assert!(once.contains("for k in 0:U32..n {") && !once.contains("__t"), "{once}");
    let mut def = m.fns[g].clone();
    let stmts = &mut def.body.as_mut().expect("a body").stmts;
    let StmtKind::Let(n, _) = stmts[0].kind else { panic!("a let: {:?}", stmts[0]) };
    let span = stmts[0].span;
    stmts.push(Stmt { span, kind: StmtKind::Let(n, Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(1)))) });
    let twice = normalized(&mut m, g, &def);
    assert!(twice.contains("let __t: U32 = n\n  for k in 0:U32..__t {"), "{twice}");
}

/// The Core of `t.f`, `m.fns[g]`, its body that of `def` normalized.
fn normalized(m: &mut Module, g: usize, def: &FnDef) -> String {
    let (body, locals) = super::normalized_body(m, def).expect("written");
    (m.fns[g].body, m.fns[g].locals) = (body, [def.locals.clone(), locals].concat());
    plain(&dump_item(m, "t.f"))
}

#[test]
fn what_reads_no_place_written_is_not_taken() {
    // (DST) is of a literal alone: a value that reads its place is no stop.
    written(&fk("  k = k +% 1\n  k"), &["k = (k +% 1:U32)"]);
    written(&fk("  k = if k > 0 { 1 } else { 2 }\n  k"), &["k = if (k > 0:U32)"]);
    // The reads of a statement put out are let go: `t` is read, not `k`.
    let call = "({\n    let _ = bump(inout k)\n    1\n  })";
    written(
        &fk(&format!("  (({{\n    let t = k\n    t\n  }}) +% 1) +% {call}")),
        &["let t: U32 = k", "t.bump(inout k)", "((t +% 1:U32) +% 1:U32)"],
    );
    // The base of a place is not read: `w.q.a` is, which `w.a = 1` does not write.
    let w = "  var w = W { a: i, q: p }\n";
    written(&f(&format!("{w}  w.q.a +% ({{\n    w.a = 1\n    1\n  }})")), &["w.0 = 1:U32", "(w.1.0 +% 1:U32)"]);
}

#[test]
fn the_base_of_a_place_an_inout_writes_through_is_not_read() {
    // L1: of `inout s.a` the place `s.a` is read, not all of `s`, so the
    // write of `s.b` before it takes nothing.
    let s = "  var s = p\n";
    let inner = "{\n    let o = put(inout s.b, 1)\n    o\n  }";
    written(&f(&format!("{s}  put(inout s.a, {inner})")), &["t.put(inout s.1, 1:U32)", "t.put(inout s.0, o)"]);
    let w = "  var w = W { a: i, q: p }\n";
    written(
        &f(&format!("{w}  put(inout w.q.a, {{\n    w.a = 1\n    1\n  }})")),
        &["w.0 = 1:U32", "t.put(inout w.1.0, 1:U32)"],
    );
}

#[test]
fn count_takes_an_earlier_effect_before_another() {
    // (c): two nodes that may panic in one tree (review A-1: `a / b + c / d`).
    written(&f("  xs[i] +% xs[j]"), &["let __t: U32 = xs[i]", "(__t +% xs[j])"]);
    written(&f("  (i / j) +% (j / i)"), &["let __t: U32 = (i / j)", "(__t +% (j / i))"]);
    written(&f("  xs[i] +% j"), &["(xs[i] +% j)"]);
    // Of a `Logic` the left, its right stays (D3); of a `for`, the low end (the high is held, V-24).
    written(
        &f("  if (i / j > 0) && (j / i > 0) {\n    return 1\n  }\n  0"),
        &["let __t: Bool = ((i / j) > 0", "(__t && "],
    );
    let body = "  var s: U32 = 0\n  for _ in one(i) ..< one(j) {\n    s = 1\n  }\n  s";
    written(&f(body), &["let __t: U32 = t.one(i)", "let __t: U32 = t.one(j)", "__t..__t"]);
}

#[test]
fn own_takes_an_effect_before_its_node_of_effects() {
    // E1: the checked `+` after the check of `xs[i]`, a call after it.
    written(&f("  xs[i] + 1"), &["let __t: U32 = xs[i]", "(__t + 1:U32)"]);
    written(&f("  one(xs[i])"), &["let __t: U32 = xs[i]", "t.one(__t)"]);
    written(&f("  xs[i] +% 1"), &["(xs[i] +% 1:U32)"]);
    // Taken, an effect leaves its node, which is then taken no more.
    written(&fk("  one(xs[i] +% ({\n    k = 1\n    k\n  }))"), &["let __t: U32 = xs[i]", "k = 1", "t.one((__t +% k))"]);
}

#[test]
fn what_is_taken_counts_as_put_out() {
    // B-M1: the `let` E1 makes of `xs[j]` in `one` acts, so `u / v` goes
    // before it (else after, by E1 of `two`).
    let src = "pub fn f(xs: [U32; 4], j: U32, u: U32, v: U32) -> U32 {\n  two(u / v, one(xs[j]))\n}\n";
    // `one(…)` is taken by E1 of `two` too.
    let parts = ["let __t: U32 = (u / v)", "let __t: U32 = xs[j]", "let __t: U32 = t.one(__t)", "t.two(__t, __t)"];
    written(src, &parts);
    // An outer node takes before what an inner one took.
    let body = "  two(xs[i], one(xs[j] +% ({\n    k = 1\n    k\n  })))";
    let parts = ["let __t: U32 = xs[i]", "let __t: U32 = xs[j]", "k = 1", "= t.one((__t +% k))", "t.two(__t, __t)"];
    written(&fk(body), &parts);
}

#[test]
fn dest_takes_a_literal_assigned_that_reads_its_place() {
    let w = "  var w = W { a: i, q: p }\n";
    written(&f(&format!("{w}  w = W {{ a: w.q.b, q: p }}\n  w.a")), &["let __t: t.W = t.W {", "w = __t"]);
    written(&f(&format!("{w}  w = W {{ a: j, q: p }}\n  w.a")), &["w = t.W {"]);
    // H1: a literal as the value is walked, of a block flattened.
    let block = "  w = ({\n    let t = j\n    W { a: w.q.b, q: P { a: t, b: w.a } }\n  })\n  w.a";
    written(&f(&format!("{w}{block}")), &["let t: U32 = j", "let __t: t.W = t.W {", "w = __t"]);
    written(&f(&format!("{w}  w = ({{\n    let t = j\n    W {{ a: t, q: p }}\n  }})\n  w.a")), &["w = t.W { a: t"]);
}

#[test]
fn the_condition_of_a_form_counts_with_its_arms() {
    // B-M1: the form goes out, and the effect of its condition left in it
    // acts, so `u / v` is taken by (a) before it (else after it, by E1).
    let src =
        "pub fn f(xs: [U32; 4], j: U32, u: U32, v: U32) -> U32 {\n  two(u / v, if xs[j] > 0 { 1 } else { 2 })\n}\n";
    written(src, &["let __t: U32 = (u / v)", "let __t: U32 = if (xs[j] > 0", "t.two(__t, __t)"]);
    // Of an earlier child of no effect, nothing is taken.
    let src =
        "pub fn f(xs: [U32; 4], j: U32, u: U32, v: U32) -> U32 {\n  two(u +% v, if xs[j] > 0 { 1 } else { 2 })\n}\n";
    written(src, &["let __t: U32 = if (xs[j] > 0", "t.two((u +% v), __t)"]);
    // (b) by what an arm writes (review A-1).
    let src = "pub fn f(i: U32, c: Bool) -> U32 {\n  var x = i\n  let t = (x, if c {\n    x = 1\n    2\n  } else {\n    3\n  }, x)\n  t.0\n}\n";
    written(src, &["let __t: U32 = x", "= if c", "(__t, __t, x)"]);
}

#[test]
fn forms_blocks_and_writes_go_out_of_a_tree() {
    // R1: a form and a node that writes at an argument; a block flattened.
    written(&f("  one(if c { i } else { 2 })"), &["let __t: U32 = if c", "t.one(__t)"]);
    written(&fk("  one(bump(inout k))"), &["let __t: U32 = t.bump(inout k)", "t.one(__t)"]);
    written(&f("  one({\n    let a = i +% 1\n    a\n  })"), &["let a: U32 = (i +% 1:U32)", "t.one(a)"]);
    // A form at a root stays.
    written(&fk("  let a = if c { bump(inout k) } else { 2 }\n  a"), &["let a: U32 = if c", "t.bump(inout k)"]);
}

const PS: &str = "pub fn f(qs: [P; 4], ws: [[U32; 4]; 4], xs: [U32; 4], i: U32, j: U32) -> U32 {\n";

/// `t.f` of [`PS`] of `body`.
fn ps(body: &str) -> String {
    format!("{PS}{body}\n}}\n")
}

#[test]
fn a_place_is_named_by_its_role() {
    // A place of an aggregate read that what follows does not write: named.
    let (ps_, ys, n) = ("  var ps = qs\n", "  var ys = xs\n", "  var n = i\n");
    let parts = ["alias __r: t.P = qs[i]", "t.bump(inout n)", "t.first(__r, __t)"];
    written(&ps(&format!("{n}  first(qs[i], bump(inout n)) +% n")), &parts);
    // Written by it: copied.
    let parts = ["let __t: t.P = ps[i]", "t.setp(inout ps[", "(__t, __t)"];
    written(&ps(&format!("{ps_}  let t = (ps[i], setp(inout ps[0]))\n  t.1 +% ps[0].a")), &parts);
    // Of an `inout`, named to write through; a base, named.
    let parts = ["alias inout __r: U32 = ys[i]", "t.bump(inout n)", "t.put(inout __r, __t)"];
    written(&ps(&format!("{ys}{n}  put(inout ys[i], bump(inout n)) +% ys[0] +% n")), &parts);
    let parts = ["alias __r: [U32; 4] = ws[i]", "t.bump(inout n)", "__r[__t]"];
    written(&ps(&format!("{n}  ws[i][bump(inout n)] +% n")), &parts);
    // A scalar place, a call, a literal not at a destination: to a `let`.
    written(
        &ps("  firstt((xs[i], mkp(j)))"),
        &["let __t: U32 = xs[i]", "let __t: (U32, t.P) = (__t, t.mkp(j))", "t.firstt(__t)"],
    );
}

#[test]
fn a_name_of_a_value_written_after_is_taken_again() {
    // Review A-1: named before `bump`, which writes `n` (not `ps`); copied
    // before `setp`, which writes `ps` (no look ahead).
    let body = "  var ps = qs\n  var n = i\n  let t = (ps[n], bump(inout n), setp(inout ps[0]))\n  t.1 +% n +% ps[0].a";
    let parts =
        ["alias __r: t.P = ps[n]", "t.bump(inout n)", "let __t: t.P = __r", "t.setp(inout ps[", "(__t, __t, __t)"];
    written(&ps(body), &parts);
}

#[test]
fn a_name_taken_after_its_reads_were_folded_is_taken_again() {
    // C3a1b/b M-1: the index is known in range, so `ps[n % 4]` has no
    // effect and is named by (b) once `bump` writes `n`, after its reads
    // were folded; the read it keeps (`ps`) is counted again, so that
    // `setp`, which writes `ps`, copies the name before it.
    let body =
        "  var ps = qs\n  var n = i\n  let t = (ps[n % 4], bump(inout n), setp(inout ps[0]))\n  t.0.a +% t.1 +% n";
    let parts = ["alias __r: t.P = ps[known", "t.bump(inout n)", "let __t: t.P = __r", "t.setp(inout ps["];
    written(&ps(body), &parts);
}

#[test]
fn the_closure_takes_an_element_made_apart_before_one_taken() {
    // Memo 2.3: `xs[j]` by (a'), then `mkp(i)` by (a), as it is evaluated before.
    let parts = ["let __t: t.P = t.mkp(i)", "let __t: U32 = xs[j]", "(__t, __t, t.mkp(j))"];
    written(&f("  let t = (mkp(i), xs[j], mkp(j))\n  t.1"), &parts);
}

#[test]
fn a_value_a_panic_shows_is_not_counted() {
    // Two checks are shown by the `assert`: neither is taken, but the
    // comparison counts both.
    let core = written(&f("  assert xs[i] == xs[j]\n  0"), &["let __t: U32 = xs[i]", "(__t == xs[j])", "panic"]);
    assert!(core.contains("; xs[i], xs[j])"), "{core}");
    // C3a1b/b L-2: the shown values take nothing more (one `let __t`, of `xs[i]`).
    assert_eq!(core.matches("let __t").count(), 1, "{core}");
}
/// A flattened block that leaves (a Core made by hand: sema rejects the
/// source): the rest of its statement and of its block is not reached and
/// is dropped, up to the block that opens; what follows that is kept.
#[test]
fn what_follows_a_block_that_leaves_is_dropped() {
    let src = format!("{HEAD}{}", f("  var k = i\n  if c {\n    let y = one(k)\n    k = y\n  }\n  k"));
    let mut m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    m.writes = crate::writes::module(&m);
    let g = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
    let mut def = m.fns[g].clone();
    let (param, body) = (def.params[1].local, def.body.as_mut().expect("a body"));
    let StmtKind::If(_, arm, _) = &mut body.stmts[1].kind else { panic!("an if: {:?}", body.stmts[1]) };
    let StmtKind::Let(_, Expr { kind: ExprKind::Call { args, .. }, .. }) = &mut arm.stmts[0].kind else {
        panic!("a let of a call: {:?}", arm.stmts[0])
    };
    // `one({ return i })`.
    let (ty, span) = (args[0].expr.ty, args[0].expr.span);
    let leave = Stmt { span, kind: StmtKind::Return(Some(Expr::new(ty, span, ExprKind::Local(param)))) };
    args[0].expr = Expr::new(ty, span, ExprKind::Block(Block { stmts: vec![leave], value: None }));
    let text = normalized(&mut m, g, &def);
    assert!(text.contains("  if c {\n    return i\n  }\n  k\n}"), "{text}");
    assert!(!text.contains("let y") && !text.contains("k = y"), "{text}");
}

/// The rule on summaries made by hand, in a walk of `t.f` of [`XS`]:
/// `made` writes what it will in `Walk::seen` and makes the earlier
/// children, of which the first `shown` are values a panic shows, and the
/// child, which puts out a `break` when `put`.
fn rule(put: bool, shown: usize, made: impl FnOnce(&mut Walk<'_>) -> (Vec<Rest>, Rest)) -> Vec<(usize, Term)> {
    let src = format!("{HEAD}{}", f("  0"));
    let m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    let g = m.fns.iter().find(|f| f.name == "t.f").expect("t.f");
    let mut w = Walk::new(&m, g, crate::alias::with_views(g, &m.tys, &|t| m.facts(t).views));
    let (list, r) = made(&mut w);
    let unit = Expr::new(Types::UNIT, onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0), ExprKind::Lit(Lit::Unit));
    let mut xs = vec![unit.clone(); list.len()];
    let mut pending = Pending::default();
    for (k, (x, p)) in xs.iter_mut().zip(list).enumerate() {
        pending.push(Left::One(Slot::Expr(x)), (Role::Read, k >= shown), p, &w.seen);
    }
    let at = w.mark();
    w.out.extend(put.then_some(Stmt { span: unit.span, kind: StmtKind::Break(0) }));
    w.before(&mut pending, at, &r, true).into_iter().map(|(j, t, _)| (j, t)).collect()
}

/// A summary that wrote a place not known (of a call, or of a form in its
/// arms), at the end of `Walk::seen`.
fn wrote(w: &mut Walk<'_>) -> Rest {
    let at = w.seen.mark();
    w.seen.write(None);
    Rest { seen: (at, w.seen.written()), ..Rest::default() }
}

#[test]
fn writes_takes_an_earlier_root_that_writes_before_statements() {
    // A statement put out (a `break`) after an earlier root that writes.
    assert_eq!(rule(true, 0, |w| (vec![wrote(w)], Rest::default())), vec![(0, Term::Writes)]);
    // No statement put out.
    assert_eq!(rule(false, 0, |w| (vec![wrote(w)], Rest::default())), vec![]);
    // The write of a local declared after the mark of the root is not seen out of it.
    let local = |w: &mut Walk<'_>| {
        let at = w.seen.mark();
        w.seen.declare(LocalId(0));
        w.seen.write(Some(crate::paths::Path { root: LocalId(0), steps: Vec::new() }));
        (vec![Rest { seen: (at, w.seen.written()), ..Rest::default() }], Rest::default())
    };
    assert_eq!(rule(true, 0, local), vec![]);
}

#[test]
fn a_child_taken_makes_the_earlier_ones_follow() {
    // `(mkp(a), xs[j], mkq(b))` (memo 2.3): `xs[j]` by (a'), then `mkp(a)` by (a).
    let own = || Rest { own: true, ..Rest::default() };
    let eff = || Rest { eff: true, ..Rest::default() };
    assert_eq!(rule(false, 0, |_| (vec![own(), eff()], own())), vec![(1, Term::Apart), (0, Term::Acts)]);
    // No later one taken: the element made apart first stays.
    assert_eq!(rule(false, 0, |_| (vec![own(), Rest::default()], own())), vec![]);
    // `(xs[i], xs[j], xs[k])` before the last: (c) of both, from the last.
    assert_eq!(rule(false, 0, |_| (vec![eff(), eff()], eff())), vec![(1, Term::Count), (0, Term::Acts)]);
    // W8-03 C4d: one taken of an element made apart alone, by a term but
    // (a) (on summaries made by hand: (b') of a write of it), makes them follow too.
    let read = |w: &mut Walk<'_>| {
        w.reads.push((None, true));
        Rest { reads: w.reads.len() - 1..w.reads.len(), ..Rest::default() }
    };
    let taken = rule(false, 0, |w| (vec![eff(), Rest { own: true, ..wrote(w) }], read(w)));
    assert_eq!(taken, vec![(1, Term::Read), (0, Term::Acts)]);
}

#[test]
fn values_a_panic_shows_meet_no_count_but_what_acts() {
    let eff = || Rest { eff: true, ..Rest::default() };
    // (c) and E1 count none of them (memo 2.1)…
    assert_eq!(rule(false, 1, |_| (vec![eff()], eff())), vec![]);
    assert_eq!(rule(false, 2, |_| (vec![eff(), eff()], eff())), vec![]);
    // …but (a) is of them: by the closure, before one counted and taken.
    assert_eq!(rule(false, 1, |_| (vec![eff(), eff()], eff())), vec![(1, Term::Count), (0, Term::Acts)]);
}

#[test]
fn a_step_checked_is_a_node_of_effects() {
    // C3a2: the check of `ys[…]` after that of its index (E1, (c)).
    let ys = "  var ys = xs\n";
    written(&f(&format!("{ys}  ys[xs[i]] = 1\n  ys[0]")), &["let __t: U32 = xs[i]", "ys[__t] = 1:U32"]);
    // An index known in range: the step is no node of effects.
    let core = written(&f(&format!("{ys}  ys[xs[i] % 4] = 1\n  ys[0]")), &["ys[known (xs[i] % 4:U32)] = 1:U32"]);
    assert!(!core.contains("let __t"), "{core}");
    // A step `Field` is of its prefix alone.
    let ps_ = "  var ps = [p, p, p, p]\n";
    written(&f(&format!("{ps_}  ps[xs[i]].a = 1\n  ps[0].a")), &["let __t: U32 = xs[i]", "ps[__t].0 = 1:U32"]);
}

const GRID: &str = "fn pl(s: [Span[U32]; 2]) -> U32 {\n  1\n}\nfn plw(inout s: [Span[U32]; 2]) -> U32 {\n  1\n}\n";

#[test]
fn a_prefix_is_named_before_the_effect_of_its_index() {
    // S-1274: of `grid[i][4 / z]`, the prefix `grid[i]` (its check) before
    // `4 / z` (up to 4: checked), named written through as the place assigned.
    let body =
        "pub fn f(g: [[U32; 4]; 4], i: U32, z: U32) -> U32 {\n  var grid = g\n  grid[i][4 / z] = 3\n  grid[0][0]\n}\n";
    let parts = ["alias inout __r: [U32; 4] = grid[i]", "let __t: U32 = (4:U32 / z)", "__r[__t] = 3:U32"];
    written(body, &parts);
}

#[test]
fn a_prefix_of_an_alias_is_named_as_its_local() {
    // The place of the `alias` of a planar argument: its prefix named
    // written through when the local is (`4 / z` of a row of 3: checked).
    let g = "[[[[U32; 4]; 2]; 3]; 2]";
    let read = format!("{GRID}pub fn f(g: {g}, i: U32, z: U32) -> U32 {{\n  pl(g[i][4 / z])\n}}\n");
    let parts = [
        "alias __r: [[[U32; 4]; 2]; 3] = g[i]",
        "let __t: U32 = (4:U32 / z)",
        "alias __planar: [[U32; 4]; 2] = __r[__t]",
    ];
    written(&read, &parts);
    let write =
        format!("{GRID}pub fn f(g0: {g}, i: U32, z: U32) -> U32 {{\n  var g = g0\n  plw(inout g[i][4 / z])\n}}\n");
    let parts = [
        "alias inout __r: [[[U32; 4]; 2]; 3] = g[i]",
        "= (4:U32 / z)",
        "alias inout __planar: [[U32; 4]; 2] = __r[__t]",
    ];
    written(&write, &parts);
}

#[test]
fn read_takes_a_value_that_writes_what_its_place_reads() {
    // (b'): the value writes `k`, the place reads it after (§3.5). Known in
    // range, the place has no effect, so (c) holds not.
    let value = "if c {\n    k = 1\n    7\n  } else {\n    8\n  }";
    for place in ["ys[k % 4]", "ys[k]"] {
        let body = format!("  var ys = xs\n  var k = i\n  {place} = {value}\n  ys[0]");
        let to = if place == "ys[k]" { "ys[k] = __t" } else { "ys[known (k % 4:U32)] = __t" };
        written(&f(&body), &["let __t: U32 = if c", "k = 1:U32", to]);
    }
    // On summaries made by hand: of a read, a write seen out of the earlier child.
    let read = |w: &mut Walk<'_>| {
        w.reads.push((None, true));
        Rest { reads: w.reads.len() - 1..w.reads.len(), ..Rest::default() }
    };
    assert_eq!(rule(false, 0, |w| (vec![wrote(w)], read(w))), vec![(0, Term::Read)]);
    assert_eq!(rule(false, 0, |w| (vec![wrote(w)], Rest::default())), vec![]);
}

const Q: &str = "pub struct Q {\n  p: P,\n  n: U32,\n}\n";

/// `t.f` of `body`, `qs` a local of `[Q; 4]`.
fn qs(params: &str, body: &str) -> String {
    format!("{Q}pub fn f(q0: [Q; 4], i: U32, j: U32{params}) -> U32 {{\n  var qs = q0\n{body}\n  qs[0].n\n}}\n")
}

#[test]
fn an_assignment_counts_the_elements_made_apart_of_its_value() {
    // The (c) of an assignment: `mkp(a)`, made apart, and the check of
    // `qs[i]`; it is taken alone, and the literal is assigned as it is.
    let core = written(
        &qs(", a: U32", "  qs[i] = Q { p: mkp(a), n: 1 }"),
        &["let __t: t.P = t.mkp(a)", "qs[i] = t.Q { p: __t, n: 1:U32 }"],
    );
    assert!(!core.contains("let __t: t.Q"), "{core}");
    // The place of no effect: nothing taken.
    let core = written(
        &qs(", a: U32", "  qs[i % 4] = Q { p: mkp(a), n: 1 }"),
        &["qs[known (i % 4:U32)] = t.Q { p: t.mkp(a), n: 1:U32 }"],
    );
    assert!(!core.contains("let __t"), "{core}");
}

#[test]
fn a_place_that_puts_statements_out_takes_a_value_that_writes() {
    // (w), q2: the value goes before the statements of its place.
    let body = "  var ys = xs\n  ys[({\n    let z = i\n    z\n  })] = bump(inout k)\n  ys[0]";
    written(&fk(body), &["let __t: U32 = t.bump(inout k)", "let z: U32 = i", "ys[z] = __t"]);
}

#[test]
fn a_form_at_the_value_reads_what_its_arms_read() {
    // The reads of a form at the root of the value, counted at its head:
    // its arm reads `a` before the place writes it.
    let body =
        "  var ys = xs\n  var a: U32 = 1\n  ys[({\n    a = 5\n    0\n  })] = if c { a } else { 0 }\n  ys[0] +% a";
    // The index of the block is proved in range (W8-19): `known`.
    written(&f(body), &["let __t: U32 = if c {\n    a\n", "a = 5:U32", "ys[known 0:U32] = __t"]);
}

#[test]
fn a_literal_at_a_destination_takes_its_elements_alone() {
    // q1: its elements taken, the literal as it is, a nested one too: no
    // temporary of an aggregate.
    let core = written(
        &f("  let t = (P { a: xs[i], b: 1 }, xs[j])\n  t.1"),
        &["let __t: U32 = xs[i]", "let t: (t.P, U32) = (t.P { a: __t, b: 1:U32 }, xs[j])"],
    );
    assert_eq!(core.matches("let __t").count(), 1, "{core}");
    let core = written(
        &f("  let w = W { a: xs[i], q: P { a: xs[j], b: 1 } }\n  w.a"),
        &["let __t: U32 = xs[i]", "let w: t.W = t.W { a: __t, q: t.P { a: xs[j], b: 1:U32 } }"],
    );
    assert_eq!(core.matches("let __t").count(), 1, "{core}");
    // Nested, by (a') and the closure (memo 2.3).
    let parts =
        ["let __t: t.P = t.mkp(i)", "let __t: U32 = xs[j]", "let t: ((t.P, U32), t.P) = ((__t, __t), t.mkp(j))"];
    written(&f("  let t = ((mkp(i), xs[j]), mkp(j))\n  t.1.a"), &parts);
    // A literal at an argument: to a `let`, whole (q3).
    let parts = ["let __t: t.P = t.P { a: xs[i], b: j }", "let __t: U32 = t.bump(inout k)", "t.first(__t, __t)"];
    written(&fk("  first(P { a: xs[i], b: j }, bump(inout k))"), &parts);
}

#[test]
fn dest_takes_a_literal_whose_part_reads_its_place() {
    // (DST), the `g1` of review B-M2: the part named `qs[j].p` reads the
    // place assigned still, so the literal goes to a `let` whole.
    let parts =
        ["alias __r: t.P = qs[j].0", "let __t: U32 = t.one(i)", "let __t: t.Q = t.Q { p: __r, n: __t }", "qs[i] = __t"];
    written(&qs("", "  qs[i] = Q { p: qs[j].p, n: one(i) }"), &parts);
    // Of a part that reads no more what it read once taken, or of no read of it: assigned as it is.
    let core = written(
        &qs("", "  qs[i] = Q { p: mkp(qs[j].n), n: 1 }"),
        &["let __t: U32 = qs[j].1", "let __t: t.P = t.mkp(__t)", "qs[i] = t.Q { p: __t, n: 1:U32 }"],
    );
    assert!(!core.contains("let __t: t.Q"), "{core}");
    written(
        &qs(", p: P", "  qs[i] = Q { p: p, n: one(i) }"),
        &["let __t: U32 = t.one(i)", "qs[i] = t.Q { p: p, n: __t }"],
    );
}

#[test]
fn a_view_taken_is_held() {
    // q4: an `inout` of no place, of a type of views, to a `let` that views
    // `ys`, once: the later child that writes `n` takes it no more.
    let zz = "fn zz(inout s: Span[U32], a: U32, b: U32) -> U32 {\n  b\n}\n";
    let body = "  var ys = xs\n  var k = i\n  var n = j\n  zz(inout ys.slice(0, n), bump(inout k), bump(inout n))";
    let core = written(
        &format!("{zz}{}", f(body)),
        &[
            "let __t: Span[U32] = slice(span(ys), 0:U32, n)",
            "t.bump(inout k)",
            "t.bump(inout n)",
            "t.zz(inout __t, __t, __t)",
        ],
    );
    assert_eq!(core.matches("Span[U32] =").count(), 1, "{core}");
    // Taken by (c), its check before that of `xs[i]`.
    let parts = ["let __t: Span[U32] = slice(span(ys), 0:U32, j)", "let __t: U32 = xs[i]", "t.zs(inout __t, __t)"];
    written(&ps("  var ys = xs\n  zs(inout ys.slice(0, j), xs[i]) +% ys[0]"), &parts);
}

/// `t.f` of `body` after [`HEAD`], its Core before the normalization, and
/// the definition of `t.f` changed by `change`: why the new one gives none.
fn halts(body: &str, change: impl FnOnce(&mut FnDef)) -> Halt {
    let src = format!("{HEAD}{body}");
    let mut m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    m.writes = crate::writes::module(&m);
    let g = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
    let mut def = m.fns[g].clone();
    change(&mut def);
    super::normalized_body(&m, &def).expect_err("no body")
}

/// Whether `h` is an internal error of `what`.
fn internal(h: &Halt, what: &str) -> bool {
    h.what == what
}

/// A body whose `put(inout k, …)` [`no_place`] makes of no place.
const NO_PLACE: &str = "pub fn f(xs: [U32; 4], i: U32, j: U32, c: Bool, p: P) -> U32 {
  var k: U32 = 0
  var n = i
  put(inout k, bump(inout n)) +% (n +% 1)
}
";

/// `put(inout (n +% 1), bump(inout n))` of [`NO_PLACE`], an `inout` of no
/// place, which (b) takes.
fn no_place(def: &mut FnDef) {
    let Some(ExprKind::Binary { lhs, rhs, .. }) = def.body.as_mut().and_then(|b| b.value.as_mut()).map(|v| &mut v.kind)
    else {
        panic!("a binary: {:?}", def.body)
    };
    let ExprKind::Call { args, .. } = &mut lhs.kind else { panic!("a call: {lhs:?}") };
    args[0].expr = (**rhs).clone();
}

/// The three Cores the walk cannot hold, made by hand (memo 3.4).
#[test]
fn what_the_walk_cannot_hold_is_an_internal_error() {
    // A prefix of a place of no type: `grid` made a `U32`.
    let body =
        "pub fn f(g: [[U32; 4]; 4], i: U32, z: U32) -> U32 {\n  var grid = g\n  grid[i][1 / z] = 3\n  grid[0][0]\n}\n";
    let h = halts(body, |def| {
        let l = def.locals.iter_mut().find(|l| l.name == "grid").expect("grid");
        l.ty = Types::U32;
    });
    assert!(internal(&h, "a prefix of a place of no type named"), "{h:?}");
    // An `inout` of no place: `put(inout (n +% 1), bump(inout n))`, taken by (b).
    let h = halts(NO_PLACE, no_place);
    assert!(internal(&h, "an `inout` of no place nor view taken"), "{h:?}");
    // A block not flattened at a child: of a node walked alone, as `Walk::expr` flattens first.
    let src = format!("{HEAD}{}", f("  0"));
    let m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    let g = m.fns.iter().find(|f| f.name == "t.f").expect("t.f");
    let mut w = Walk::new(&m, g, crate::alias::with_views(g, &m.tys, &|t| m.facts(t).views));
    let span = onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0);
    let value = Expr::new(Types::U32, span, ExprKind::Lit(Lit::Unit));
    let mut x = Expr::new(Types::U32, span, ExprKind::Block(Block { stmts: Vec::new(), value: Some(Box::new(value)) }));
    let h = w.node(&mut x, Role::Read, false, false).err().expect("no node");
    assert!(internal(&h, "a block not flattened at a child"), "{h:?}");
}

#[test]
fn a_child_neither_live_nor_read_meets_no_term() {
    // The walk of `Walk::before` ends past the last `live` earlier child
    // where (b) holds of none (C3a1b から (7)): of an earlier child of no
    // effect, no element made apart and no write, whose reads no statement
    // put out writes, no term holds, (b') too, whatever the child is.
    let read = |w: &mut Walk<'_>| {
        w.reads.push((None, true));
        w.reads.len() - 1..w.reads.len()
    };
    for (put, eff, own, reads) in (0..16).map(|n| (n & 1 > 0, n & 2 > 0, n & 4 > 0, n & 8 > 0)) {
        let taken = rule(put, 0, |w| {
            let live = wrote(w);
            let idle = Rest { reads: read(w), ..Rest::default() };
            let reads = if reads { read(w) } else { 0..0 };
            (vec![Rest { eff: true, ..live }, idle], Rest { eff, own, reads, ..Rest::default() })
        });
        assert!(taken.iter().all(|t| t.0 != 1), "{put} {eff} {own} {reads}: {taken:?}");
    }
    // Of the same child of effects, (c) holds: it is looked at.
    let taken = rule(false, 0, |w| {
        let idle = Rest { eff: true, reads: read(w), ..Rest::default() };
        (vec![wrote(w), idle], Rest { eff: true, ..Rest::default() })
    });
    assert_eq!(taken.first(), Some(&(1, Term::Count)), "{taken:?}");
}

#[test]
fn parts_moved_up_are_folded_again() {
    // C3a2/b M-1: the parts of a literal, folded in its own node, are
    // folded again in the node they move up to: one taken there before
    // (by a term but (b)) takes its reads from no fold of it, and one left
    // is found by its root once a child writes it.
    let src = format!("{HEAD}{}", f("  0"));
    let m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    let g = m.fns.iter().find(|f| f.name == "t.f").expect("t.f");
    let mut w = Walk::new(&m, g, crate::alias::with_views(g, &m.tys, &|t| m.facts(t).views));
    let span = onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0);
    let mut xs = vec![Expr::new(Types::UNIT, span, ExprKind::Lit(Lit::Unit)); 2];
    let path = |l| Some(crate::paths::Path { root: LocalId(l), steps: Vec::new() });
    w.reads.extend([(path(1), true), (path(1), true)]);
    let (mut inner, mut outer) = (Pending::default(), Pending::default());
    for (k, x) in xs.iter_mut().enumerate() {
        let rest = Rest { reads: k..k + 1, ..Rest::default() };
        inner.push(Left::One(Slot::Expr(x)), (Role::Read, true), rest, &w.seen);
    }
    // Folded in the literal: a child writes `j`, which neither reads.
    let at = w.mark();
    w.seen.write(path(2));
    assert_eq!(w.before(&mut inner, at, &Rest::default(), true), vec![]);
    outer.push(Left::Parts(inner), (Role::Read, true), Rest::default(), &w.seen);
    let at = w.mark();
    w.settle(&mut outer, &[(0, Term::Count, false)], at).expect("taken");
    // A child writes `i`, which the part left reads.
    let at = w.mark();
    w.seen.write(path(1));
    // The part taken stays where it was (its number does not move).
    assert_eq!(w.before(&mut outer, at, &Rest::default(), true), vec![(1, Term::Reads, false)]);
}

#[test]
fn a_value_a_panic_shows_is_taken_before_a_write_of_what_it_reads() {
    // W8-03 C4d: (b) is of every read, of a value a panic shows too, which
    // (c) does not count (memo 2.1): a child writes the place it reads.
    let src = format!("{HEAD}{}", f("  0"));
    let m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    let g = m.fns.iter().find(|f| f.name == "t.f").expect("t.f");
    let mut w = Walk::new(&m, g, crate::alias::with_views(g, &m.tys, &|t| m.facts(t).views));
    let span = onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0);
    let mut x = Expr::new(Types::UNIT, span, ExprKind::Lit(Lit::Unit));
    let path = Some(crate::paths::Path { root: LocalId(1), steps: Vec::new() });
    w.reads.push((path.clone(), true));
    let (mut pending, shown) = (Pending::default(), Rest { reads: 0..1, ..Rest::default() });
    pending.push(Left::One(Slot::Expr(&mut x)), (Role::Read, false), shown, &w.seen);
    let at = w.mark();
    w.seen.write(path);
    assert_eq!(w.before(&mut pending, at, &Rest::default(), true), vec![(0, Term::Reads, false)]);
}

/// A function `flip` that writes `k` and gives a `Bool`, and one `pick`
/// of a `U32` and a `Bool`, before `body`.
fn fl(body: &str) -> String {
    let flip = "fn flip(inout k: U32) -> Bool {\n  k = k + 1\n  k > 1\n}\n";
    format!("{flip}fn pick(a: U32, b: Bool) -> U32 {{\n  if b {{ a }} else {{ 0 }}\n}}\n{body}")
}

#[test]
fn a_right_operand_that_puts_statements_out_is_an_arm() {
    // R4: `a && b` is `if a { arm; b } else { false }`.
    let parts =
        ["let b: Bool = if c {\n    let __t: U32 = t.bump(inout k)\n    (__t > 0:U32)\n  } else {\n    false\n  }"];
    written(&fk("  let b = c && bump(inout k) > 0\n  if b { k } else { 0 }"), &parts);
    // `a || b` is `if a { true } else { arm; b }`.
    let parts =
        ["let b: Bool = if c {\n    true\n  } else {\n    let __t: U32 = t.bump(inout k)\n    (__t > 0:U32)\n  }"];
    written(&fk("  let b = c || bump(inout k) > 0\n  if b { k } else { 0 }"), &parts);
    // Two effects in the right operand: (c) in the arm (V-10).
    let parts = ["if c {\n    let __t: U32 = xs[i]\n    ((__t +% xs[j]) > 0:U32)\n  } else {\n    false"];
    written(&f("  let b = c && (xs[i] +% xs[j] > 0)\n  if b { 1 } else { 0 }"), &parts);
    // A block flattened in the arm, and its local closed there.
    let parts = ["if c {\n    true\n  } else {\n    let t: U32 = t.bump(inout k)\n    (t > 9:U32)"];
    written(&fk("  let b = c || ({\n    let t = bump(inout k)\n    t > 9\n  })\n  if b { 1 } else { 0 }"), &parts);
}

#[test]
fn a_right_operand_whose_root_is_a_form_or_writes_is_an_arm() {
    // Its root a form: no statement put out, the form in the arm.
    let parts = ["let b: Bool = if c {\n    if (j > 0:U32) {", "} else {\n    false\n  }"];
    written(&f("  let b = c && (if j > 0 { true } else { false })\n  if b { 1 } else { 0 }"), &parts);
    // Its root a node that writes.
    let parts = ["let b: Bool = if c {\n    t.flip(inout k)\n  } else {\n    false\n  }"];
    written(&fl(&fk("  let b = c && flip(inout k)\n  if b { k } else { 0 }")), &parts);
}

#[test]
fn a_right_operand_of_no_arm_stays_in_the_tree() {
    // Nothing put out, its root no form and no node that writes: the
    // `Logic` as it was, and (c) takes its left operand (D3).
    written(
        &f("  let b = xs[i] > 0 && xs[j] > 0\n  if b { 1 } else { 0 }"),
        &["let __t: Bool = (xs[i] > 0:U32)", "let b: Bool = (__t && (xs[j] > 0:U32))"],
    );
    let core =
        written(&f("  let b = c || xs[j] > 0\n  if b { 1 } else { 0 }"), &["let b: Bool = (c || (xs[j] > 0:U32))"]);
    assert!(!core.contains("__t"), "{core}");
}

#[test]
fn a_right_operand_at_the_root_of_an_arm_makes_its_own_arm() {
    // Nested at the right: the inner one at the root of the outer arm.
    let parts = [
        "if c {\n    if (j > 0:U32) {\n      let __t: U32 = t.bump(inout k)",
        "} else {\n      false\n    }\n  } else {\n    false",
    ];
    written(&fk("  let b = c && (j > 0 && bump(inout k) > 0)\n  if b { 1 } else { 0 }"), &parts);
    // Nested at the left: the inner one at a position of the tree goes out.
    let parts = ["let __t: Bool = if c {", "let b: Bool = (__t && (j > 0:U32))"];
    written(&fk("  let b = (c && bump(inout k) > 0) && j > 0\n  if b { 1 } else { 0 }"), &parts);
}

#[test]
fn a_right_operand_after_a_left_one_that_leaves_is_not_walked() {
    // `(return 1) && r`, made by hand: nothing follows the `return`, the
    // right operand neither (its arm would end the leave; of a root that
    // writes, the walk of it is no statement put out).
    for r in ["bump(inout k) > 0", "flip(inout k)"] {
        let src = format!("{HEAD}{}", fl(&fk(&format!("  let b = c && {r}\n  if b {{ k }} else {{ 0 }}"))));
        let mut m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
        m.writes = crate::writes::module(&m);
        let g = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
        let mut def = m.fns[g].clone();
        let StmtKind::Let(_, b) = &mut def.body.as_mut().expect("a body").stmts[1].kind else { panic!("{def:?}") };
        let ExprKind::Logic { lhs, .. } = &mut b.kind else { panic!("a logic: {b:?}") };
        let one = Expr::new(Types::U32, lhs.span, ExprKind::Lit(Lit::Int(1)));
        let ret = Stmt { span: lhs.span, kind: StmtKind::Return(Some(one)) };
        lhs.kind = ExprKind::Block(Block { stmts: vec![ret], value: None });
        let text = normalized(&mut m, g, &def);
        let body = text.split("fn t.f").nth(1).unwrap_or_default();
        assert!(body.contains("  return 1:U32\n}") && !body.contains("k)") && !body.contains("if"), "{text}");
    }
}

#[test]
fn a_logic_made_an_if_stands_as_an_if() {
    // At a position of a tree, read once it is walked: it goes out (V-09).
    written(&fl(&fk("  let t = (i, c && flip(inout k))\n  t.0")), &["let __t: Bool = if c {", "(i, __t)"]);
    written(&fl(&fk("  pick(i, c && bump(inout k) > 0)")), &["let __t: Bool = if c {", "t.pick(i, __t)"]);
    // At the condition of an `if`, its own tree, it goes out too.
    let parts = ["let __t: Bool = if c {", "let __t: U32 = if __t {", "t.two(i, __t)"];
    written(&fk("  two(i, if c && bump(inout k) > 0 { 1 } else { 0 })"), &parts);
}

#[test]
fn the_arm_of_a_logic_acts_and_writes_as_those_of_a_form() {
    // Its effect: (c) of the value with the check of the place.
    let parts = ["let __t: Bool = if c {", "bs[i] = __t"];
    written(&fk("  var bs = [false, false]\n  bs[i] = c && bump(inout k) > 0\n  if bs[0] { 1 } else { 0 }"), &parts);
    // What it writes, seen out of it: (b') of a place that reads it.
    let parts = ["let __t: Bool = if c {", "bs[", "(k % 2:U32)", "] = __t"];
    written(
        &fk("  var bs = [false, false]\n  bs[k % 2] = c && bump(inout k) > 0\n  if bs[0] { 1 } else { 0 }"),
        &parts,
    );
    // (b) of an earlier element that reads what it writes (L4).
    let parts = ["let __t: U32 = k", "let __t: Bool = if c {", "(__t, __t, k)"];
    written(&fk("  let t = (k, c && bump(inout k) > 0, k)\n  t.0"), &parts);
    // (a) of an earlier argument of effects, an effect left in its condition too (B-M1).
    let body = "pub fn f(xs: [U32; 4], j: U32, u: U32, v: U32) -> U32 {\n  var k: U32 = 0\n  pick(u / v, xs[j] > 0 && bump(inout k) > 0) +% k\n}\n";
    written(&fl(body), &["let __t: U32 = (u / v)", "let __t: Bool = if (xs[j] > 0:U32) {", "t.pick(__t, __t)"]);
}

#[test]
fn the_value_of_an_assignment_reads_what_its_right_operand_reads() {
    // Recounted at its head, of no form there (C3b, case A): the arm reads
    // `a` before the index writes it, so the value goes before (r4.onsa).
    let body = "  var bs = [false, false]\n  var a: U32 = 3\n  bs[({\n    a = 9\n    1\n  })] = c && ({\n    let t = a\n    t > 5\n  })\n  if bs[1] { 1 } else { 0 }";
    written(&f(body), &["let __t: Bool = if c {\n    let t: U32 = a", "a = 9:U32", "] = __t"]);
}

/// `t.f` of [`XS`], `body` in the body of a loop `while n < 3` (its
/// statements four spaces in), and what of its Core is in that loop.
fn in_loop(body: &str) -> String {
    let src = f(&format!("  var k: U32 = 0\n  var n: U32 = 0\n  while n < 3 {{\n    n = n + 1\n{body}\n  }}\n  k"));
    let core = next(&src);
    let at = core.find("    n = (n + 1:U32)\n").unwrap_or_else(|| panic!("no loop in:\n{core}"));
    core[at..].to_string()
}

#[test]
fn a_head_that_puts_statements_out_is_a_while_true() {
    // `while c { b }` is `while true { head; if !c' { break }; b }`.
    let core = in_loop("    while bump(inout k) < 3 {\n      k = k +% 1\n    }");
    let w = "    while true {\n      let __t: U32 = t.bump(inout k)\n      if (!(__t < 3:U32)) {\n        break\n      }\n      k = (k +% 1:U32)\n    }\n  }";
    assert!(core.contains(w), "{core}");
    // Of no statement put out, the `while` as it was.
    let core = in_loop("    while k < 3 {\n      k = k + 1\n    }");
    assert!(core.contains("    while (k < 3:U32) {\n      k = (k + 1:U32)\n    }") && !core.contains("true"), "{core}");
    // (c) alone puts statements out of a head (V-10).
    let core = in_loop("    while xs[i] > 0 && xs[j] > 0 {\n      k = k + 1\n    }");
    assert!(
        core.contains("while true {\n      let __t: Bool = (xs[i] > 0:U32)\n      if (!(__t && (xs[j] > 0:U32))) {"),
        "{core}"
    );
}

#[test]
fn a_jump_in_a_head_is_of_the_loop_around_it() {
    // In a block flattened and the arm of an `if` there: past the
    // `while true` of the head too.
    let core = in_loop(
        "    while ({\n      if c {\n        break\n      }\n      bump(inout k) < 3\n    }) {\n      if c {\n        break\n      }\n    }",
    );
    let w = "    while true {\n      if c {\n        break 1\n      }\n      let __t: U32 = t.bump(inout k)\n      if (!(__t < 3:U32)) {\n        break\n      }\n      if c {\n        break\n      }\n    }\n  }";
    // The `break` of the body is of the `while true`.
    assert!(core.contains(w), "{core}");
    // In the arm of a `Logic` made an `if` (R4), a `continue`.
    let core = in_loop(
        "    while k < 3 && ({\n      if c {\n        continue\n      }\n      bump(inout k) > 0\n    }) {\n      k = k + 1\n    }",
    );
    let parts = [
        "    while true {\n      let __t: Bool = if (k < 3:U32) {\n        if c {\n          continue 1\n        }",
        "if (!__t) {\n        break\n      }\n      k = (k + 1:U32)\n    }\n  }",
    ];
    assert!(parts.iter().all(|p| core.contains(p)), "{core}");
    // A `continue` of the body goes back to the head of the `while true`.
    let core = in_loop("    while bump(inout k) < 3 {\n      if c {\n        continue\n      }\n    }");
    assert!(
        core.contains("        break\n      }\n      if c {\n        continue\n      }\n    }\n  }")
            && !core.contains("continue 1"),
        "{core}"
    );
}

#[test]
fn a_jump_in_a_head_in_a_head_is_past_both() {
    let core = in_loop(
        "    while ({\n      while ({\n        if c {\n          break\n        }\n        false\n      }) {}\n      false\n    }) {}",
    );
    let w = "    while true {\n      while true {\n        if c {\n          break 2\n        }\n        if (!false) {\n          break\n        }\n      }\n      if (!false) {\n        break\n      }\n    }\n  }";
    assert!(core.contains(w), "{core}");
}

/// A head shut no longer counts: the jump of the head after it is past
/// that head alone.
#[test]
fn a_head_after_a_head_counts_itself_alone() {
    let head = "    while ({\n      if c {\n        break\n      }\n      bump(inout k) < 3\n    }) {}";
    let core = in_loop(&format!("{head}\n{head}"));
    assert_eq!((core.matches("break 1\n").count(), core.matches("break 2\n").count()), (2, 0), "{core}");
}

/// Two `break`s and two `continue`s in one head: each past it, no local made.
#[test]
fn the_jumps_of_one_head_are_each_past_it() {
    let head = "    while ({\n      if c {\n        break\n      }\n      if j > 0 {\n        break\n      }\n      if i > 0 {\n        continue\n      }\n      if j > 1 {\n        continue\n      }\n      bump(inout k) < 3\n    }) {}";
    let core = in_loop(head);
    assert_eq!((core.matches("break 1\n").count(), core.matches("continue 1\n").count()), (2, 2), "{core}");
    let src = format!(
        "{HEAD}{}",
        f(&format!("  var k: U32 = 0\n  var n: U32 = 0\n  while n < 3 {{\n    n = n + 1\n{head}\n  }}\n  k"))
    );
    let m = core_opts(&src, LowerOptions::default());
    let g = m.fns.iter().find(|f| f.name == "t.f").expect("t.f");
    assert!(g.locals.iter().all(|l| l.name != "__break" && l.name != "__continue"), "{:?}", g.locals);
}

#[test]
fn a_jump_in_an_end_of_a_for_in_a_head_is_past_the_head() {
    // §7: the ends of a range are out of its body; its body's `break` is its own.
    let core = in_loop(
        "    while ({\n      for _ in ({\n        if c {\n          break\n        }\n        0\n      }) ..< 2 {\n        if c {\n          break\n        }\n      }\n      false\n    }) {}",
    );
    let w = "    while true {\n      if c {\n        break 1\n      }\n      for _ in 0:I32..2:I32 {\n        if c {\n          break\n        }\n      }";
    assert!(core.contains(w), "{core}");
}

/// A head that always leaves, made by hand (sema rejects the source,
/// E0503): the loop is kept, of the head alone; its body is dropped.
#[test]
fn a_head_that_leaves_keeps_the_loop_and_drops_the_body() {
    let src = format!(
        "{HEAD}{}",
        f(
            "  var k: U32 = 0\n  var n: U32 = 0\n  while n < 3 {\n    n = n + 1\n    while bump(inout k) < 3 {\n      k = 7\n    }\n  }\n  k"
        )
    );
    for (leave, w) in [
        ("return", "    while true {\n      t.bump(inout k)\n      return i\n    }\n  }"),
        ("break", "    while true {\n      t.bump(inout k)\n      break 1\n    }\n  }"),
    ] {
        let mut m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
        m.writes = crate::writes::module(&m);
        let g = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
        let mut def = m.fns[g].clone();
        let (param, body) = (def.params[1].local, def.body.as_mut().expect("a body"));
        let StmtKind::While(_, outer) = &mut body.stmts[2].kind else { panic!("a while: {:?}", body.stmts[2]) };
        let StmtKind::While(cond, _) = &mut outer.stmts[1].kind else { panic!("a while: {:?}", outer.stmts[1]) };
        let ExprKind::Cmp { lhs, .. } = &mut cond.kind else { panic!("a comparison: {cond:?}") };
        // `while ({ bump(inout k); <leave> }) < 3 { k = 7 }`.
        let (ty, span) = (lhs.ty, lhs.span);
        let kind = match leave {
            "return" => StmtKind::Return(Some(Expr::new(Types::U32, span, ExprKind::Local(param)))),
            _ => StmtKind::Break(0),
        };
        let call = Stmt { span, kind: StmtKind::Expr((**lhs).clone()) };
        lhs.kind = ExprKind::Block(Block { stmts: vec![call, Stmt { span, kind }], value: None });
        lhs.ty = ty;
        let text = normalized(&mut m, g, &def);
        assert!(text.contains(&format!("    n = (n + 1:U32)\n{w}")), "{text}");
        assert!(!text.contains("k = 7") && !text.contains("if (!"), "{text}");
    }
}

/// The internal error of the walk stops `lower::finish` (`LowerFailure::Order`,
/// which the driver makes an internal error of the order): the function is
/// not normalized as by default (C3a2 から (2)).
#[test]
fn an_internal_error_of_the_walk_stops_the_lowering() {
    let src = format!("{HEAD}{NO_PLACE}");
    let mut m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    let g = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
    no_place(&mut m.fns[g]);
    let opts = LowerOptions::default();
    match crate::lower::finish(m, &opts).err() {
        Some(crate::LowerFailure::Order { message, .. }) => {
            assert_eq!(message, "the normal form of the order: an `inout` of no place nor view taken")
        }
        Some(e) => panic!("{}", super::failure_text(&onsa_diag::SourceMap::default(), &e)),
        None => panic!("lowered"),
    }
}

// ---------------------------------------------------------------- depth (memo 5.2)

/// The source of the three deep forms: the call `bump(inout k)` and the
/// comparisons a `Logic` and a `while` nest.
const DEEP: &str = "pub fn f(c: Bool) -> U32 {
  var k: U32 = 0
  let b = c && bump(inout k) > 0
  while bump(inout k) < 3 {
  }
  (bump(inout k) +% bump(inout k)) +% (if b { 1 } else { 0 })
}
";

/// `t.f` of [`DEEP`] lowered without the normalization, its body one of
/// the three forms `n` levels deep (memo 5.2): `kind` 0, right-nested
/// `bump(inout k) +% (…)`, each level taking its left operand out; 1, the
/// right operand of `c && (c && (… bump(inout k) > 0))`, each an arm; 2,
/// `while ({ while (…) {}; false }) {}`, each a head that puts statements out.
fn deep(kind: usize, n: usize) -> (Module, FnDef) {
    let mut m = core_opts(&format!("{HEAD}{DEEP}"), LowerOptions { skip_normalize: true, ..Default::default() });
    m.writes = crate::writes::module(&m);
    let g = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
    let mut def = m.fns[g].clone();
    let body = def.body.as_mut().expect("a body");
    let (StmtKind::Let(_, logic), StmtKind::While(..)) = (&body.stmts[1].kind, &body.stmts[2].kind) else {
        panic!("a let and a while: {body:?}")
    };
    let (logic, looped) = (logic.clone(), body.stmts[2].clone());
    let value = body.value.as_mut().expect("a value");
    let ExprKind::Binary { lhs: sum, .. } = &value.kind else { panic!("a sum: {value:?}") };
    let ExprKind::Binary { lhs: call, .. } = &sum.kind else { panic!("a sum of calls: {sum:?}") };
    let (call, sum) = ((**call).clone(), (**sum).clone());
    match kind {
        0 => {
            let mut e = call.clone();
            for _ in 0..n {
                let mut level = sum.clone();
                let ExprKind::Binary { rhs, .. } = &mut level.kind else { unreachable!() };
                **rhs = e;
                e = level;
            }
            **value = e;
        }
        1 => {
            let mut e = logic.clone();
            for _ in 0..n {
                let mut level = logic.clone();
                let ExprKind::Logic { rhs, .. } = &mut level.kind else { unreachable!() };
                **rhs = e;
                e = level;
            }
            body.stmts[1] = Stmt {
                span: logic.span,
                kind: StmtKind::Let(
                    match &body.stmts[1].kind {
                        StmtKind::Let(l, _) => *l,
                        _ => unreachable!(),
                    },
                    e,
                ),
            };
        }
        _ => {
            let mut s = looped.clone();
            for _ in 0..n {
                let span = s.span;
                let no = Expr::new(Types::BOOL, span, ExprKind::Lit(Lit::Bool(false)));
                let head =
                    Expr::new(Types::BOOL, span, ExprKind::Block(Block { stmts: vec![s], value: Some(Box::new(no)) }));
                s = Stmt { span, kind: StmtKind::While(head, Block::default()) };
            }
            body.stmts[2] = s;
        }
    }
    (m, def)
}

/// The walk recurses on the structure of the Core, bounded by V-22
/// (`CORE_DEPTH_LIMIT`, 4224 nodes): each of the three forms of [`deep`]
/// a few nodes under the limit is written with a stack of 24 K a node left.
/// Measured on aarch64-apple-darwin in a debug build (2026-11-30, the lowest
/// local of `Walk::expr` at 100, 200 and 400 levels): a level of `+%` takes
/// 11.3 K, of `&&` 11.4 K, of a head (three nodes) 14.3 K; twice the most
/// of a node.
#[test]
fn the_walk_holds_a_core_at_the_limit_of_depth() {
    let run = || {
        let limit = crate::CORE_DEPTH_LIMIT as usize;
        for (kind, n) in [(0, limit - 5), (1, limit - 6), (2, (limit - 5) / 3)] {
            let (mut m, def) = deep(kind, n);
            let g = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
            m.fns[g] = def.clone();
            let depth = crate::verify::depth::deepest(&m);
            assert!((limit as u32 - 10..=crate::CORE_DEPTH_LIMIT).contains(&depth), "{kind}: {depth}");
            let out = onsa_diag::stack::with_stack_left(limit * (24 << 10), || super::normalized_body(&m, &def));
            let (body, _) = out.unwrap_or_else(|h| panic!("{kind}: {h}"));
            let body = body.expect("a body");
            // Of the sum, `k`, `b` and each of its `n + 1` calls taken out; of a head, the loop kept.
            let lets = body.stmts.iter().filter(|s| matches!(s.kind, StmtKind::Let(..))).count();
            match kind {
                0 => assert_eq!(lets, n + 3, "{kind}"),
                1 => assert!(
                    matches!(&body.stmts[1].kind, StmtKind::Let(_, e) if matches!(e.kind, ExprKind::IfExpr { .. }))
                ),
                _ => assert!(
                    matches!(&body.stmts[2].kind, StmtKind::While(c, _) if matches!(c.kind, ExprKind::Lit(Lit::Bool(true))))
                ),
            }
        }
    };
    onsa_diag::stack::spawn("depth", run).expect("a thread").join().expect("joined");
}

/// A block flattened by the normalization to a comparison of a local with
/// itself (R-540) folds after it, on both ways: the Core holds the constant,
/// verified in the normal form (V-09) by the lowering, and the call stays.
#[test]
fn a_self_comparison_the_normalization_leaves_folds() {
    let body = fk("  let b = ({\n    let _ = bump(inout k)\n    i\n  }) < i\n  if b { k } else { j }");
    let default = core_opts(&format!("{HEAD}{body}"), LowerOptions::default());
    for core in [next(&body), plain(&dump_item(&default, "t.f"))] {
        assert!(core.contains("bump(inout k)") && !core.contains("i < i"), "{core}");
        assert!(core.contains("let b: Bool = false"), "{core}");
    }
}

/// W8-03 C4b: a write takes, by place, the reads it meets alone: of a
/// field of a field, a write of another field, or of another field of the
/// root, meets none; one of the field whole meets a read of a field of it,
/// and one of a field a read of the field whole. A read let go (the index
/// of a place named, which it reads no more) takes nothing when it is met.
#[test]
fn a_write_takes_by_place_the_reads_it_meets() {
    let g = |body: &str| format!("pub fn f(w0: W, r: P, k0: U32) -> U32 {{\n  var w = w0\n{body}\n}}\n");
    let none = |body: &str, parts: &[&str]| {
        let core = written(&g(body), parts);
        assert!(!core.contains("__t"), "{core}");
    };
    none("  let xs = [w.q.a, {\n    w.q.b = 1\n    k0\n  }]\n  xs[0] +% w.q.b", &["w.1.1 = 1:U32", "[w.1.0, k0]"]);
    none("  let xs = [w.a, {\n    w.q.a = 1\n    k0\n  }]\n  xs[0] +% w.q.a", &["w.1.0 = 1:U32", "[w.0, k0]"]);
    let parts = ["let __t: U32 = w.1.0", "w.1 = r", "[__t, k0]"];
    written(&g("  let xs = [w.q.a, {\n    w.q = r\n    k0\n  }]\n  xs[0] +% w.q.b"), &parts);
    let parts = ["let __t: t.P = w.1", "w.1.0 = 1:U32", "[__t, r]"];
    written(&g("  let xs = [w.q, {\n    w.q.a = 1\n    r\n  }]\n  xs[0].a +% w.q.b"), &parts);
    let body = "pub fn f(g0: [P; 4], p: P, i: U32) -> U32 {\n  var k = i\n  let xs = [g0[k], mkp(i), {\n    k = 1\n    p\n  }]\n  xs[0].a +% k\n}\n";
    let core = written(body, &["alias __r: t.P = g0[k]", "let __t: t.P = t.mkp(i)", "k = 1:U32", "[__r, __t, p]"]);
    assert_eq!(core.matches("__r").count(), 2, "{core}");
}

/// The index of the reads by place (`order::Index`) on a lattice of paths
/// (two roots, steps of two fields and an index, up to three, and of no
/// known place): after each write, and a second one, it takes out the
/// reads left that `paths::meets` says the write meets, and no other; the
/// reads taken out put in again are taken out again. W8-04 U1: of steps
/// of payloads too (two fields of one variant, another variant, an index),
/// up to two. W8-05 U2: of all the kinds mixed, which no typed place does.
#[test]
fn the_index_takes_out_what_a_write_meets() {
    use crate::paths::Step;
    takes_out_what_a_write_meets(&[Step::Field(0), Step::Field(1), Step::Index], 3);
    takes_out_what_a_write_meets(&[Step::Payload(0, 0), Step::Payload(0, 1), Step::Payload(1, 0), Step::Index], 2);
    takes_out_what_a_write_meets(&[Step::Field(0), Step::Index, Step::Payload(0, 0), Step::Payload(0, 1)], 2);
}

/// W8-05 U2: a write goes down to the children its step does not part
/// (`paths::meet`), and on with its next step, of every pair of steps: of
/// reads of a step and then a field, it takes out those of a step not
/// apart and of its own next field.
#[test]
fn the_index_goes_down_by_the_relation_of_steps() {
    use crate::order::index::Index;
    use crate::paths::{Path, Step, meet};
    use onsa_sema::overlap::Meet;
    let steps =
        [Step::Field(0), Step::Field(1), Step::Index, Step::Payload(0, 0), Step::Payload(0, 1), Step::Payload(1, 0)];
    let path = |s: &[Step]| Path { root: LocalId(0), steps: s.to_vec() };
    let reads: Vec<Path> =
        steps.iter().flat_map(|&t| [path(&[t]), path(&[t, Step::Field(0)]), path(&[t, Step::Field(1)])]).collect();
    for s in steps {
        let mut x = Index::default();
        (0..).zip(&reads).for_each(|(k, p)| x.insert(Some(p), (0, k)));
        let mut out = Vec::new();
        x.met(Some(&path(&[s, Step::Field(0)])), &mut out);
        let mut got: Vec<usize> = out.into_iter().map(|e| e.1 as usize).collect();
        got.sort_unstable();
        let want: Vec<usize> = (0..reads.len())
            .filter(|&k| meet(s, reads[k].steps[0]) != Meet::Apart && reads[k].steps.get(1) != Some(&Step::Field(1)))
            .collect();
        assert_eq!(got, want, "{s:?}");
    }
}

/// [`the_index_takes_out_what_a_write_meets`] of the paths of two roots and
/// up to `depth` of `steps`.
fn takes_out_what_a_write_meets(steps: &[crate::paths::Step], depth: usize) {
    use crate::order::index::Index;
    use crate::paths::{Path, Step, meets};
    let mut all = vec![None];
    for root in 0..2 {
        let mut level = vec![Vec::new()];
        for _ in 0..=depth {
            all.extend(level.iter().map(|s: &Vec<Step>| Some(Path { root: LocalId(root), steps: s.clone() })));
            level = level.iter().flat_map(|s| steps.iter().map(|&t| [s.clone(), vec![t]].concat())).collect();
        }
    }
    let n = all.len();
    let full = || {
        let mut x = Index::default();
        all.iter().enumerate().for_each(|(k, p)| x.insert(p.as_ref(), (0, k as u32)));
        x
    };
    let met = |x: &mut Index, w: &Option<Path>| {
        let mut out = Vec::new();
        x.met(w.as_ref(), &mut out);
        let mut out: Vec<usize> = out.into_iter().map(|e| e.1 as usize).collect();
        out.sort_unstable();
        out
    };
    let should = |left: &[bool], w: &Option<Path>| {
        (0..all.len()).filter(|&k| left[k] && meets(all[k].as_ref(), w.as_ref())).collect::<Vec<_>>()
    };
    for w in &all {
        let mut x = full();
        let first = met(&mut x, w);
        assert_eq!(first, should(&vec![true; n], w), "{w:?}");
        first.iter().for_each(|&k| x.insert(all[k].as_ref(), (0, k as u32)));
        assert_eq!(met(&mut x, w), first, "{w:?} again");
        let mut left = vec![true; n];
        first.iter().for_each(|&k| left[k] = false);
        for v in &all {
            let mut y = full();
            met(&mut y, w);
            assert_eq!(met(&mut y, v), should(&left, v), "{w:?} then {v:?}");
        }
    }
}

/// The normalization is linear in the size of a wide literal (W8-03 C4b):
/// of seven forms whose earlier children a write meets or not, each of `n`
/// and of `4n` elements (`n` 500, of the last two 4000),
/// `order::normalize` alone ([`linear`]): a read of a field the writes
/// keep, reads of locals each written after, a read of a field of a field,
/// many reads of the index
/// of a place after a value of many writes (b'), many parameters, many
/// elements made apart before a block of many writes of its own local
/// (C4b2: no scan of the writes for each child taken), pairs of an
/// element made apart and a block that writes after reads of a local (the
/// M19 of the review of C4b: the children taken leave `Pending::live`), and
/// a literal borrowed by a call, which goes to a `let` once walked (N6).
#[test]
fn the_normalization_is_linear_in_a_wide_literal() {
    let list = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    let block = |w: &str, v: &str| format!("{{\n    {w}\n    {v}\n  }}");
    let forms: [(&str, &dyn Fn(usize) -> String); 8] = [
        ("onefield", &|n| {
            let items = list(n, &|i| match i {
                0 => "p.a".into(),
                _ if i % 2 == 1 => "b".into(),
                _ => block("p.b = 1", "b"),
            });
            format!("pub fn f(b: U32, p0: P) -> U32 {{\n  var p = p0\n  let t = [{items}]\n  t[0]\n}}\n")
        }),
        ("distinct", &|n| {
            let vars: String = (0..n / 2).map(|i| format!("  var v{i} = b\n")).collect();
            let items =
                list(n, &|i| if i < n / 2 { format!("v{i}") } else { block(&format!("v{} = 1", i - n / 2), "b") });
            format!("pub fn f(b: U32) -> U32 {{\n{vars}  let t = [{items}]\n  t[0]\n}}\n")
        }),
        ("deepfield", &|n| {
            let items = list(n, &|i| if i % 2 == 0 { "w.q.a".into() } else { block("w.q.b = 1", "b") });
            format!("pub fn f(b: U32, w0: W) -> U32 {{\n  var w = w0\n  let t = [{items}]\n  t[0]\n}}\n")
        }),
        ("readafter", &|n| {
            let vars: String = (0..n / 2).map(|i| format!("  var v{i} = b\n  var w{i} = b\n")).collect();
            let (reads, writes) = (list(n / 2, &|i| format!("v{i}")), list(n / 2, &|i| format!("w{i} = 1")));
            // The writes read in a wide literal after, not a chain of `+%` (the limit of depth, §2.5).
            let (writes, zs) = (writes.replace(", ", "\n    "), list(n / 2, &|i| format!("w{i}")));
            let h = format!("fn h(a: [U32; {}]) -> U32 {{\n  a[0] % 4\n}}\n", n / 2);
            let at = format!("  ys[h([{reads}]) % 4] = if c {{\n    {writes}\n    7\n  }} else {{\n    8\n  }}\n");
            let end = format!("  let us = [{zs}]\n  ys[0] +% us[0]\n");
            format!("{h}pub fn f(b: U32, c: Bool, xs: [U32; 4]) -> U32 {{\n{vars}  var ys = xs\n{at}{end}}}\n")
        }),
        ("params", &|n| {
            let (params, items) = (list(n, &|i| format!("p{i}: U32")), list(n, &|i| format!("p{i}")));
            format!("pub fn f({params}) -> U32 {{\n  let t = [{items}]\n  t[0]\n}}\n")
        }),
        ("innerout", &|n| {
            let writes = "\n    a = a +% 1".repeat(n / 2);
            let last = block(&format!("var a = c{writes}\n    v = 1"), "mkp(a +% v)");
            let items = list(n / 2, &|_| "mkp(1)".into());
            format!("pub fn f(c: U32) -> U32 {{\n  var v = c\n  let t = [{items}, {last}]\n  t[0].a\n}}\n")
        }),
        ("pairs", &|n| {
            let reads = list(n / 2, &|_| "v +% 0".into());
            let pairs = list(n / 4, &|_| format!("mkp(1).a, {}", block("v = 1", "c")));
            format!("pub fn f(c: U32) -> U32 {{\n  var v = c\n  let t = [{reads}, {pairs}]\n  t[0]\n}}\n")
        }),
        ("borrowed", &|n| {
            let items = list(n, &|i| if i % 2 == 0 { "p.a".into() } else { block("p.b = 1", "b") });
            let h = format!("fn h(a: [U32; {n}]) -> U32 {{\n  a[0]\n}}\n");
            format!("{h}pub fn f(b: U32, p0: P) -> U32 {{\n  var p = p0\n  h([{items}])\n}}\n")
        }),
    ];
    for (name, form) in forms {
        // The square of the last two is small yet at 500 (the C4b2 report), and at 2000 that of
        // the M19 and the G10 of the review of C4b (7.9 and 8.6 times, C4c2).
        let n = match name {
            "innerout" | "pairs" => 4000,
            _ => 500,
        };
        let made = |n: usize| {
            let mut m =
                core_opts(&format!("{HEAD}{}", form(n)), LowerOptions { skip_normalize: true, ..Default::default() });
            m.writes = crate::writes::module(&m);
            m
        };
        let time = |m: &Module| {
            let f = m.fns.iter().find(|f| f.name == "t.f").expect("t.f");
            let at = std::time::Instant::now();
            super::normalized_body(m, f).unwrap_or_else(|h| panic!("{name}: {h}"));
            at.elapsed()
        };
        let (small, large) = (made(n), made(4 * n));
        linear(name, (n, 4), || time(&small), || time(&large));
    }
}

/// The normalization is linear in the length of a chain of fields of a
/// value of no view (W8-03 C4c2): its links below the outermost are bases,
/// not walked down again each (`paths::outermost`). Of 40 elements of a
/// literal, each a chain `n` long of the result of a call, and a block that
/// writes after, `n` 15 and 120, `order::normalize` alone ([`linear`]).
#[test]
fn the_normalization_is_linear_in_a_chain_of_fields() {
    onsa_diag::stack::run(|| {
        let made = |n: usize| {
            let mut types = "pub struct N0 {\n  x: U32,\n}\nfn mk0(a: U32) -> N0 {\n  N0 { x: a }\n}\n".to_string();
            for i in 1..=n {
                let j = i - 1;
                types += &format!(
                    "pub struct N{i} {{\n  f: N{j},\n}}\nfn mk{i}(a: U32) -> N{i} {{\n  N{i} {{ f: mk{j}(a) }}\n}}\n"
                );
            }
            let items = vec![format!("mk{n}(v){}.x", ".f".repeat(n)); 40].join(", ");
            let body = format!(
                "pub fn f(c: U32) -> U32 {{\n  var v = c\n  let t = [{items}, {{\n    v = 1\n    5\n  }}]\n  t[0]\n}}\n"
            );
            let mut m =
                core_opts(&format!("{types}{body}"), LowerOptions { skip_normalize: true, ..Default::default() });
            m.writes = crate::writes::module(&m);
            m
        };
        let time = |m: &Module| {
            let f = m.fns.iter().find(|f| f.name == "t.f").expect("t.f");
            let at = std::time::Instant::now();
            super::normalized_body(m, f).unwrap_or_else(|h| panic!("{h}"));
            at.elapsed()
        };
        // Of the chain walked down again at each link, 7.8 to 8.5 times from 30 to 120 (C4c2): 15 to 120.
        let (small, large) = (made(15), made(120));
        linear("chain", (15, 8), || time(&small), || time(&large));
    });
}

/// Of a time `small` at size `n` and `large` at `k` times `n`, the least
/// of five runs of each in turn, so a load on the machine that falls on one
/// falls on the other too (W8-03 C4c2: the times of three runs of one and
/// then of the other were apart under a heavy build): the large less than
/// `2k` times the small (`k` of a linear time, `k * k` of a square).
fn linear(name: &str, (n, k): (usize, u32), mut small: impl FnMut() -> Duration, mut large: impl FnMut() -> Duration) {
    let (mut s, mut l) = (Duration::MAX, Duration::MAX);
    for _ in 0..5 {
        (s, l) = (s.min(small()), l.min(large()));
    }
    let at = n * k as usize;
    println!("{name}: {s:?} at {n}, {l:?} at {at}, x{:.1}", l.as_secs_f64() / s.as_secs_f64());
    assert!(l < s * 2 * k, "{name}: {s:?} at {n}, {l:?} at {at}");
}

/// The verifier is linear in the size of the views of a function (W8-03
/// C4c2): of four forms, each of `n` and of `4n`, `verify::verify_form`
/// alone ([`linear`]): many elements of a literal, each a projection of a
/// view (`xs.slice(0, 2)[i]`), of a view of a form, or of a view of a view,
/// its index in a block that writes `k`, so the normalization names each
/// projection (`alias __r`) and `k` is written after each (V-21 looks at the
/// aliases of the root written alone), and chains of `slice` `n` long, each
/// link to a `let` of its own (`alias::with_views` takes the path of a
/// view of a view, not walked again down the chain). The two of the C4b3
/// mutants D6 (V-21 looks at every alias) and D2 (the chain walked again)
/// are 10 and 11.6 times. And (U7b3) `n` assignments of a place of six
/// indices, each with an effect, so each names five aliases of one root
/// (`alias __r`): V-21 forgets each at its last use.
#[test]
fn the_verifier_is_linear_in_views() {
    // A chain of 120 links is that deep a nesting (`rules/common.md` 3.4).
    onsa_diag::stack::run(verifier_forms);
}

/// The forms of [`the_verifier_is_linear_in_views`].
fn verifier_forms() {
    let list = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    let block = |w: &str, v: &str| format!("({{\n    {w}\n    {v}\n  }})");
    let at = format!("[{} % 2]", block("k = 2", "c"));
    let fun = |items: String| {
        let late = block("xs[0] = mkp(9)", "mkp(3)");
        let vars =
            "  var xs = [mkp(20), mkp(30)]\n  var grid = [[mkp(20), mkp(30)], [mkp(40), mkp(50)]]\n  var k = 0\n";
        let end = "  t[0].a +% k +% grid[0][0].a +% xs[0].a\n";
        format!("{HEAD}pub fn f(c: U32) -> U32 {{\n{vars}  let t = [{items}, {late}]\n{end}}}\n")
    };
    let steps = |n: usize| {
        let ty = (0..6).fold("U32".to_string(), |t, _| format!("[{t}; 2]"));
        let body = format!("  g{} = i\n", "[i / one()]".repeat(6)).repeat(n);
        let end = "[0]".repeat(6);
        format!(
            "fn one() -> U32 {{\n  1\n}}\npub fn f(i: U32, z: {ty}) -> U32 {{\n  var g = z\n{body}  i + g{end}\n}}\n"
        )
    };
    let forms: [(&str, &dyn Fn(usize) -> String); 5] = [
        ("proj", &|n| fun(list(n, &|_| format!("xs.slice(0, 2){at}")))),
        ("if", &|n| fun(list(n, &|_| format!("(if c == 0 {{ xs.slice(0, 2) }} else {{ grid[1].slice(0, 2) }}){at}")))),
        ("slices", &|n| fun(list(n, &|_| format!("xs.slice(0, 2).slice(0, 2){at}")))),
        ("chain", &|n| fun(list(16, &|_| format!("xs{}{at}", ".slice(0, 2)".repeat(n))))),
        ("steps", &steps),
    ];
    for (name, form) in forms {
        let n = if name == "chain" { 30 } else { 500 };
        let made = |n: usize| core_opts(&form(n), LowerOptions::default());
        let time = |m: &Module| {
            let at = std::time::Instant::now();
            crate::verify::verify_form(m, m.form).unwrap_or_else(|e| panic!("{name}: {e:?}"));
            at.elapsed()
        };
        let (small, large) = (made(n), made(4 * n));
        linear(name, (n, 4), || time(&small), || time(&large));
    }
}
