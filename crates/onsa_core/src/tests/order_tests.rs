//! W8-03 C3a1a and C3a1b: the new normalization (`order/`), its rule and
//! how it takes an earlier child. A function `t.f` of a source after
//! [`HEAD`] is lowered with it (`LowerOptions::next_normalize`): written,
//! its Core verified in the normal form by the lowering, or stopped on
//! (`Module::next_stops`) where it needs what C3a2 and C3b do. The terms
//! that no source reaches (the closure, (w), a value a panic shows) are
//! tried on the rule itself, of summaries made by hand.

use super::core_opts;
use crate::ir::*;
use crate::order::{Pending, Rest, Stop, Term, Walk};
use crate::walk::Role;
use crate::{LowerOptions, dump_item};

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
/// `__t`), or where it stopped.
fn next(body: &str) -> Result<String, Stop> {
    let src = format!("{HEAD}{body}");
    let m = core_opts(&src, LowerOptions { next_normalize: true, ..Default::default() });
    let g = m.fns.iter().position(|f| f.name == "t.f").expect("a function `t.f`");
    match m.next_stops.iter().find(|s| s.0.0 as usize == g) {
        Some(&(_, stop)) => Err(stop),
        None => Ok(plain(&dump_item(&m, "t.f"))),
    }
}

/// `text` without the numbers of the locals.
fn plain(text: &str) -> String {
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

/// `body` stops by `stop`.
fn stops(body: &str, stop: Stop) {
    assert_eq!(next(body).err(), Some(stop), "{body}");
}

/// `body` is written, its Core holding each of `parts` in order.
fn written(body: &str, parts: &[&str]) -> String {
    let core = next(body).unwrap_or_else(|s| panic!("{body}: stopped, {s:?}"));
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

/// The Core of `t.f`, `m.fns[g]`, its body that of `def` normalized.
fn normalized(m: &mut Module, g: usize, def: &FnDef) -> String {
    let (body, locals) = crate::order::normalize(m, def).expect("written");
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
    // Of a `Logic` the left, its right stays (D3); of a `for`, the low end.
    written(
        &f("  if (i / j > 0) && (j / i > 0) {\n    return 1\n  }\n  0"),
        &["let __t: Bool = ((i / j) > 0", "(__t && "],
    );
    let body = "  var s: U32 = 0\n  for _ in one(i) ..< one(j) {\n    s = 1\n  }\n  s";
    written(&f(body), &["let __t: U32 = t.one(i)", "__t..t.one(j)"]);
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
    stops(&f(&format!("{w}  w = W {{ a: w.q.b, q: p }}\n  w.a")), Stop::Dest);
    written(&f(&format!("{w}  w = W {{ a: j, q: p }}\n  w.a")), &["w = t.W {"]);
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
    let shown = &core[core.find("panic").expect("a panic")..];
    assert!(shown.contains("xs[i]") && shown.contains("xs[j]"), "{core}");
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

#[test]
fn the_parts_not_yet_walked_stop() {
    stops(&f("  var ys = xs\n  ys[i] = 1\n  ys[j]"), Stop::Indexed);
    stops(&fk("  if c && bump(inout k) > 0 {\n    return 1\n  }\n  0"), Stop::Logic);
    stops(&fk("  while bump(inout k) < 3 {\n  }\n  0"), Stop::Head);
    // A literal at a destination to take, by (a'), and a view to take, by (c).
    stops(&f("  let t = ((mkp(i), xs[j]), mkp(j))\n  t.1.a"), Stop::Descend);
    stops(&ps("  var ys = xs\n  zs(inout ys.slice(0, j), xs[i]) +% ys[0]"), Stop::View);
}

/// The rule on summaries made by hand, in a walk of `t.f` of [`XS`]:
/// `made` writes what it will in `Walk::seen` and makes the earlier
/// children, of which the first `shown` are values a panic shows, and the
/// child, which puts out a `break` when `put`.
fn rule(put: bool, shown: usize, made: impl FnOnce(&mut Walk<'_>) -> (Vec<Rest>, Rest)) -> Vec<(usize, Term)> {
    let src = format!("{HEAD}{}", f("  0"));
    let m = core_opts(&src, LowerOptions { skip_normalize: true, ..Default::default() });
    let g = m.fns.iter().find(|f| f.name == "t.f").expect("t.f");
    let mut w = Walk::new(&m, g);
    let (list, r) = made(&mut w);
    let unit = Expr::new(Types::UNIT, onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0), ExprKind::Lit(Lit::Unit));
    let mut xs = vec![unit.clone(); list.len()];
    let mut pending = Pending::default();
    for (k, (x, p)) in xs.iter_mut().zip(list).enumerate() {
        pending.push(x, (Role::Read, k >= shown, false), p, &w.seen);
    }
    let at = w.mark();
    w.out.extend(put.then_some(Stmt { span: unit.span, kind: StmtKind::Break }));
    w.before(&mut pending, at, &r, true)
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
