//! W8-03 C2: the verifier of the normal form of the order (`Form::Normal`,
//! `verify/normal.rs`): V-09, V-10, V-30, V-31 and V-13 of the value of
//! an assignment; V-24 (`verify/scope.rs`). A function `t.f` of a source is lowered without the stage
//! of the normal form (a Core whose trees hold what the stage takes out),
//! or with it; each rule broken is rejected with the tree it is in and the
//! node at its position, and the same Core passes as lowered (`verify`).

use onsa_diag::{FileId, Span};

use super::{core, core_unnormalized};
use crate::ir::*;
use crate::verify::{Broken, Form, normal_errors, verify_form};
use crate::{Rule, verify};

const HEAD: &str = "pub struct P {
  a: U32,
  b: U32,
}
fn bump(inout k: U32) -> U32 {
  k = k + 10
  k
}
fn touch(inout p: P) -> U32 {
  p.a = p.a + 1
  p.a
}
fn first(p: P, n: U32) -> U32 {
  p.a + n
}
fn one(x: U32) -> U32 {
  x
}
fn mkp(a: U32) -> P {
  P { a: a, b: a }
}
fn set_to(inout x: U32, v: U32) {
  x = v
}
";

/// The source of `body` after [`HEAD`], and the errors of the normal form
/// of its module, lowered without the stage when `raw` (its table of
/// writes made): of `t.f` alone,
/// the other functions passing. The first is the one `verify_form` gives,
/// and the Core passes as lowered.
fn broken(body: &str, raw: bool) -> (String, Vec<Broken>) {
    broken_with(body, raw, |_| {})
}

/// [`broken`], `edit` changing the Core first.
fn broken_with(body: &str, raw: bool, edit: impl FnOnce(&mut Module)) -> (String, Vec<Broken>) {
    let src = format!("{HEAD}{body}");
    let mut m = if raw { core_unnormalized(&src) } else { core(&src) };
    edit(&mut m);
    // The table of what a call writes is made with the stage (else each writes its whole argument).
    m.writes = crate::writes::module(&m);
    assert_eq!(verify(&m), Ok(()), "{src}");
    let found = normal_errors(&m);
    assert!(found.iter().all(|b| b.error.fn_name == "t.f"), "{src}\n{found:#?}");
    assert_eq!(verify_form(&m, Form::Normal).err(), found.first().map(|b| b.error.clone()), "{src}");
    (src, found)
}

/// The text of the source at `at`.
fn text(src: &str, at: Option<Span>) -> &str {
    let at = at.expect("a position");
    &src[at.start as usize..at.end as usize]
}

/// `body`, lowered without the stage, passes.
fn passes(body: &str) {
    let (src, found) = broken(body, true);
    assert!(found.is_empty(), "{src}\n{found:#?}");
}

/// `body`, lowered with the stage, passes.
fn passes_normalized(body: &str) {
    let (src, found) = broken(body, false);
    assert!(found.is_empty(), "{src}\n{found:#?}");
}

/// `body`, lowered without the stage, is rejected first by `rule`, in the
/// tree `unit`, in a right operand of a `Logic` when `rhs`, at a node whose
/// text begins with `at`.
fn rejected(body: &str, rule: Rule, unit: &str, rhs: bool, at: &str) -> Vec<Broken> {
    let (src, found) = broken(body, true);
    let b = found.first().unwrap_or_else(|| panic!("{rule} of:\n{src}"));
    let shown = (b.error.rule, b.unit, b.rhs, text(&src, b.error.span).starts_with(at));
    assert_eq!(shown, (rule, unit, rhs, true), "{}\n{src}\n{found:#?}", text(&src, b.error.span));
    found
}

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn fun(params: &str, ret: &str, body: &str) -> String {
    format!("pub fn f({params}) -> {ret} {{\n{body}\n}}\n")
}

/// V-09: a form of statements or a node that writes is at a statement only.
#[test]
fn a_form_or_a_write_is_at_a_statement_only() {
    passes(&fun("x: U32, c: Bool", "U32", "  var k = x\n  let t = if c { bump(inout k) } else { 0 }\n  t +% k"));
    passes(&fun(
        "x: U32, y: U32",
        "U32",
        "  var a = x\n  var b = y\n  a = bump(inout b)\n  set_to(inout a, 1)\n  return bump(inout b)",
    ));
    passes(&fun("x: U32, c: Bool", "U32", "  let t = { if c { x } else { 1 } }\n  t"));
    let form = "a form of statements";
    let e = rejected(
        &fun("c: Bool", "U32", "  let t = 1 ^ (if c { 1 } else { 2 })\n  t"),
        Rule::V09,
        "a `let`",
        false,
        "(if",
    );
    assert!(e[0].error.message.contains(form), "{e:#?}");
    let k = "  var k = x\n";
    rejected(
        &fun("x: U32, c: Bool", "Bool", &format!("{k}  let b = c && bump(inout k) > 0\n  b")),
        Rule::V09,
        "a `let`",
        true,
        "bump",
    );
    let w = fun("a: U32", "U32", "  var n = a\n  while bump(inout n) < a {\n    n = 1\n  }\n  n");
    rejected(&w, Rule::V09, "the condition of a `while`", false, "bump");
    // At an index, an end of a `for` and an element of a literal (not made apart, D2).
    let ix = fun("x: U32", "U32", "  var k = x\n  var xs = [0, 0, 0]\n  xs[bump(inout k) % 3] = 1\n  xs[0]");
    rejected(&ix, Rule::V09, "an assignment", false, "bump");
    let end =
        fun("c: Bool", "U32", "  var s = 0\n  for i in 0 ..< (if c { 1 } else { 2 }) {\n    s = s +% i\n  }\n  s");
    rejected(&end, Rule::V09, "the ends of a `for`", false, "(if");
    let el = fun("c: Bool", "U32", "  let t = (if c { mkp(1) } else { mkp(2) }, 3)\n  t.1");
    rejected(&el, Rule::V09, "a `let`", false, "if");
}

/// V-09 and V-10 are not of the initializer of a `const`.
#[test]
fn the_initializer_of_a_const_is_not_in_the_normal_form() {
    let n = |v| Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(v)));
    let arm = |v| Block { stmts: Vec::new(), value: Some(Box::new(n(v))) };
    let cond = Box::new(Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true))));
    let form = Expr::new(Types::U32, sp(), ExprKind::IfExpr { cond, then: arm(1), else_: arm(2) });
    let init = Expr::new(
        Types::U32,
        sp(),
        ExprKind::Binary { op: BinOp::BitXor, overflow: Overflow::Checked, lhs: Box::new(n(1)), rhs: Box::new(form) },
    );
    let mut m = Module::default();
    m.consts.push(ConstDef::new("K".into(), Types::U32, init.span, onsa_sema::DefId(0), ConstInit::Expr(init)));
    m.fill_all_facts();
    assert_eq!(verify_form(&m, Form::Normal), Ok(()));
}

/// V-24: in the normal form each end of a `for` is a literal, a constant or
/// a local of a value its body does not write: not a node of an operator,
/// nor a local the body assigns or gives `inout` (an alias, `alias_tests`).
/// A local written before and after the loop is one, and of two loops one
/// in the other a local the inner's body leaves and the outer's writes is
/// not (the outer's mark is kept past the inner).
#[test]
fn an_end_of_a_for_is_a_literal_a_constant_or_a_local_its_body_does_not_write() {
    let looped = |hi: &str, body: &str| {
        let body = format!("  var n = a\n  var s = 0\n  for k in 0 ..< {hi} {{\n    s = s +% k\n{body}  }}\n  s");
        fun("a: U32", "U32", &body)
    };
    rejected(&looped("n +% 1", ""), Rule::V24, "", false, "for k");
    // The position of a write is its place.
    rejected(&looped("n", "    n = 1\n"), Rule::V24, "", false, "n");
    rejected(&looped("n", "    set_to(inout n, 1)\n"), Rule::V24, "", false, "set_to(inout n");
    rejected(&looped("n", "    for j in 0 ..< n {\n      s = s +% j\n    }\n    n = k\n"), Rule::V24, "", false, "n");
    let nested =
        "  var s = 0\n  for k in 0 ..< a {\n    for j in 0 ..< a {\n      s = s +% j\n    }\n    s = s +% k\n  }\n  s";
    passes(&fun("a: U32", "U32", nested));
    passes(&fun(
        "a: U32",
        "U32",
        "  var n = a\n  n = n +% 1\n  var s = 0\n  for k in 0 ..< n {\n    s = s +% k\n  }\n  n = 0\n  s +% n",
    ));
}

/// V-10: a tree has one node of effects at most; the second is the position.
#[test]
fn a_tree_has_one_node_of_effects() {
    let ps = "xs: [U32; 3], i: U32, j: U32, a: U32, z: U32, p: P, c: Bool";
    passes(&fun(ps, "U32", "  var ys = xs\n  ys[i] = a\n  let t = a / z\n  let r = first(p, a)\n  t +% r +% ys[0]"));
    passes(&fun(ps, "U32", "  let v = if xs[i] > 0 { a / z } else { first(p, a) }\n  v"));
    passes(&fun(ps, "Bool", "  c && xs[i] > 0"));
    // An end of a `for` not kept is V-24 as lowered (`a_for_keeps_its_ends_or_holds_them`).
    passes_normalized(&fun(ps, "U32", "  var s = 0\n  for k in one(a) ..< j {\n    s = s +% k\n  }\n  s"));
    passes(&fun(ps, "U32", "  var ys = xs\n  ys[a % 3] = 1\n  ys[0] +% a"));
    // The calls of an aggregate type in a literal at a destination are trees of their own (D2).
    passes(&fun("ps: [P; 3], xs: [U32; 3], i: U32, j: U32", "U32", "  let t = (mkp(i), mkp(j))\n  t.0.a"));
    let r = rejected(&fun(ps, "U32", "  let t = xs[i] ^ xs[j]\n  t"), Rule::V10, "a `let`", false, "xs[j]");
    assert!(r[0].error.message.contains("the first at"), "{r:#?}");
    rejected(&fun(ps, "U32", "  var ys = xs\n  ys[i] = a / z\n  ys[0]"), Rule::V10, "an assignment", false, "a / z");
    rejected(&fun(ps, "Bool", "  xs[i] > 0 && xs[j] > 0"), Rule::V10, "the value of a block", true, "xs[j]");
    // Two steps, a condition, a call and its argument, a form that acts and its place.
    let g = fun("g: [[U32; 3]; 3], i: U32, j: U32", "U32", "  var h = g\n  h[i][j] = 1\n  h[0][0]");
    rejected(&g, Rule::V10, "an assignment", false, "h[i][j]");
    rejected(
        &fun(ps, "U32", "  var n = a\n  while xs[i] < xs[n] {\n    n = 1\n  }\n  n"),
        Rule::V10,
        "the condition of a `while`",
        false,
        "xs[n]",
    );
    rejected(&fun("ps: [P; 3], i: U32", "U32", "  first(ps[i], 1)"), Rule::V10, "the value of a block", false, "first");
    let arm = fun(ps, "U32", "  var ys = xs\n  ys[i] = if c { first(p, a) } else { 2 }\n  ys[0]");
    rejected(&arm, Rule::V10, "an assignment", false, "if c");
    // The two scalar elements of a literal at a destination are one tree (D2).
    rejected(&fun(ps, "U32", "  let t = (one(a), one(z))\n  t.0"), Rule::V10, "a `let`", false, "one(z)");
}

/// D2: of the elements of a literal at a destination, a call of an
/// aggregate is made apart, before the literal, and comes after no node of
/// effects of the literal's tree (V-10); the other elements, of an
/// aggregate type too, are of that tree (C2/b's high-1 and middle-1).
#[test]
fn an_element_made_apart_comes_after_no_effect_of_its_tree() {
    let q = "pub struct Q {\n  p: P,\n  n: U32,\n}\npub struct W {\n  m: U32,\n  ps: [P; 3],\n}\n";
    let ps = "ps: [P; 3], xs: [U32; 3], i: U32, j: U32, a: U32, z: U32";
    let f = |body: &str| format!("{q}{}", fun(ps, "U32", body));
    passes(&f("  let t = (mkp(a), xs[j])\n  t.1"));
    passes(&f("  let t = (mkp(a), mkp(z))\n  t.1.a"));
    let apart = |body: &str| {
        let e = rejected(&f(body), Rule::V10, "a `let`", false, "mkp(a)");
        assert!(e[0].error.message.contains("made apart"), "{e:#?}");
    };
    apart("  let t = (xs[j], mkp(a))\n  t.0");
    apart("  let t = ((xs[j], 1), mkp(a))\n  t.1.a");
    apart("  let t = (ps[i], mkp(a), ps[j])\n  t.1.a");
    for (body, at) in [
        ("  let t = (ps[i], xs[j])\n  t.1", "xs[j]"),
        ("  let t = (ps[i], one(a))\n  t.1", "one(a)"),
        ("  let t = (P { a: xs[j], b: 1 }, 7 / z)\n  t.1", "7 / z"),
        ("  let t = Q {\n    n: 5 / z,\n    p: ps[i],\n  }\n  t.n", "ps[i]"),
        ("  let t = Q {\n    n: 5 / z,\n    p: P { a: 1, b: xs[j] },\n  }\n  t.n", "xs[j]"),
        ("  let t = Q {\n    n: xs[j],\n    p: ps[i],\n  }\n  t.n", "ps[i]"),
        ("  let w = W {\n    m: 8 / z,\n    ps: [ps[i], ps[j], ps[0]],\n  }\n  w.m", "ps[i]"),
    ] {
        rejected(&f(body), Rule::V10, "a `let`", false, at);
    }
    let qs = "  var qs = [Q { p: ps[0], n: 0 }, Q { p: ps[1], n: 1 }]\n  qs[1] = Q {\n    n: 5 / z,\n    p: ps[i],\n  }\n  qs[0].n";
    rejected(&f(qs), Rule::V10, "an assignment", false, "ps[i]");
    let local = "  var q = Q { p: ps[0], n: 0 }\n  q = Q {\n    n: 5 / z,\n    p: ps[i],\n  }\n  q.n";
    rejected(&f(local), Rule::V10, "an assignment", false, "ps[i]");
    let value = format!("{q}{}", fun(ps, "Q", "  Q {\n    n: 5 / z,\n    p: ps[i],\n  }"));
    rejected(&value, Rule::V10, "the value of a block", false, "ps[i]");
}

/// V-10 of the readings decided (W8-03 C2, U1 to U4): the two ends of a
/// `for` are one tree; a node that writes is counted; the value of an
/// assignment that writes outside it acts; the values a panic shows are
/// not counted.
#[test]
fn the_readings_of_the_count() {
    let ps = "xs: [U32; 3], i: U32, a: U32, b: U32, k: U32, c: Bool";
    let ends = fun(ps, "U32", "  var s = 0\n  for n in one(a) ..< one(b) {\n    s = s +% n\n  }\n  s");
    rejected(&ends, Rule::V10, "the ends of a `for`", false, "one(b)");
    passes_normalized(&ends);
    let writes = fun(ps, "U32", "  var x = a\n  var ys = xs\n  ys[i] = bump(inout x)\n  ys[0] +% x");
    rejected(&writes, Rule::V10, "an assignment", false, "bump(inout x)");
    passes_normalized(&writes);
    let outside = fun(
        ps,
        "U32",
        "  var m = a\n  var ys = xs\n  ys[one(k) % 3] = if c {\n    m = 1\n    2\n  } else {\n    3\n  }\n  ys[0] +% m",
    );
    rejected(&outside, Rule::V10, "an assignment", false, "if c");
    passes_normalized(&outside);
    // A local declared in the form is not written outside it.
    passes(&fun(
        ps,
        "U32",
        "  var ys = xs\n  ys[one(k) % 3] = if c {\n    var d = k\n    d = 3\n    d\n  } else {\n    3\n  }\n  ys[0]",
    ));
    passes_normalized(&fun("t: (P, U32, P)", "U32", "  assert t.0.a + t.1 + t.2.b == 11\n  0"));
}

/// V-30: what the value of an assignment writes outside it is not read by
/// an index of its place.
#[test]
fn the_value_of_an_assignment_writes_no_place_its_indices_read() {
    let ps = "xs: [U32; 3], j: U32, x: U32, c: Bool, p: P";
    let k = "  var k = x\n  var ys = xs\n";
    passes(&fun(ps, "U32", &format!("{k}  ys[j % 3] = bump(inout k)\n  ys[0] +% k")));
    passes(&fun(ps, "U32", "  var y = x\n  y = bump(inout y)\n  y"));
    let ws = "  var q = p\n  var ws = [p, p, p]\n";
    passes(&fun(ps, "U32", &format!("{ws}  ws[q.b % 3].b = touch(inout q)\n  ws[0].b")));
    passes(&fun(
        ps,
        "U32",
        &format!("{k}  ys[k % 3] = if c {{\n    var d = k\n    d = 3\n    d\n  }} else {{\n    1\n  }}\n  ys[0]"),
    ));
    let v30 = "an assignment";
    rejected(&fun(ps, "U32", &format!("{k}  ys[k % 3] = bump(inout k)\n  ys[0]")), Rule::V30, v30, false, "ys[k % 3]");
    let arm = format!("{k}  ys[k % 3] = if c {{\n    k = 2\n    7\n  }} else {{\n    8\n  }}\n  ys[0]");
    rejected(&fun(ps, "U32", &arm), Rule::V30, v30, false, "ys[k % 3]");
    rejected(
        &fun(ps, "U32", &format!("{ws}  ws[q.a % 3].b = touch(inout q)\n  ws[0].b")),
        Rule::V30,
        v30,
        false,
        "ws[",
    );
    passes_normalized(&fun(ps, "U32", &format!("{k}  ys[k % 3] = bump(inout k)\n  ys[0]")));
}

/// V-13 of the literal of an assignment (W8-03 C2; the arms and the calls
/// by `sret` are W8-05's): a literal made where it is assigned does not
/// read its place.
#[test]
fn a_literal_assigned_does_not_read_its_place() {
    let ps = "p: P, q: P, w: (P, U32), i: U32, c: Bool, xs: [P; 3]";
    passes(&fun(ps, "U32", "  var r = p\n  r = P { a: q.b, b: q.a }\n  r.a"));
    passes(&fun(ps, "U32", "  var v = w\n  v.0 = P { a: v.1, b: 1 }\n  v.1"));
    passes(&fun(ps, "U32", "  var ys = xs\n  ys[i] = P { a: 1, b: 2 }\n  ys[0].a"));
    let at = "r";
    // The value is a form: of its tails (W8-05 U3).
    rejected(
        &fun(ps, "U32", "  var r = p\n  r = if c { P { a: r.b, b: r.a } } else { r }\n  r.a"),
        Rule::V13,
        "an assignment",
        false,
        at,
    );
    rejected(&fun(ps, "U32", "  var r = p\n  r = P { a: r.b, b: r.a }\n  r.a"), Rule::V13, "an assignment", false, at);
    rejected(
        &fun(ps, "U32", "  var ys = xs\n  ys[0] = P { a: ys[1].b, b: 1 }\n  ys[0].a"),
        Rule::V13,
        "an assignment",
        false,
        "ys[0]",
    );
    rejected(
        &fun(ps, "U32", "  var r = p\n  r = P { a: first(r, 1), b: 0 }\n  r.a"),
        Rule::V13,
        "an assignment",
        false,
        at,
    );
    passes_normalized(&fun(ps, "U32", "  var r = p\n  r = P { a: r.b, b: r.a }\n  r.a"));
}

/// The functions [`a_value_made_where_it_is_assigned_does_not_read_its_place`] calls.
const MADE: &str = "fn swap(p: P) -> P {
  P { a: p.b, b: p.a }
}
fn swpi(inout p: P) -> P {
  p.a = p.a + 1
  P { a: p.b, b: p.a }
}
fn mk2(xs: Span[U32]) -> [U32; 2] {
  [xs.len(), 1]
}
";

/// W8-05 U3: V-13 of a value made where it is assigned, of each tail
/// (`paths::built_reads`): a call reads the places of the arguments passed
/// by their address (an `inout`, a borrowed aggregate) or of a view, a
/// local of a span of one place what it views; a literal all it reads.
/// An argument passed by value (`mkp(r.a)`), another field, and a tail that
/// reads the place assigned are none; the normal form makes each in a `let` first.
#[test]
fn a_value_made_where_it_is_assigned_does_not_read_its_place() {
    let ps = "p: P, w: (P, P), xs: [U32; 2], c: Bool";
    let src = |body: &str| format!("{MADE}{}", fun(ps, "U32", body));
    for (body, at) in [
        ("  var r = p\n  r = swap(r)\n  r.a", "r"),
        ("  var v = w\n  v.0 = swpi(inout v.0)\n  v.1.a", "v.0"),
        ("  var v = w\n  v.1 = swap(v.1)\n  v.1.a", "v.1"),
        ("  var a = xs\n  a = mk2(a)\n  a[0]", "a"),
        ("  var r = p\n  r = if c { swap(r) } else { mkp(1) }\n  r.a", "r"),
        ("  var r = p\n  r = if c { mkp(1) } else { P { a: 1, b: r.a } }\n  r.a", "r"),
    ] {
        rejected(&src(body), Rule::V13, "an assignment", false, at);
        passes_normalized(&src(body));
    }
    for body in [
        "  var r = p\n  r = mkp(r.a)\n  r.a",
        "  var v = w\n  v.0 = swap(v.1)\n  v.0.a",
        "  var v = w\n  v.0 = swpi(inout v.1)\n  v.0.a",
        "  var r = p\n  r = if c { r } else { mkp(1) }\n  r.a",
    ] {
        passes(&src(body));
    }
    // `let v = span(a)` (made by hand: a source binds no view of a local, §5.4), `a = mk2(v)`;
    // of the parameter `s`, its own place.
    let ps = "s: Span[U32], xs: [U32; 2]";
    let body = format!("{MADE}{}", fun(ps, "U32", "  var a = xs\n  a = mk2(s)\n  a[0]"));
    assert!(rules(&body).is_empty());
    let found = rules_with(&body, |f| {
        let v = view(f, 0, LocalId(2), 1);
        let ExprKind::Call { args, .. } = &mut assign(&mut stmts(f)[2]).1.kind else { panic!("a call") };
        args[0].expr.kind = ExprKind::Local(v);
    });
    assert_eq!(found, [Rule::V13]);
}

/// The errors in order: of a node, V-09 before V-10; every error of the
/// function is collected, the walk going on past one.
#[test]
fn the_errors_are_in_order_and_all_collected() {
    let body = fun(
        "xs: [U32; 3], i: U32, x: U32, c: Bool",
        "U32",
        "  var k = x\n  let t = xs[i] + bump(inout k)\n  let u = 1 ^ (if c { 1 } else { 2 })\n  t +% u",
    );
    let found = rejected(&body, Rule::V09, "a `let`", false, "bump");
    let rules: Vec<Rule> = found.iter().map(|b| b.error.rule).collect();
    assert_eq!(rules, [Rule::V09, Rule::V10, Rule::V09], "{found:#?}");
}

/// An error of another rule after the walk keeps the errors of the normal
/// form found before it (`normal_errors`).
#[test]
fn an_error_of_another_rule_keeps_those_found() {
    let src = format!("{HEAD}{}", fun("c: Bool", "U32", "  let t = 1 ^ (if c { 1 } else { 2 })\n  t"));
    let mut m = core_unnormalized(&src);
    m.writes = crate::writes::module(&m);
    // V-18: a parameter is no hoisted local.
    m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f").hoisted.push(LocalId(0));
    let found: Vec<Rule> = normal_errors(&m).iter().map(|b| b.error.rule).collect();
    assert_eq!(found, [Rule::V09, Rule::V18]);
}

/// A Core of the limit of V-22 is verified in the normal form, on a thread of a large stack.
#[test]
fn a_core_of_the_depth_limit_is_verified_in_the_normal_form() {
    let m = onsa_diag::stack::spawn("normal", || {
        let at = Span::new(FileId(0), 0, 0);
        let mut e = Expr::new(Types::BOOL, at, ExprKind::Lit(Lit::Bool(true)));
        for _ in 0..crate::CORE_DEPTH_LIMIT - 2 {
            e = Expr::new(Types::BOOL, at, ExprKind::Unary(UnOp::Not, Box::new(e)));
        }
        let mut m = Module::default();
        let body = Some(Block { stmts: Vec::new(), value: Some(Box::new(e)) });
        let (name, params, ret, locals, hoisted) = ("g".into(), Vec::new(), Types::BOOL, Vec::new(), Vec::new());
        let (sret, rt, fp_relaxed, test, decl) = (false, false, false, None, None);
        m.fns.push(FnDef {
            env: 0,
            wrapper: false,
            name,
            params,
            ret,
            sret,
            rt,
            locals,
            body,
            span: at,
            fp_relaxed,
            test,
            decl,
            hoisted,
            ret_local: None,
            reuse: None,
            homes: Vec::new(),
            no_fill: Vec::new(),
        });
        m.fill_all_facts();
        let r = (verify(&m), verify_form(&m, Form::Normal), normal_errors(&m).len());
        drop(m);
        r
    });
    assert_eq!(m.expect("a thread").join().expect("no panic"), (Ok(()), Ok(()), 0));
}

/// `a / z` of the parameters of [`shows`].
fn div() -> Expr {
    let local = |l| Box::new(Expr::new(Types::U32, sp(), ExprKind::Local(LocalId(l))));
    let (lhs, rhs) = (local(0), local(1));
    Expr::new(Types::U32, sp(), ExprKind::Binary { op: BinOp::Div, overflow: Overflow::Checked, lhs, rhs })
}

/// `g(a: U32, z: U32)` of the statement `panic("m"; shown)`.
fn shows(shown: Vec<Expr>) -> Module {
    let mut m = Module::default();
    m.messages.push("m".into());
    let panic = ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Assert, shown };
    let stmts = vec![Stmt { span: sp(), kind: StmtKind::Expr(Expr::new(Types::UNIT, sp(), panic)) }];
    let locals = vec![Local::value("a", Types::U32), Local::value("z", Types::U32)];
    let params = (0..2).map(|l| Param { local: LocalId(l), mode: Mode::Borrow, ty: Types::U32 }).collect();
    let body = Some(Block { stmts, value: Some(Box::new(Expr::new(Types::UNIT, sp(), ExprKind::Lit(Lit::Unit)))) });
    let (name, ret, hoisted, span) = ("g".into(), Types::UNIT, Vec::new(), sp());
    let (sret, rt, fp_relaxed, test, decl) = (false, false, false, None, None);
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name,
        params,
        ret,
        sret,
        rt,
        locals,
        body,
        span,
        fp_relaxed,
        test,
        decl,
        hoisted,
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    m.fill_all_facts();
    m
}

/// The values a panic shows (U4): not counted (V-10), but no form (V-09 in
/// the normal form, V-23 in any, W8-03 U7b1).
#[test]
fn the_values_a_panic_shows_are_not_counted() {
    assert_eq!(verify_form(&shows(vec![div(), div()]), Form::Normal), Ok(()));
    let arm =
        |v| Block { stmts: Vec::new(), value: Some(Box::new(Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(v))))) };
    let cond = Box::new(Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true))));
    let form = Expr::new(Types::U32, sp(), ExprKind::IfExpr { cond, then: arm(1), else_: arm(2) });
    let m = shows(vec![form, div()]);
    let e = verify(&m).expect_err("a form shown");
    assert!(e.rule == Rule::V23 && e.message.contains("may not be evaluated again"), "{e}");
    let e = verify_form(&m, Form::Normal).expect_err("a form shown");
    assert!(e.rule == Rule::V09 && e.message.contains("a form of statements"), "{e}");
}

/// The rules broken of `body`, lowered without the stage, `edit` changing `t.f` first.
fn rules_with(body: &str, edit: impl FnOnce(&mut FnDef)) -> Vec<Rule> {
    let (_, found) = broken_with(body, true, |m| edit(m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f")));
    found.iter().map(|b| b.error.rule).collect()
}

fn rules(body: &str) -> Vec<Rule> {
    rules_with(body, |_| {})
}

fn local(l: LocalId, ty: CTy) -> Expr {
    Expr::new(ty, sp(), ExprKind::Local(l))
}

/// The statements of the body of `f`.
fn stmts(f: &mut FnDef) -> &mut Vec<Stmt> {
    &mut f.body.as_mut().expect("a body").stmts
}

/// Of the assignment `s`, the place and the value.
fn assign(s: &mut Stmt) -> (&mut Place, &mut Expr) {
    match &mut s.kind {
        StmtKind::Assign(p, e) => (p, e),
        _ => panic!("an assignment"),
    }
}

/// A new local `v` of `f` of the type of its parameter `k`, a view of
/// the local `of` by the statement put at `at`.
fn view(f: &mut FnDef, k: usize, of: LocalId, at: usize) -> LocalId {
    let (v, ty) = (LocalId(f.locals.len() as u32), f.params[k].ty);
    f.locals.push(Local::value("v", ty));
    let of = local(of, f.locals[of.0 as usize].ty);
    let span = Expr::new(ty, sp(), ExprKind::SpanOf(Box::new(of)));
    stmts(f).insert(at, Stmt { span: sp(), kind: StmtKind::Let(v, span) });
    v
}

/// The kills of the mutations of C2/b: the destination goes down into a
/// literal that is an element, and into the value of an arm.
#[test]
fn the_destination_goes_into_a_literal_and_an_arm() {
    let ps = "xs: [U32; 3], i: U32, j: U32, a: U32, z: U32, p: P, c: Bool";
    passes(&fun(ps, "U32", "  let t = ((mkp(a), mkp(z)), 1)\n  t.1"));
    passes(&fun(ps, "U32", "  let t = if c { (mkp(a), mkp(z)) } else { (mkp(z), mkp(a)) }\n  t.1.a"));
}

/// An index that is a node that writes or a form is not at a statement (V-09).
#[test]
fn an_index_that_writes_or_is_a_form_is_not_at_a_statement() {
    let ps = "xs: [U32; 3], a: U32, c: Bool";
    let direct = fun(ps, "U32", "  var k = a\n  var ys = xs\n  ys[bump(inout k)] = 1\n  ys[0]");
    assert_eq!(rules(&direct)[0], Rule::V09);
    let form = fun(ps, "U32", "  var ys = xs\n  ys[if c { 1 } else { 2 }] = 1\n  ys[0]");
    assert_eq!(rules(&form)[0], Rule::V09);
}

/// W8-03 C4b3: V-13 reads an element of a view as one of the place it
/// views (`__t` a `let` of `slice(span(arr), …)`): the Core of C4a, the
/// literal assigned to `arr` where it is made, is rejected; the normal form
/// makes it in a `let` first.
#[test]
fn a_literal_assigned_that_reads_its_place_through_a_view_is_rejected() {
    let body = fun("c: U32", "U32", "  var arr = [mkp(20), mkp(30)]\n  arr = [mkp(3), arr.slice(0, 2)[c]]\n  arr[0].a");
    passes_normalized(&body);
    // `let __t = [..]; arr = __t` made `arr = [..]`.
    let (src, found) = broken_with(&body, false, |m| {
        let f = m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f");
        let stmts = &mut f.body.as_mut().expect("a body").stmts;
        let made = |w: &[Stmt]| match (&w[0].kind, &w[1].kind) {
            (StmtKind::Let(l, _), StmtKind::Assign(_, v)) => matches!(v.kind, ExprKind::Local(k) if k == *l),
            _ => false,
        };
        let i = stmts.windows(2).position(made).expect("the literal made first");
        let StmtKind::Let(_, lit) = stmts.remove(i).kind else { unreachable!() };
        let StmtKind::Assign(_, value) = &mut stmts[i].kind else { unreachable!() };
        *value = lit;
    });
    assert_eq!(found.first().map(|b| b.error.rule), Some(Rule::V13), "{src}\n{found:#?}");
}

/// W8-03 C4b3: a read of a chain whose bottom is a view of no place a path
/// knows (`[s; 1][0]`, made by hand: no source makes one, E0710; of an array
/// literal `paths::tails` reads each element, W8-05 U3f) meets every
/// place (`paths::reads` gives `None`): V-30 of an index of the place read
/// where the value writes outside itself, and V-13 of a
/// literal assigned.
#[test]
fn a_read_of_a_view_of_no_known_place_meets_every_place() {
    let ps = "s: Span[U32], xs: [U32; 3], k: U32";
    // `s` (the local 0) in the index or the value of the assignment `at` read through `[s; 1][0]`.
    let found = |body: &str, at: usize, decl: bool| {
        let body = fun(ps, "U32", body);
        assert!(rules(&body).is_empty(), "{body}");
        let (_, found) = broken_with(&body, true, |m| {
            let span = m.fns.iter().find(|f| f.name == "t.f").expect("t.f").params[0].ty;
            let spans = m.tys.intern(TyKind::Array(span, 1));
            m.fill_all_facts();
            let f = m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f");
            if decl {
                let decl = stmts(f).remove(at - 1);
                let e = assign(&mut stmts(f)[at - 1]).1;
                let d = std::mem::replace(e, local(LocalId(0), Types::U32));
                *e = Expr::new(d.ty, sp(), ExprKind::Block(Block { stmts: vec![decl], value: Some(Box::new(d)) }));
            }
            let zero = Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(0)));
            let unknown = ExprKind::Repeat { elem: Box::new(local(LocalId(0), span)), n: 1 };
            let unknown = Expr::new(spans, sp(), unknown);
            let unknown = ExprKind::Index { base: Box::new(unknown), index: Box::new(zero), bounds: Bounds::Known };
            let mut swap = |e: &mut Expr| {
                if matches!(e.kind, ExprKind::Local(LocalId(0))) {
                    *e = Expr::new(span, sp(), unknown.clone());
                }
            };
            let at = if decl { at - 1 } else { at };
            let (p, e) = assign(&mut stmts(f)[at]);
            match p {
                Place::Index(_, i, ..) => each(i, &mut swap),
                _ => each(e, &mut swap),
            }
        });
        found.iter().map(|b| b.error.rule).collect::<Vec<_>>()
    };
    // The base `[s; 1]` is no chain, V-31 too (N6).
    let v30 = "  var k2 = k\n  var ys = xs\n  ys[s.len() % 3] = bump(inout k2)\n  ys[0] +% k2";
    assert_eq!(found(v30, 2, false), [Rule::V31, Rule::V30]);
    let defined = "  var ys = xs\n  let d = k\n  ys[s.len() % 3] = d\n  ys[0]";
    // A declaration alone writes no place visible to the earlier index.
    assert_eq!(found(defined, 2, true), [Rule::V31]);
    let v13 = "  var ys = xs\n  ys = [1, 2, s.len()]\n  ys[0]";
    assert_eq!(found(v13, 1, false), [Rule::V31, Rule::V13]);
}

/// Each expression in `e` and then `e`, given to `f`.
fn each(e: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
    crate::walk::expr_children_mut(e, &mut |c| {
        if let crate::walk::ChildMut::Expr(x, ..) = c {
            each(x, f);
        }
    });
    f(e);
}

/// V-13 of each literal: a tuple, an array, a repeat, a variant.
#[test]
fn each_literal_assigned_does_not_read_its_place() {
    let ps = "p: P, w: (U32, U32), a: [U32; 3], v: Option[U32], i: U32";
    for body in [
        "  var u = w\n  u = (u.1, u.0)\n  u.0",
        "  var b = a\n  b = [b[1], b[0], b[2]]\n  b[0]",
        "  var b = a\n  b = [b[1]; 3]\n  b[0]",
        "  var o = v\n  o = Some(o.unwrap())\n  o.unwrap()",
    ] {
        assert!(rules(&fun(ps, "U32", body)).contains(&Rule::V13), "{body}");
    }
}

/// A checked place precedes an element made apart or a form that acts (V-10).
#[test]
fn a_value_that_acts_and_a_checked_place_are_two() {
    let q = "pub struct Q {\n  p: P,\n  n: U32,\n}\n";
    let ps = "xs: [U32; 3], a: U32, i: U32, p: P";
    let body = "  var qs = [Q { p: p, n: 0 }, Q { p: p, n: 1 }]\n  qs[i] = Q { p: mkp(a), n: 1 }\n  qs[0].n";
    assert_eq!(rules(&format!("{q}{}", fun(ps, "U32", body)))[0], Rule::V10);
    // A value that may return.
    let r = fun(
        "r: Result[U32, U32], i: U32, xs: [U32; 3]",
        "Result[U32, U32]",
        "  var ys = xs\n  ys[i] = r?\n  Ok(ys[0])",
    );
    assert_eq!(rules(&r)[0], Rule::V10);
}

/// V-30 of a read through the index of an index of the place.
#[test]
fn an_index_in_an_index_is_read() {
    let body = fun(
        "xs: [U32; 3], zs: [U32; 3], k: U32",
        "U32",
        "  var k2 = k\n  var ys = xs\n  ys[zs[k2] % 3] = bump(inout k2)\n  ys[0]",
    );
    assert!(rules(&body).contains(&Rule::V30), "{:?}", rules(&body));
}

/// After the values a panic shows, the nodes of effects are counted again.
#[test]
fn the_count_goes_on_after_a_panic_shows_its_values() {
    let body = fun("xs: [U32; 3], i: U32, j: U32, a: U32", "U32", "  assert a > 0\n  let t = xs[i] ^ xs[j]\n  t");
    assert_eq!(rules(&body)[0], Rule::V10);
}

/// After a right operand of a `Logic`, the next statement is in none.
#[test]
fn a_right_operand_ends_with_its_node() {
    let body = fun("a: U32, c: Bool", "U32", "  let b = c && a > 0\n  let t = 1 ^ (if b { 1 } else { 2 })\n  t");
    rejected(&body, Rule::V09, "a `let`", false, "(if");
}

/// V-30 of a call that writes through a local of a view the table does
/// not hold (its value is a place, a Core the lowering does not make): of
/// no known place, which meets every read.
#[test]
fn a_call_through_a_view_writes_no_known_place() {
    let put = "fn put(inout s: Span[U32]) -> U32 {\n  s[0] = 1\n  2\n}\n";
    let ps = "inout s: Span[U32], xs: [U32; 3], zs: [U32; 3]";
    let body = format!("{put}{}", fun(ps, "U32", "  var ys = xs\n  ys[zs[0] % 3] = put(inout s)\n  ys[0]"));
    assert!(rules(&body).is_empty());
    let found = rules_with(&body, |f| {
        let (v, ty) = (LocalId(f.locals.len() as u32), f.params[0].ty);
        f.locals.push(Local::value("v", ty));
        stmts(f).insert(1, Stmt { span: sp(), kind: StmtKind::Let(v, local(LocalId(0), ty)) });
        let ExprKind::Call { args, .. } = &mut assign(&mut stmts(f)[2]).1.kind else { panic!("a call") };
        args[0].expr = local(v, ty);
    });
    assert_eq!(found, [Rule::V30]);
}

/// V-04 in Lowered: the target precedes even the declarations of a
/// block in the value, for both a local and an alias.
#[test]
fn a_place_reads_no_local_its_value_defines() {
    let body = fun("xs: [U32; 3], k: U32", "U32", "  var ys = xs\n  let d = k\n  ys[d % 3] = d\n  ys[0]");
    let check = |edit: fn(&mut FnDef)| {
        let mut m = core_unnormalized(&body);
        edit(m.fns.iter_mut().find(|f| f.name == "t.f").unwrap());
        assert_eq!(verify_form(&m, Form::Lowered).unwrap_err().rule, Rule::V04);
    };
    check(|f| {
        let decl = stmts(f).remove(1);
        let e = assign(&mut stmts(f)[1]).1;
        let d = std::mem::replace(e, local(LocalId(0), Types::U32));
        *e = Expr::new(d.ty, sp(), ExprKind::Block(Block { stmts: vec![decl], value: Some(Box::new(d)) }));
    });
    // An `Alias` of the value: the index reads it.
    check(|f| {
        let (a, d) = (LocalId(f.locals.len() as u32), LocalId(3));
        f.locals.push(Local { name: "a".into(), ty: Types::U32, kind: LocalKind::Alias { write: false } });
        let (p, e) = assign(&mut stmts(f)[2]);
        let Place::Index(_, i, ..) = p else { panic!("an index") };
        let ExprKind::Binary { lhs, .. } = &mut i.kind else { panic!("a `%`") };
        **lhs = local(a, Types::U32);
        let one = std::mem::replace(e, local(LocalId(0), Types::U32));
        let stmts = vec![Stmt { span: sp(), kind: StmtKind::Alias(a, Place::Local(d)) }];
        *e = Expr::new(one.ty, sp(), ExprKind::Block(Block { stmts, value: Some(Box::new(one)) }));
    });
}

/// The marks of the locals a value defines end with its assignment: a
/// local of an earlier value (a block does not close its names) written
/// in a later one is written outside it (V-30).
#[test]
fn the_marks_of_the_locals_end_with_their_assignment() {
    let arm = "if c {\n    d = 5\n    7\n  } else {\n    8\n  }";
    let body = format!("  var ys = xs\n  var d = k\n  ys[0] = d\n  ys[d % 3] = {arm}\n  ys[0] +% d");
    let found = rules_with(&fun("xs: [U32; 3], k: U32, c: Bool", "U32", &body), |f| {
        let decl = stmts(f).remove(1);
        let e = assign(&mut stmts(f)[1]).1;
        let d = std::mem::replace(e, local(LocalId(0), Types::U32));
        *e = Expr::new(d.ty, sp(), ExprKind::Block(Block { stmts: vec![decl], value: Some(Box::new(d)) }));
    });
    assert_eq!(found, [Rule::V30]);
}

/// H2 of the review of C2: a second `Let` of a local seen writes it (V-30).
#[test]
fn a_second_let_of_a_local_writes_it() {
    let arm = "if c {\n    d = 5\n    7\n  } else {\n    8\n  }";
    let body = fun(
        "xs: [U32; 3], k: U32, c: Bool",
        "U32",
        &format!("  var d = k\n  var ys = xs\n  ys[d % 3] = {arm}\n  ys[0] +% d"),
    );
    let found = rules_with(&body, |f| {
        let ExprKind::IfExpr { then, .. } = &mut assign(&mut stmts(f)[2]).1.kind else { panic!("an `if`") };
        let (p, e) = assign(&mut then.stmts[0]);
        let (l, e) = (p.root(), std::mem::replace(e, local(LocalId(0), Types::U32)));
        then.stmts[0].kind = StmtKind::Let(l, e);
    });
    assert_eq!(found, [Rule::V30]);
    // The form acts: with a checked place, two nodes of effects (V-10).
    let body = fun(
        "xs: [U32; 3], k: U32, i: U32, c: Bool",
        "U32",
        &format!("  var d = k\n  var ys = xs\n  ys[i] = {arm}\n  ys[0] +% d"),
    );
    let found = rules_with(&body, |f| {
        let ExprKind::IfExpr { then, .. } = &mut assign(&mut stmts(f)[2]).1.kind else { panic!("an `if`") };
        let (p, e) = assign(&mut then.stmts[0]);
        let (l, e) = (p.root(), std::mem::replace(e, local(LocalId(0), Types::U32)));
        then.stmts[0].kind = StmtKind::Let(l, e);
    });
    assert_eq!(found, [Rule::V10]);
}

/// H3 of the review of C2: a place through a local of a view is of no known
/// place, written (in the value) and read (by an index), V-30.
#[test]
fn a_place_through_a_view_is_of_no_known_place() {
    let ps = "s: Span[U32], xs: [U32; 3], zs: [U32; 3], c: Bool";
    let arm = "if c {\n    ws[1] = 2\n    7\n  } else {\n    8\n  }";
    let wrote =
        fun(ps, "U32", &format!("  var ws = xs\n  var ys = xs\n  ys[zs[ws[0] % 3] % 3] = {arm}\n  ys[0] +% ws[1]"));
    let ws = LocalId(4);
    let found = rules_with(&wrote, |f| {
        let v = view(f, 0, ws, 1);
        let ExprKind::IfExpr { then, .. } = &mut assign(&mut stmts(f)[3]).1.kind else { panic!("an `if`") };
        let Place::Index(base, _, _, bounds) = assign(&mut then.stmts[0]).0 else { panic!("an index") };
        (**base, *bounds) = (Place::Local(v), Bounds::Checked);
    });
    assert_eq!(found, [Rule::V30]);
    let read = fun(ps, "U32", &format!("  var ws = xs\n  var ys = xs\n  ys[zs[0] % 3] = {arm}\n  ys[0] +% ws[1]"));
    assert!(rules(&read).is_empty());
    let found = rules_with(&read, |f| {
        let v = view(f, 0, ws, 1);
        let vt = f.locals[v.0 as usize].ty;
        let Place::Index(_, i, ..) = assign(&mut stmts(f)[3]).0 else { panic!("an index") };
        let ExprKind::Binary { lhs, .. } = &mut i.kind else { panic!("a `%`") };
        **lhs = Expr::new(
            Types::U32,
            sp(),
            ExprKind::Prim { prim: crate::prim::Prim::Len, args: vec![Arg { mode: Mode::Borrow, expr: local(v, vt) }] },
        );
    });
    assert_eq!(found, [Rule::V30]);
}

/// Of the limit of V-22 too, on a thread of a large stack: an index of an
/// assignment whose reads are walked (V-30), and forms in forms.
#[test]
fn a_deep_index_and_deep_forms_are_verified_in_the_normal_form() {
    let r = onsa_diag::stack::spawn("normal", || {
        let n = crate::CORE_DEPTH_LIMIT;
        let body = fun("xs: [U32; 3], k: U32", "U32", "  var ys = xs\n  ys[k % 3] = 1\n  ys[0]");
        let mut m = core_unnormalized(&format!("{HEAD}{body}"));
        let f = m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f");
        let d = LocalId(f.locals.len() as u32);
        f.locals.push(Local::value("d", Types::U32));
        let (p, e) = assign(&mut stmts(f)[1]);
        let Place::Index(_, i, _, bounds) = p else { panic!("an index") };
        let mut x = local(LocalId(1), Types::U32);
        for _ in 0..n - 8 {
            x = Expr::new(Types::U32, sp(), ExprKind::Unary(UnOp::Not, Box::new(x)));
        }
        (**i, *bounds) = (x, Bounds::Checked);
        // A local the value defines: the reads of the index are walked.
        let two = Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(2)));
        let one = std::mem::replace(e, local(LocalId(0), Types::U32));
        let stmts = vec![Stmt { span: sp(), kind: StmtKind::Let(d, two) }];
        *e = Expr::new(Types::U32, sp(), ExprKind::Block(Block { stmts, value: Some(Box::new(one)) }));
        m.writes = crate::writes::module(&m);
        let index = (verify(&m), normal_errors(&m).len());
        let lit = |b| Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(b)));
        let arm = |v| Block { stmts: Vec::new(), value: Some(Box::new(v)) };
        let mut e = lit(true);
        for _ in 0..(n - 4) / 2 {
            e = Expr::new(
                Types::BOOL,
                sp(),
                ExprKind::IfExpr { cond: Box::new(lit(true)), then: arm(e), else_: arm(lit(false)) },
            );
        }
        let mut forms = Module::default();
        let body = Some(arm(e));
        let (name, params, ret, locals, hoisted) = ("g".into(), Vec::new(), Types::BOOL, Vec::new(), Vec::new());
        let (sret, rt, fp_relaxed, test, decl) = (false, false, false, None, None);
        forms.fns.push(FnDef {
            env: 0,
            wrapper: false,
            name,
            params,
            ret,
            sret,
            rt,
            locals,
            body,
            span: sp(),
            fp_relaxed,
            test,
            decl,
            hoisted,
            ret_local: None,
            reuse: None,
            homes: Vec::new(),
            no_fill: Vec::new(),
        });
        forms.fill_all_facts();
        let forms_r = (verify(&forms), normal_errors(&forms).len());
        drop((m, forms));
        (index, forms_r)
    });
    assert_eq!(r.expect("a thread").join().expect("no panic"), ((Ok(()), 0), (Ok(()), 0)));
}

/// Of a parameter of a view, the places are known: an index that reads one
/// meets no write of the value but of its own places.
#[test]
fn a_parameter_of_a_view_is_of_known_places() {
    let ps = "s: Span[U32], xs: [U32; 3], x: U32";
    passes_normalized(&fun(ps, "U32", "  var k = x\n  var ys = xs\n  ys[s.len() % 3] = bump(inout k)\n  ys[0] +% k"));
}

/// V-31 (N6): a child C reads as an lvalue (`walk::read_as_place`) is a
/// chain of a local or a constant: not a call at the base of a projection,
/// a literal borrowed, a slice at the base of an index, a call at the
/// scrutinee of a `switch` or a block at a base (made by hand). A chain
/// through a payload or of a constant, a literal of places given `inout`
/// (§5.3) and the values a panic shows pass.
#[test]
fn a_child_read_as_a_place_is_a_chain() {
    let v31 = |ps: &str, body: &str, at: &str| {
        let e = rejected(&fun(ps, "U32", body), Rule::V31, "the value of a block", false, at);
        assert!(e[0].error.message.contains("read as a place"), "{e:#?}");
    };
    v31("k: U32", "  mkp(k).a", "mkp(k)");
    v31("x: U32", "  first(P { a: x, b: 1 }, 2)", "P { a: x");
    v31("xs: [U32; 4], a: U32", "  xs.slice(a, 2)[1]", "xs.slice");
    // The scrutinee `h` made the call of its `let`, and the base `o` the block `{ o }`.
    let half = "fn half(x: U32) -> Option[U32] {\n  if x % 2 == 0 { Some(x / 2) } else { None }\n}\n";
    let src = "  let o = mkp(x)\n  let h = half(x)\n  match h {\n    Some(_) => o.a,\n    None => 0,\n  }";
    let src = format!("{half}{}", fun("x: U32", "U32", src));
    let made = |edit: fn(&mut FnDef)| rules_with(&src, edit);
    assert!(rules(&src).is_empty());
    let block = made(|f| {
        let Some(Expr { kind: ExprKind::Switch { arms, .. }, .. }) =
            f.body.as_mut().and_then(|b| b.value.as_deref_mut())
        else {
            panic!("a switch")
        };
        let base = arms[0].1.value.as_deref_mut().and_then(|v| match &mut v.kind {
            ExprKind::Field { base, .. } => Some(base),
            _ => None,
        });
        let base = base.expect("`o.a`");
        let o = Block { stmts: Vec::new(), value: Some(base.clone()) };
        base.kind = ExprKind::Block(o);
    });
    // V-09 finds the block too, after it.
    assert_eq!(block, [Rule::V31, Rule::V09]);
    let edit = |f: &mut FnDef| {
        let call = match &stmts(f)[1].kind {
            StmtKind::Let(_, e) => e.clone(),
            _ => panic!("`let h`"),
        };
        let Some(Expr { kind: ExprKind::Switch { scrutinee, .. }, .. }) =
            f.body.as_mut().and_then(|b| b.value.as_deref_mut())
        else {
            panic!("a switch")
        };
        **scrutinee = call;
    };
    let mut m = core_unnormalized(&format!("{HEAD}{src}"));
    edit(m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f"));
    assert_eq!(normal_errors(&m).first().map(|b| b.error.rule), Some(Rule::V31));
    let pay = "  match o {\n    Some(P { a: x, b: _ }) => x,\n    None => 0,\n  }";
    passes(&fun("o: Option[P]", "U32", pay));
    passes(&format!("const K: P = P {{ a: 1, b: 2 }}\n{}", fun("", "U32", "  K.a")));
    let planar = "fn put2(inout xs: [Span[U8]; 2]) {\n  xs[0].fill!(1)\n}\n";
    passes(&format!("{planar}{}", fun("inout a: [U8; 2], inout b: [U8; 2]", "()", "  put2(inout [a, b])")));
    let (a, z) = (local(LocalId(0), Types::U32), local(LocalId(1), Types::U32));
    // The first of the two values an `assert` shows (V-23) is `(a, z).0`.
    let mut m = shows(vec![div(), div()]);
    let pair = m.tys.intern(TyKind::Tuple(Box::new([Types::U32, Types::U32])));
    let base = Box::new(Expr::new(pair, sp(), ExprKind::Tuple(vec![a, z])));
    let shown = Expr::new(Types::U32, sp(), ExprKind::Field { base, index: 0 });
    let StmtKind::Expr(Expr { kind: ExprKind::Panic { shown: s, .. }, .. }) =
        &mut m.fns[0].body.as_mut().expect("g").stmts[0].kind
    else {
        panic!("the panic")
    };
    s[0] = shown;
    m.fill_all_facts();
    assert_eq!(verify_form(&m, Form::Normal), Ok(()));
}
