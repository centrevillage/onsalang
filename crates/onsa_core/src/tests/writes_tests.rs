//! W8-03 U7a2c (R-538): the table of what a call writes through its `inout`
//! arguments (`writes.rs`), made of a source or of a Core made by hand, what
//! V-21 reads of it, and V-29 (a body keeps to its table).

use onsa_diag::{FileId, Span};

use super::core;
use crate::alias;
use crate::ir::*;
use crate::paths::Step::{self, Field, Index};
use crate::writes::{check, module};
use crate::{Rule, verify};

const HEAD: &str = "pub struct P {
  a: U32,
  b: U32,
}
pub struct W {
  n: U32,
  p: P,
  xs: [U32; 4],
}
pub fn set_a(inout p: P) {
  p.a = 1
}
pub fn reads(inout p: P) -> U32 {
  p.a + p.b
}
pub fn two(inout p: P, inout k: U32) {
  p.b = 2
  k = 3
}
pub fn outer(inout w: W) {
  set_a(inout w.p)
}
pub fn elems(inout xs: [U32; 4], i: U32) {
  xs[i] = 1
}
pub fn of_w(inout w: W, i: U32) {
  elems(inout w.xs, i)
}
pub fn r(inout p: P, n: U32) {
  if n > 0 {
    r(inout p, n - 1)
  }
  p.a = 1
}
pub fn m1(inout p: P, n: U32) {
  if n > 0 {
    m2(inout p, n - 1)
  }
}
pub fn m2(inout p: P, n: U32) {
  p.b = 1
  m1(inout p, n)
}
pub fn zero(inout s: Span[U32]) {
  s[0] = 0
}
pub fn part(inout w: W) {
  zero(inout w.xs.slice(0, 2))
}
pub fn spanned(inout w: W) {
  zero(inout w.xs)
}
pub fn filled(inout s: Span[U32]) {
  s.fill!(0)
}
";

fn id(m: &Module, name: &str) -> FnId {
    let at = m.fns.iter().position(|f| f.name == format!("t.{name}"));
    FnId(at.unwrap_or_else(|| panic!("t.{name}")) as u32)
}

/// The table of parameter `k` of `t.<name>`.
fn of(m: &Module, name: &str, k: usize) -> Vec<Vec<Step>> {
    m.writes.of(id(m, name), k).to_vec()
}

/// The table of `t.<name>` set to `table`, by parameter.
fn set(m: &mut Module, name: &str, table: Vec<Vec<Vec<Step>>>) {
    let g = id(m, name).0 as usize;
    m.writes.0[g] = table;
}

const WHOLE: [Step; 0] = [];

/// The places a body writes, by `Assign` and by an `inout` argument, its
/// table: a parameter not written has none, one assigned whole is whole.
#[test]
fn the_places_a_body_writes_are_its_table() {
    let m = core(HEAD);
    assert_eq!(of(&m, "set_a", 0), [vec![Field(0)]]);
    assert!(of(&m, "reads", 0).is_empty());
    assert_eq!((of(&m, "two", 0), of(&m, "two", 1)), (vec![vec![Field(1)]], vec![WHOLE.to_vec()]));
    assert_eq!(of(&m, "elems", 0), [vec![Index]]);
}

/// A call whose `inout` argument is a place gives the table of its callee
/// below that place; one of a view of a place (a slice, a span) gives that
/// place whole, as does a primitive or a function of no body.
#[test]
fn a_call_gives_the_table_of_its_callee_below_its_place() {
    let m = core(HEAD);
    assert_eq!(of(&m, "outer", 0), [vec![Field(1), Field(0)]]);
    assert_eq!(of(&m, "of_w", 0), [vec![Field(2), Index]]);
    assert_eq!(of(&m, "zero", 0), [vec![Index]]);
    assert_eq!((of(&m, "part", 0), of(&m, "spanned", 0)), (vec![vec![Field(2)]], vec![vec![Field(2)]]));
    assert_eq!(of(&m, "filled", 0), [WHOLE.to_vec()]);
}

/// A call back to a function being done (itself, or of a cycle) is written
/// whole: no fixed point is sought.
#[test]
fn a_call_back_is_written_whole() {
    let m = core(HEAD);
    for name in ["r", "m1", "m2"] {
        assert_eq!(of(&m, name, 0), [WHOLE.to_vec()], "{name}");
    }
}

/// A callee after its caller in the order of the functions is done first
/// (`top` calls `mid`, which calls `low`): `top` writes `q.p.a` alone, so
/// `q.p.b` read before it is not copied (M1 of the review of U7a2c).
#[test]
fn a_callee_after_its_caller_is_done_first() {
    let src = "pub struct P {\n  a: U32,\n  b: U32,\n}\npub struct Q {\n  p: P,\n  n: U32,\n}\npub fn top(inout q: Q) -> U32 {\n  mid(inout q.p)\n}\npub fn mid(inout p: P) -> U32 {\n  low(inout p)\n}\npub fn low(inout p: P) -> U32 {\n  p.a = p.a + 1\n  p.a\n}\npub fn f(q0: Q) -> U32 {\n  var q = q0\n  let t = (q.p.b, top(inout q))\n  t.0 + t.1\n}\n";
    let m = core(src);
    assert!(id(&m, "top").0 < id(&m, "mid").0 && id(&m, "mid").0 < id(&m, "low").0, "the order of the functions");
    assert_eq!(of(&m, "top", 0), [vec![Field(0), Field(0)]]);
    let text = crate::dump_item(&m, "t.f");
    assert!(text.contains("let t: (U32, U32) = (q.0.1, ") && !text.contains(": U32 = q.0.1\n"), "{text}");
}

/// A parameter written at more than eight places is written whole.
#[test]
fn more_than_eight_places_are_the_whole() {
    let fields: String = (0..9).map(|i| format!("  f{i}: U32,\n")).collect();
    let writes = |n: usize| (0..n).map(|i| format!("  x.f{i} = 1\n")).collect::<String>();
    let src = format!(
        "pub struct N {{\n{fields}}}\npub fn w8(inout x: N) {{\n{}}}\npub fn w9(inout x: N) {{\n{}}}\n",
        writes(8),
        writes(9)
    );
    let m = core(&src);
    assert_eq!(of(&m, "w8", 0), (0..8).map(|i| vec![Field(i)]).collect::<Vec<_>>());
    assert_eq!(of(&m, "w9", 0), [WHOLE.to_vec()]);
}

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn unit() -> Expr {
    Expr::new(Types::UNIT, sp(), ExprKind::Lit(Lit::Unit))
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn def(name: &str, params: Vec<Param>, locals: Vec<Local>, stmts: Vec<Stmt>) -> FnDef {
    FnDef {
        env: 0,
        wrapper: false,
        name: name.into(),
        params,
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals,
        body: Some(Block { stmts, value: Some(Box::new(unit())) }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    }
}

/// `t.<i>` of the local 0, of type `(U32, U32)`.
fn field(i: u32) -> Place {
    Place::Field(Box::new(Place::Local(LocalId(0))), i)
}

/// A Core made by hand of `(U32, U32)` parameters `t`: `g(inout t)` writes
/// `t.1` through an alias, `c(inout t)` calls `g(inout t)`, `f(inout t)`
/// names `t.1`, calls `w(inout t)` (which writes `t.<at>`) and reads its
/// alias, and the last, `h(inout t, inout k)`, writes through a local of a
/// view, `t.0` and a local of a value (a Core V-29 alone reads).
fn by_hand(at: u32) -> Module {
    let mut m = Module::default();
    let pair = m.tys.intern(TyKind::Tuple(vec![Types::U32, Types::U32].into_boxed_slice()));
    let span = m.tys.intern(TyKind::Span(Types::U32));
    let t = Param { local: LocalId(0), mode: Mode::Inout, ty: pair };
    let alias = |name: &str, write| Local { name: name.into(), ty: Types::U32, kind: LocalKind::Alias { write } };
    let one = || Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(1)));
    let pass = |g: u32| {
        let arg = Arg { mode: Mode::Inout, expr: Expr::new(pair, sp(), ExprKind::Local(LocalId(0))) };
        st(StmtKind::Expr(Expr::new(
            Types::UNIT,
            sp(),
            ExprKind::Call { callee: Callee::Fn(FnId(g)), args: vec![arg] },
        )))
    };
    let (u, tl) = (LocalId(1), Local::value("t", pair));
    let g = vec![st(StmtKind::Alias(u, field(1))), st(StmtKind::Assign(Place::Local(u), one()))];
    m.fns.push(def("g", vec![t.clone()], vec![tl.clone(), alias("u", true)], g));
    m.fns.push(def("c", vec![t.clone()], vec![tl.clone()], vec![pass(0)]));
    let w = vec![st(StmtKind::Assign(field(at), one()))];
    m.fns.push(def("w", vec![t.clone()], vec![tl.clone()], w));
    let (r, x) = (LocalId(1), LocalId(2));
    let read = Expr::new(Types::U32, sp(), ExprKind::Local(r));
    let f = vec![st(StmtKind::Alias(r, field(1))), pass(2), st(StmtKind::Let(x, read))];
    m.fns.push(def("f", vec![t.clone()], vec![tl.clone(), alias("r", false), Local::value("x", Types::U32)], f));
    let (k, v) = (Param { local: LocalId(1), mode: Mode::Inout, ty: Types::U32 }, LocalId(2));
    let elem = Place::Index(Box::new(Place::Local(v)), Box::new(one()), sp(), Bounds::Checked);
    let y = LocalId(3);
    let view = m.leaf(span, sp());
    let h = vec![
        st(StmtKind::Let(v, view)),
        st(StmtKind::Assign(elem, one())),
        st(StmtKind::Assign(field(0), one())),
        st(StmtKind::Let(y, one())),
        st(StmtKind::Assign(Place::Local(y), one())),
    ];
    let locals =
        vec![tl.clone(), Local::value("k", Types::U32), Local::value("v", span), Local::value("y", Types::U32)];
    m.fns.push(def("h", vec![t.clone(), k], locals, h));
    m.fill_all_facts();
    m
}

/// Of a Core made by hand: a write through an alias is at the place it
/// names, a call of a parameter gives its callee's table, a function of no
/// body (`target`) is written whole, and a write through a local of a view
/// makes every `inout` parameter whole, though a write to a local of a
/// value follows it; so does an `inout` argument not of the forms that write
/// places.
#[test]
fn an_alias_a_call_and_a_view_of_a_core_made_by_hand() {
    let mut m = by_hand(0);
    m.writes = module(&m);
    assert_eq!(m.writes.of(FnId(0), 0), [vec![Field(1)]]);
    assert_eq!(m.writes.of(FnId(1), 0), [vec![Field(1)]]);
    let mut odd = m.clone();
    let leaf = odd.leaf(odd.fns[1].params[0].ty, sp());
    let Some(StmtKind::Expr(Expr { kind: ExprKind::Call { args, .. }, .. })) =
        odd.fns[1].body.as_mut().map(|b| &mut b.stmts[0].kind)
    else {
        panic!("the call of `c`")
    };
    args[0].expr = leaf;
    assert_eq!(module(&odd).of(FnId(1), 0), [WHOLE.to_vec()]);
    assert_eq!(
        (m.writes.of(FnId(4), 0), m.writes.of(FnId(4), 1)),
        ([WHOLE.to_vec()].as_slice(), [WHOLE.to_vec()].as_slice())
    );
    m.fns[0].body = None;
    m.writes = module(&m);
    assert_eq!(
        (m.writes.of(FnId(0), 0), m.writes.of(FnId(1), 0)),
        ([WHOLE.to_vec()].as_slice(), [WHOLE.to_vec()].as_slice())
    );
}

/// V-21 reads the table: an alias of `t.1` used after a call that writes
/// `t.0` is not lost, one used after a call that writes `t.1` is, and so is
/// any of a Core without the table (the callee is written whole).
#[test]
fn v21_reads_what_the_callee_writes_in_its_table() {
    let ok = |at| {
        let mut m = by_hand(at);
        m.fns.pop();
        m.writes = module(&m);
        m
    };
    let mut m = ok(0);
    verify(&m).expect("an alias of `t.1` after a call that writes `t.0`");
    m.writes = Default::default();
    let lost = "the alias 1 used after a place it names was written not through it";
    let err = verify(&m).expect_err("a callee of no table");
    assert!(err.rule == Rule::V21 && err.message.contains(lost) && err.fn_name == "f", "{err}");
    let err = verify(&ok(1)).expect_err("an alias of `t.1` after a call that writes `t.1`");
    assert!(err.rule == Rule::V21 && err.message.contains(lost), "{err}");
}

/// V-29 compares each write with the table, not the places folded: a body
/// that writes `x.0.0` to `x.0.8` and then `x.0` (the order the
/// normalization makes of `x.a = h(f(inout x.a.b1), …)`, more than eight
/// places) keeps to the table `[[0]]` its writes in the other order made.
#[test]
fn v29_does_not_fold_the_places_it_compares() {
    let mut m = Module::default();
    let nine = m.tys.intern(TyKind::Tuple(vec![Types::U32; 9].into_boxed_slice()));
    let x = m.tys.intern(TyKind::Tuple(vec![nine, Types::U32].into_boxed_slice()));
    let one = || Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(1)));
    let mut body: Vec<_> = (0..9).map(|i| st(StmtKind::Assign(Place::Field(Box::new(field(0)), i), one()))).collect();
    body.push(st(StmtKind::Assign(field(0), m.leaf(nine, sp()))));
    let param = Param { local: LocalId(0), mode: Mode::Inout, ty: x };
    m.fns.push(def("g", vec![param], vec![Local::value("x", x)], body));
    m.fill_all_facts();
    m.writes = crate::writes::Writes(vec![vec![vec![vec![Field(0)]]]]);
    assert_eq!(check(&m, FnId(0), &alias::table(&m.fns[0], &m.tys)), Ok(()));
    m.writes = module(&m);
    assert_eq!(m.writes.of(FnId(0), 0), [WHOLE.to_vec()], "more than eight places made");
}

/// V-29 of a Core made by hand: a body that writes more than its table, by
/// an `Assign` through an alias, a call, or a local of a view, breaks it.
#[test]
fn v29_a_body_of_a_core_made_by_hand_keeps_to_its_table() {
    let mut m = by_hand(0);
    m.writes = module(&m);
    let views = |f: &FnDef| alias::with_views(f, &m.tys, &|t| m.facts(t).views);
    for g in 0..m.fns.len() {
        assert_eq!(check(&m, FnId(g as u32), &views(&m.fns[g])), Ok(()), "{}", m.fns[g].name);
    }
    let narrow = |m: &mut Module, g: usize, table: Vec<Vec<Vec<Step>>>| {
        let mut m2 = m.clone();
        m2.writes.0[g] = table;
        let t = alias::with_views(&m2.fns[g], &m2.tys, &|t| m2.facts(t).views);
        check(&m2, FnId(g as u32), &t).expect_err("a body out of its table")
    };
    assert!(narrow(&mut m, 0, vec![vec![]]).contains("the parameter 0 written at [Field(1)]"));
    assert!(narrow(&mut m, 1, vec![vec![vec![Field(0)]]]).contains("the parameter 0 written at [Field(1)]"));
    let msg = narrow(&mut m, 4, vec![vec![WHOLE.to_vec()], vec![vec![Field(0)]]]);
    assert!(msg.contains("the parameter 1 not whole"), "{msg}");
}

/// V-29 of a source lowered: a table narrower than what the body assigns,
/// than what a call writes, or than what a call back writes, breaks it;
/// tables that hold each other on a cycle keep to it, though narrower than
/// the whole the lowering made (no fixed point is sought).
#[test]
fn v29_a_body_writes_no_more_than_its_table() {
    let base = core(HEAD);
    verify(&base).expect("the tables the lowering made");
    let broken = |edit: &dyn Fn(&mut Module)| {
        let mut m = base.clone();
        edit(&mut m);
        verify(&m).map_err(|e| (e.rule, e.fn_name, e.message))
    };
    let err = broken(&|m| set(m, "two", vec![vec![], vec![WHOLE.to_vec()]])).expect_err("an `Assign` out of the table");
    assert_eq!((err.0, err.1.as_str()), (Rule::V29, "t.two"), "{}", err.2);
    let err = broken(&|m| set(m, "two", vec![vec![vec![Field(1)]], vec![]])).expect_err("a second parameter out of it");
    assert!(err.0 == Rule::V29 && err.2.contains("the parameter 1 written at []"), "{}", err.2);
    let err = broken(&|m| set(m, "outer", vec![vec![]])).expect_err("a call not given");
    assert_eq!((err.0, err.1.as_str()), (Rule::V29, "t.outer"), "{}", err.2);
    let err = broken(&|m| set(m, "set_a", vec![vec![vec![Field(1)]]])).expect_err("a callee narrower than its body");
    assert_eq!((err.0, err.1.as_str()), (Rule::V29, "t.set_a"), "{}", err.2);
    let both = vec![vec![vec![Field(1)]], vec![WHOLE.to_vec()]];
    broken(&|m| (set(m, "m1", both.clone()), set(m, "m2", both.clone())).1)
        .expect("a cycle of tables that hold each other");
    let err = broken(&|m| (set(m, "m1", vec![vec![], vec![WHOLE.to_vec()]]), set(m, "m2", both.clone())).1)
        .expect_err("a call back not given");
    assert_eq!((err.0, err.1.as_str()), (Rule::V29, "t.m1"), "{}", err.2);
}

/// The normalization leaves a sibling a callee does not write, which V-21
/// then sees used after the call (`(s.ws[i], bump(inout k), ev(inout s))`):
/// both read the one table, so the Core lowers and verifies.
#[test]
fn a_sibling_left_by_the_table_is_used_after_the_call() {
    let src = format!(
        "{HEAD}pub struct S {{\n  ws: [P; 2],\n  n: U32,\n}}\npub fn ev(inout s: S) -> U32 {{\n  s.n = s.n + 1\n  s.n\n}}\npub fn bump(inout k: U32) -> U32 {{\n  k = k + 1\n  k\n}}\npub fn f(s0: S, i: U32) -> U32 {{\n  var s = s0\n  var k: U32 = 0\n  let t = (s.ws[i], bump(inout k), ev(inout s))\n  t.0.a + t.1 + t.2\n}}\n"
    );
    let m = core(&src);
    let text = crate::dump_item(&m, "t.f");
    assert!(text.contains("  alias __r: t.P = s.0[i]\n") && !text.contains(": t.P = __r"), "{text}");
    assert!(text.contains(": U32 = t.ev(inout s)\n  let t: (t.P, U32, U32) = (__r, "), "{text}");
}
