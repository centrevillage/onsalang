//! W8-05 U3f: what a local of a view views, one record of the table
//! (`alias::Table::record`) that the normalization makes of the statements
//! it puts out and the verifier of the same statements: the places of the
//! value, each whole, read where a path's root is the local
//! (`paths::resolved`). (DST) and V-13 read it by `paths::built_reads`: a
//! value made where it is assigned is made in a `let __t` first when a
//! view it reads may view the place, and only then.

use onsa_diag::{FileId, Span};

use crate::alias::{Table, with_views};
use crate::ir::*;
use crate::paths::{self, Path, Step};
use crate::walk::{Child, Eval, Role};

const HEAD: &str = "pub flow pair(l: U32 at sample, r: U32 at sample) -> U32 at sample {
  l + r
}
pub enum Sel {
  A,
  B,
  C,
}
pub struct Z {
  xs: [U32; 4],
  ys: [U32; 4],
}
fn sel(t: U32) -> Sel {
  if t == 0 { Sel.A } else if t == 1 { Sel.B } else { Sel.C }
}
fn mk2(xs: Span[U32]) -> [U32; 4] {
  [xs[1], xs[0], 1, 2]
}
fn mkin(i: pair.In) -> [U32; 4] {
  [i.r[1], i.r[0], i.l[1], i.l[0]]
}
fn mkpl(xs: [Span[U32]; 2]) -> [U32; 4] {
  [xs[1][1], xs[1][0], xs[0][1], xs[0][0]]
}
fn mk2p(p: [U32; 2], k: U32) -> [U32; 2] {
  [p[1] + k, p[0] + k]
}
fn mk3(xs: Span[U32], k: U32) -> [U32; 4] {
  [xs[1] + k, xs[0] + k, 1, 2]
}
fn id2(p: [U32; 2]) -> U32 {
  p[0] * 10 + p[1]
}
fn bump(inout n: U32) -> U32 {
  n = n + 1
  n
}
fn put3(inout cs: [Span[U32]; 3], v: U32) -> U32 {
  cs[0][0] = v
  v
}
";

/// The Core of `t.<name>` of `src` after [`HEAD`], `__t@4` as `__t`.
fn core_of(src: &str, name: &str) -> String {
    let m = super::core(&format!("{HEAD}{src}"));
    let d = crate::dump::dump_item(&m, &format!("t.{name}"));
    let mut out = String::with_capacity(d.len());
    let mut it = d.chars().peekable();
    while let Some(c) = it.next() {
        out.push(c);
        if out.ends_with("__t") && it.peek() == Some(&'@') {
            it.next();
            while it.peek().is_some_and(|c| c.is_ascii_digit()) {
                it.next();
            }
        }
    }
    out
}

/// No view the value reads views the place (W8-05 U3/b F1, F3; a view of
/// a parameter is of its own place, of an `if`, a `match` and a block of
/// it what they view, of a literal its views): the call is made in it.
#[test]
fn a_view_apart_from_the_place_makes_no_temporary() {
    for (f, line) in [
        (
            "fn f(xs: Span[U32]) -> [U32; 4] {\n  var r: [U32; 4] = [0; 4]\n  let v = xs\n  r = mk2(v)\n  r\n}",
            "r = t.mk2(v)",
        ),
        (
            "fn f(inout s: [U32; 4], e: [U32; 4], c: U32) {\n  s = mk2(if c == 1 { e.slice(0, 2) } else { e.slice(2, 4) })\n}",
            "s = t.mk2(__t)",
        ),
        (
            "fn f(inout s: [U32; 4], e: [U32; 4], c: U32) {\n  s = mk2(match sel(c) { Sel.A => e.slice(0, 2), Sel.B => e.slice(1, 3), Sel.C => e.slice(2, 4) })\n}",
            "s = t.mk2(__t)",
        ),
        (
            "fn f(xs: Span[U32]) -> [U32; 4] {\n  var r: [U32; 4] = [0; 4]\n  let w = { xs }\n  r = mk2(w)\n  r\n}",
            "r = t.mk2(w)",
        ),
        (
            "fn f(xs: Span[U32]) -> [U32; 4] {\n  var r: [U32; 4] = [0; 4]\n  let w = { { xs } }\n  r = mk2(w)\n  r\n}",
            "r = t.mk2(w)",
        ),
        (
            "fn f(xs: Span[U32]) -> [U32; 4] {\n  var r: [U32; 4] = [0; 4]\n  let v = { xs }\n  let w = { v }\n  r = mk2(w)\n  r\n}",
            "r = t.mk2(w)",
        ),
        (
            "fn f(i: pair.In) -> [U32; 4] {\n  var r: [U32; 4] = [0; 4]\n  let k = { i }\n  r = mkin(k)\n  r\n}",
            "r = t.mkin(k)",
        ),
        (
            "fn f(ps: [Span[U32]; 2]) -> [U32; 4] {\n  var r: [U32; 4] = [0; 4]\n  let q = { ps }\n  r = mkpl(q)\n  r\n}",
            "r = t.mkpl(q)",
        ),
        (
            "fn f(x: U32) -> U32 {\n  var z = Z { xs: [x, 1, 2, 3], ys: [0; 4] }\n  z.ys = mkin(pair.In { l: z.xs.slice(0, 2), r: z.xs.slice(2, 4) })\n  z.ys[0]\n}",
            "z.1 = t.mkin(__t)",
        ),
    ] {
        let core = core_of(f, "f");
        assert!(core.lines().any(|l| l.trim() == line), "{line}:\n{core}");
    }
    // An alias in a block of an argument, which the head of the call reads before the
    // block is flattened: what it names is known there (the table of the aliases of the body).
    let f = "fn f(inout g: [[U32; 3]; 3], inout h: [[[U32; 3]; 3]; 3], k: U32) {\n  g[2][k % 3] = put3(inout h[k % 3], 5)\n}";
    let core = core_of(f, "f");
    assert!(core.lines().any(|l| l.trim().starts_with("g[known 2:U32][known (k % 3:U32)] = t.put3(")), "{core}");
}

/// A view the value reads may view the place (W8-05 U3/b F2; of an `if` in
/// a literal of views, of an element of an `if` of views, of a slice of
/// one, of one in a literal): the value is made in a `let __t` first.
#[test]
fn a_view_that_may_view_the_place_makes_a_temporary() {
    let both = "  var a = [x, 1, 2, 3]\n  let b = [x, 5, 6, 7]\n";
    let rows = "  var a = [[x, 1], [2, 3]]\n  let b = [[x, 5], [6, 7]]\n  var n: U32 = 0\n";
    let fns = [
        format!(
            "{both}  a = mkin(pair.In {{ l: if c == 1 {{ b.slice(1, 3) }} else {{ a.slice(2, 4) }}, r: b.slice(1, 3) }})"
        ),
        format!(
            "{both}  a = mkin(pair.In {{ l: b.slice(1, 3), r: if c == 1 {{ b.slice(1, 3) }} else {{ a.slice(2, 4) }} }})"
        ),
        format!("{both}  a = mkpl([if c == 1 {{ b.slice(0, 2) }} else {{ a.slice(0, 2) }}, b.slice(2, 4)])"),
        format!(
            "{both}  a = mkin(pair.In {{ l: match sel(c) {{ Sel.A => a.slice(0, 2), Sel.B => b.slice(0, 2), Sel.C => b.slice(2, 4) }}, r: b.slice(2, 4) }})"
        ),
        format!("{both}  a = mk3((if c == 1 {{ a.slice(0, 4) }} else {{ b.slice(0, 4) }}).slice(1, 3), bump(inout n))"),
        format!("{rows}  a[0] = mk2p((if c == 1 {{ a.slice(0, 1) }} else {{ b.slice(0, 1) }})[0], bump(inout n))"),
        format!("{rows}  a[0] = [5, id2((if c == 1 {{ a.slice(0, 1) }} else {{ b.slice(0, 1) }})[0])]"),
    ];
    for body in fns {
        let n = if body.contains("var n") { "" } else { "  var n: U32 = 0\n" };
        let f = format!("fn f(x: U32, c: U32) -> U32 {{\n{n}{body}\n  n\n}}");
        let core = core_of(&f, "f");
        let made = |l: &str| l.trim().strip_suffix(" = __t").is_some_and(|d| d == "a" || d == "a[known 0:U32]");
        assert!(core.lines().any(made), "{f}\n{core}");
    }
}

/// The locals of `t.rec`, by name, and the table the verifier makes of it.
fn records(body: &str) -> (Vec<(String, LocalId, CTy)>, Table) {
    let m = super::core(&format!(
        "{HEAD}fn rec(xs: Span[U32], ys: Span[U32], i: pair.In, p: Z, c: U32) -> U32 {{\n{body}\n}}"
    ));
    let f = m.fns.iter().find(|f| f.name == "t.rec").expect("t.rec");
    let locals = f.locals.iter().enumerate().map(|(k, l)| (l.name.clone(), LocalId(k as u32), l.ty)).collect();
    (locals, with_views(f, &m.tys, &|t| m.facts(t).views))
}

/// What each local of a view views, as a `Let` of it records (W8-05 U3f,
/// 1b): of a place, a block, an `if`, a `match`, each tail; of another
/// view, what it views; of a span of one place, that place, which a step of
/// it is a step of (`viewed`); of a literal of views made by the
/// normalization (an `In`, a planar array), each of its views. A
/// parameter views its own place.
#[test]
fn a_let_of_a_view_records_what_it_views() {
    let body = "  let v = xs
  let w = { ys }
  let s = xs.slice(1, 3)
  let e = if c == 1 { xs } else { ys.slice(0, 1) }
  let h = match sel(c) { Sel.A => xs, Sel.B => xs.slice(0, 1), Sel.C => ys }
  let u = { v }
  let k = i
  let q = s.slice(0, 1)
  let g = p.ys.slice(0, 2)
  let o = mkin(pair.In { l: if c == 1 { xs } else { ys }, r: ys })
  let l = mkpl([if c == 1 { xs } else { p.xs.slice(0, 2) }, xs])
  mk2(v)[0] + mk2(w)[0] + mk2(s)[0] + mk2(e)[0] + mk2(h)[0] + mk2(u)[0] + mkin(k)[0] + mk2(q)[0] + mk2(g)[0] + o[0] + l[0]";
    let (locals, t) = records(body);
    let id = |name: &str| locals.iter().find(|l| l.0 == name).expect(name).1;
    let of = |name: &str, steps: Vec<Step>| Some(Path { root: id(name), steps });
    let (xs, ys, i, p_ys, p_xs) = (
        of("xs", vec![]),
        of("ys", vec![]),
        of("i", vec![]),
        of("p", vec![Step::Field(1)]),
        of("p", vec![Step::Field(0)]),
    );
    let views = |name: &str| t.views(id(name)).map(|v| v.to_vec());
    for (name, want) in [
        ("v", vec![xs.clone()]),
        ("w", vec![ys.clone()]),
        ("s", vec![xs.clone()]),
        ("e", vec![xs.clone(), ys.clone()]),
        ("h", vec![xs.clone(), ys.clone()]),
        ("u", vec![xs.clone()]),
        ("k", vec![i.clone()]),
        ("q", vec![xs.clone()]),
        ("g", vec![p_ys.clone()]),
    ] {
        assert_eq!(views(name), Some(want), "{name}");
    }
    // A step of a span of one place is a step of that place; of a value of a place, of no span, of none.
    assert_eq!((t.viewed(id("s")), t.viewed(id("q")), t.viewed(id("g"))), (xs.as_ref(), xs.as_ref(), p_ys.as_ref()));
    assert_eq!((t.viewed(id("v")), t.viewed(id("e"))), (None, None));
    // A parameter records nothing: it views its own place.
    assert_eq!((t.views(id("xs")), t.views(id("i"))), (None, None));
    // The literals the normalization makes, each `let __t` of a type of a view.
    let mut made: Vec<_> = locals.iter().filter(|l| l.0 == "__t").filter_map(|l| t.views(l.1)).collect();
    made.sort_by_key(|v| v.len());
    assert!(made.contains(&&[xs.clone(), ys.clone()][..]), "{made:?}");
    assert!(made.contains(&&[xs.clone(), p_xs.clone()][..]), "{made:?}");
}

/// The empty table (V-30's reading of the locals defined in the value,
/// W8-05 U3/fix e8) knows no local of a view: a path of one is its own;
/// the table of the function reads the places it views.
#[test]
fn a_view_no_table_defines_reads_itself() {
    let (locals, t) = records("  let w = { xs }\n  mk2(w)[0]");
    let w = locals.iter().find(|l| l.0 == "w").expect("w");
    let read = |t: &Table| {
        let (e, mut got) = (Expr::new(w.2, sp(), ExprKind::Local(w.1)), Vec::new());
        paths::reads(t, Child::Expr(&e, Eval::Always, Role::Read), &Types::default(), &|ty| ty == w.2, &mut |p| {
            got.push(p)
        });
        got
    };
    let xs = locals.iter().find(|l| l.0 == "xs").expect("xs").1;
    assert_eq!(read(&Table::default()), [Some(Path { root: w.1, steps: Vec::new() })]);
    assert_eq!(read(&t), [Some(Path { root: xs, steps: Vec::new() })]);
}

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

/// The table of the `Let`s `values` of locals of a view (of `Bool` here), in turn.
fn by_hand(values: Vec<(u32, Expr)>) -> Table {
    let mut t = Table::default();
    let views = |ty| ty == Types::BOOL;
    for (l, e) in values {
        t.record(&Stmt { span: sp(), kind: StmtKind::Let(LocalId(l), e) }, &Types::default(), &views);
    }
    t
}

fn view(kind: ExprKind) -> Expr {
    Expr::new(Types::BOOL, sp(), kind)
}

fn span_of(l: u32) -> Expr {
    view(ExprKind::SpanOf(Box::new(Expr::new(Types::U32, sp(), ExprKind::Local(LocalId(l))))))
}

fn slice_of(v: u32) -> Expr {
    let arg = |expr| Arg { mode: Mode::Borrow, expr };
    let n = |v| Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(v)));
    let args = vec![arg(view(ExprKind::Local(LocalId(v)))), arg(n(0)), arg(n(1))];
    view(ExprKind::Prim { prim: crate::prim::Prim::Slice, args })
}

/// A `match` of views of `places`, one arm each.
fn either(places: impl Iterator<Item = u32>) -> Expr {
    let scrutinee = Box::new(Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(0))));
    let arms = places.map(|l| (l, Block { stmts: Vec::new(), value: Some(Box::new(span_of(l))) })).collect();
    view(ExprKind::Switch { scrutinee, arms, default: None })
}

/// What a local of a view views is at most 8 places, more is of no known
/// place (`None`, which meets every place); a `Let` again of a local, of
/// itself or of a view of it, takes what it viewed before, once (no local is
/// walked again: no cycle, W8-05 U3f).
#[test]
fn what_a_view_views_is_bounded_and_a_let_again_takes_it_once() {
    let root = |l| Some(Path { root: LocalId(l), steps: Vec::new() });
    let t = by_hand(vec![(20, either(0..8)), (21, either(0..9))]);
    assert_eq!(t.views(LocalId(20)).map(|v| v.len()), Some(8));
    assert_eq!(t.views(LocalId(21)), Some(&[None][..]));
    // `v = span(a); u = slice(v); v = slice(u); v = slice(v)`.
    let t = by_hand(vec![(10, span_of(0)), (11, slice_of(10)), (10, slice_of(11)), (10, slice_of(10))]);
    assert_eq!((t.views(LocalId(10)), t.viewed(LocalId(10))), (Some(&[root(0)][..]), root(0).as_ref()));
    // Of a view of no known place, none.
    let call = view(ExprKind::Call { callee: Callee::Fn(FnId(0)), args: Vec::new() });
    let t = by_hand(vec![(10, call), (11, slice_of(10))]);
    assert_eq!((t.views(LocalId(11)), t.viewed(LocalId(11))), (Some(&[None][..]), None));
}

/// Each `Assign` in `c`, given to `f`.
fn assigns(c: Child<'_>, f: &mut dyn FnMut(&Place, &Expr)) {
    use crate::walk::{Part, block_children, expr_children, stmt_children};
    match c {
        Child::Expr(x, ..) => expr_children(x, &mut |c| assigns(c, f)),
        Child::Block(b, ..) => block_children(b, Role::Read, &mut |p| match p {
            Part::Stmt(s) => {
                if let StmtKind::Assign(p, e) = &s.kind {
                    f(p, e);
                }
                stmt_children(s, &mut |c| assigns(c, f));
            }
            Part::Value(v, _) => assigns(Child::Expr(v, Eval::Always, Role::Read), f),
        }),
        Child::Place(..) => {}
    }
}

/// The net of the hole of W8-05 U3/b F2 (a local of a view of no record
/// read as its own place, which (DST) and V-13 agreed on): of the Core of
/// the cases of a destination the value reads, `paths::built_reads` of each
/// assignment gives no path whose root is a local of a view but a
/// parameter (one of a `Let` is read as what it views).
#[test]
fn what_a_value_made_in_place_reads_is_of_no_local_of_a_view() {
    let mut seen = 0;
    for src in [
        include_str!("../../../../tests/host/construct_overlap_c.onsa"),
        include_str!("../../../../tests/host/construct_overlap_calls_c.onsa"),
        include_str!("../../../../tests/host/construct_overlap_views_c.onsa"),
        include_str!("../../../../tests/spec/semantics/construct_overlap_move_values.onsa"),
    ] {
        let m = super::core(src);
        let views = |t| m.facts(t).views;
        for f in m.fns.iter().filter(|f| f.body.is_some()) {
            let t = with_views(f, &m.tys, &views);
            let param = |l: LocalId| f.params.iter().any(|p| p.local == l);
            let body = f.body.as_ref().expect("a body");
            assigns(Child::Block(body, crate::walk::Scope::Opens, Eval::Always), &mut |_, e| {
                paths::built_reads(&t, e, &m.tys, &views, &mut |r| {
                    let root = r.map(|r| r.root).filter(|&l| !param(l) && views(f.locals[l.0 as usize].ty));
                    assert_eq!(root, None, "{}: {}", f.name, crate::dump::dump_item(&m, &f.name));
                    seen += 1;
                });
            });
        }
    }
    // Most values that read their place are made in a `let __t` first: of the rest, 14 reads (W8-05 U3f).
    assert!(seen >= 10, "{seen}");
}
