//! W8-03 U6b: the paths of places (`paths.rs`) and whether two are
//! disjoint, by the rule of the checks (S-796): two roots, or two different
//! fields at the same step, part two places; a prefix and indices, of any
//! value, do not. A local of `LocalKind::Alias` is the place it names.
//! The paths read no type: every node here is a `U32`.

use onsa_diag::{FileId, Span};

use crate::alias::{Table, table};
use crate::ir::*;
use onsa_sema::overlap::Meet;

use crate::paths::{Path, Step, disjoint, meet};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

/// `xs`, `s` and `b`, values.
const XS: LocalId = LocalId(0);
const S: LocalId = LocalId(1);
const B: LocalId = LocalId(2);
/// `r`, the alias of `xs[1]`, and `q`, of `s.0` (`Alias` statements).
const R: LocalId = LocalId(3);
const Q: LocalId = LocalId(4);

fn x(kind: ExprKind) -> Expr {
    Expr::new(Types::U32, sp(), kind)
}

fn n(v: i128) -> Expr {
    x(ExprKind::Lit(Lit::Int(v)))
}

fn local(l: LocalId) -> Expr {
    x(ExprKind::Local(l))
}

fn field(base: Expr, index: u32) -> Expr {
    x(ExprKind::Field { base: Box::new(base), index })
}

fn index(base: Expr, i: Expr) -> Expr {
    x(ExprKind::Index { base: Box::new(base), index: Box::new(i), bounds: Bounds::Checked })
}

/// The table of a function whose body names `r = xs[1]` and `q = s.0`.
fn aliases() -> Table {
    let of = |name: &str, write| Local { name: name.into(), ty: Types::U32, kind: LocalKind::Alias { write } };
    let locals = vec![
        Local::value("xs", Types::U32),
        Local::value("s", Types::U32),
        Local::value("b", Types::U32),
        of("r", true),
        of("q", false),
    ];
    let row = Place::Index(Box::new(Place::Local(XS)), Box::new(n(1)), sp(), Bounds::Checked);
    let stmts = [StmtKind::Alias(R, row), StmtKind::Alias(Q, Place::Field(Box::new(Place::Local(S)), 0))];
    let f = FnDef {
        env: 0,
        wrapper: false,
        name: "g".into(),
        params: Vec::new(),
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals,
        body: Some(Block { stmts: stmts.into_iter().map(|kind| Stmt { span: sp(), kind }).collect(), value: None }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    };
    table(&f, &Types::default())
}

/// The path of the place expression `e`, the same as of its place.
fn path(e: &Expr) -> Path {
    let t = aliases();
    let p = Path::of_expr(&t, e).and_then(Path::one).expect("a place of one path");
    assert_eq!(
        Path::of_place(&t, &e.as_place().expect("a place")),
        vec![p.clone()],
        "of the expression and of its place"
    );
    p
}

/// Whether `a` and `b` are disjoint, the same both ways.
fn apart(a: &Expr, b: &Expr) -> bool {
    let (a, b) = (path(a), path(b));
    assert_eq!(disjoint(&a, &b), disjoint(&b, &a), "{a:?} {b:?}");
    disjoint(&a, &b)
}

#[test]
fn the_path_of_a_place_is_its_root_and_its_steps_outermost_last() {
    let e = field(index(field(local(S), 2), local(B)), 1);
    assert_eq!(path(&e), Path { root: S, steps: vec![Step::Field(2), Step::Index, Step::Field(1)] });
    assert_eq!(path(&local(B)), Path { root: B, steps: Vec::new() });
}

/// An expression of no local at the bottom of its chain has no path; a
/// view adds no step, so `span(xs)` is of `xs` (W8-03 C4b3).
#[test]
fn an_expression_that_is_no_place_has_no_path() {
    let t = aliases();
    let call = x(ExprKind::Call { callee: Callee::Fn(FnId(0)), args: Vec::new() });
    for e in [n(1), field(call.clone(), 0), index(call, n(0))] {
        assert_eq!(Path::of_expr(&t, &e), None, "{e:?}");
    }
    let span = x(ExprKind::SpanOf(Box::new(local(XS))));
    assert_eq!(Path::of_expr(&t, &span), Some(vec![Path { root: XS, steps: Vec::new() }]));
}

/// W8-03 C4b3: the base of each link of a chain (`paths::link`) is its
/// first child, of `Role::Base` but of a slice, its first argument; any
/// other form is no link.
#[test]
fn the_base_of_a_link_is_its_first_child() {
    use crate::paths::base;
    use crate::walk::{Child, Role, expr_children};
    let call = |prim| x(ExprKind::Prim { prim, args: vec![Arg { mode: Mode::Borrow, expr: local(XS) }; 3] });
    let links = [
        field(local(S), 0),
        index(local(XS), n(0)),
        x(ExprKind::SpanOf(Box::new(local(XS)))),
        x(ExprKind::Tag(Box::new(local(S)))),
        x(ExprKind::Payload { base: Box::new(local(S)), tag: 0, index: 0 }),
    ];
    for e in &links {
        let mut role_base = None;
        expr_children(e, &mut |c| {
            if let Child::Expr(b, _, Role::Base) = c {
                role_base = Some(b);
            }
        });
        let (b, rb) = (base(e).expect("a link"), role_base.expect("a base"));
        assert!(std::ptr::eq(b, rb), "{e:?}");
    }
    let slice = call(crate::prim::Prim::Slice);
    let ExprKind::Prim { args, .. } = &slice.kind else { unreachable!() };
    assert!(std::ptr::eq(base(&slice).expect("a link"), &args[0].expr));
    for e in [
        local(XS),
        n(1),
        call(crate::prim::Prim::Fill),
        x(ExprKind::Call { callee: Callee::Fn(FnId(0)), args: Vec::new() }),
    ] {
        assert!(base(&e).is_none(), "{e:?}");
    }
}

#[test]
fn places_of_two_roots_are_disjoint() {
    assert!(apart(&local(S), &local(B)));
    assert!(apart(&field(local(S), 0), &field(local(B), 0)));
    assert!(apart(&index(local(XS), n(0)), &index(local(S), n(0))));
}

#[test]
fn two_fields_of_one_root_are_disjoint_and_one_field_is_not() {
    assert!(apart(&field(local(S), 0), &field(local(S), 1)));
    assert!(apart(&field(field(local(S), 0), 1), &field(field(local(S), 0), 2)), "at the second step");
    assert!(!apart(&field(local(S), 0), &field(local(S), 0)));
    assert!(!apart(&field(field(local(S), 0), 1), &field(field(local(S), 0), 1)));
}

#[test]
fn a_place_and_a_prefix_of_it_overlap() {
    assert!(!apart(&local(S), &field(local(S), 0)));
    assert!(!apart(&field(local(S), 0), &index(field(local(S), 0), n(3))));
    assert!(!apart(&local(XS), &field(index(local(XS), n(0)), 1)));
}

/// S-796: an index is the same as any other, two literals of different
/// values too; two fields past them part the places.
#[test]
fn indices_of_any_value_overlap() {
    assert!(!apart(&index(local(XS), n(0)), &index(local(XS), n(1))), "two literals");
    assert!(!apart(&index(local(XS), local(B)), &index(local(XS), n(1))));
    assert!(!apart(&field(index(local(XS), n(0)), 1), &field(index(local(XS), n(1)), 1)));
    assert!(apart(&field(index(local(XS), n(0)), 1), &field(index(local(XS), n(1)), 2)), "fields past the index");
}

/// W8-04 U1: a step of a payload (`Step::Payload`, of an expression and of
/// a place alike): two fields of one variant are disjoint, the payloads of
/// two variants are not (the members of a C union), nor a payload and its
/// base.
#[test]
fn fields_of_one_variant_are_disjoint_and_two_variants_overlap() {
    let t = aliases();
    let of = |tag, i| {
        let e = x(ExprKind::Payload { base: Box::new(local(S)), tag, index: i });
        let p = Path::of_expr(&t, &e).expect("a place");
        assert_eq!(Path::of_place(&t, &Place::Payload(Box::new(Place::Local(S)), tag, i)), p);
        Path::one(p).expect("one path")
    };
    let apart = |a: &Path, b: &Path| {
        assert_eq!(disjoint(a, b), disjoint(b, a), "{a:?} {b:?}");
        disjoint(a, b)
    };
    assert_eq!(of(1, 0), Path { root: S, steps: vec![Step::Payload(1, 0)] });
    assert!(apart(&of(1, 0), &of(1, 1)), "two fields of one variant");
    assert!(!apart(&of(1, 0), &of(1, 0)));
    assert!(!apart(&of(1, 0), &of(2, 0)), "two variants");
    assert!(!apart(&of(1, 0), &of(2, 1)), "two variants, two fields");
    assert!(!apart(&of(1, 0), &Path { root: S, steps: Vec::new() }), "the base");
    let past = |tag, f| {
        let mut p = of(tag, 0);
        p.steps.push(Step::Field(f));
        p
    };
    assert!(apart(&past(1, 0), &past(1, 1)), "two fields of one payload");
    assert!(!apart(&past(1, 0), &past(2, 0)), "a field of two variants");
}

/// W8-05 U2: `disjoint` reads the relation of two steps (`paths::meet`)
/// alone, of every pair of steps: places of one step each are disjoint when
/// the steps are apart, and then with two different fields always (no step
/// of Core is over).
#[test]
fn disjoint_reads_the_relation_of_steps() {
    let steps =
        [Step::Field(0), Step::Field(1), Step::Index, Step::Payload(0, 0), Step::Payload(0, 1), Step::Payload(1, 0)];
    let p = |s: &[Step]| Path { root: S, steps: s.to_vec() };
    for x in steps {
        for y in steps {
            let m = meet(x, y);
            assert_ne!(m, Meet::Over, "{x:?} {y:?}");
            assert_eq!(disjoint(&p(&[x]), &p(&[y])), m == Meet::Apart, "{x:?} {y:?}");
            assert!(disjoint(&p(&[x, Step::Field(0)]), &p(&[y, Step::Field(1)])), "{x:?} {y:?} then two fields");
        }
    }
}

/// `r` names `xs[1]` and `q` names `s.0`: a place through one is the place
/// it names.
#[test]
fn a_place_through_an_alias_is_the_place_it_names() {
    assert_eq!(path(&index(local(R), n(0))), Path { root: XS, steps: vec![Step::Index, Step::Index] });
    assert_eq!(path(&field(local(Q), 3)), Path { root: S, steps: vec![Step::Field(0), Step::Field(3)] });
    assert!(!apart(&index(local(R), n(0)), &index(local(XS), n(0))), "`r[0]` and `xs[0]`");
    assert!(!apart(&local(R), &local(XS)));
    assert!(!apart(&local(Q), &local(S)), "`q` and its root");
    assert!(!apart(&local(Q), &field(local(S), 0)));
    assert!(apart(&local(Q), &field(local(S), 1)), "`q` is `s.0`, apart from `s.1`");
    assert!(apart(&local(R), &local(Q)), "two roots under the aliases");
}

/// A function `g` of the locals `xs`, `s`, `b` (values) and of `lets`, each
/// a local of its type and its `Let`, in order.
fn with_lets(lets: Vec<(&str, Expr)>) -> FnDef {
    let mut locals = vec![Local::value("xs", Types::U32), Local::value("s", Types::U32), Local::value("b", Types::U32)];
    let mut stmts = Vec::new();
    for (name, e) in lets {
        let l = locals.iter().position(|l| l.name == name).unwrap_or_else(|| {
            locals.push(Local::value(name, e.ty));
            locals.len() - 1
        });
        stmts.push(Stmt { span: sp(), kind: StmtKind::Let(LocalId(l as u32), e) });
    }
    FnDef {
        env: 0,
        wrapper: false,
        name: "g".into(),
        params: Vec::new(),
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals,
        body: Some(Block { stmts, value: None }),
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

/// W8-03 C4b3 (`Table::viewed`, memo 2.5): a `Let` of a span of one place
/// views it, and a slice of that span too (its path taken, not walked
/// again); a `Let` of a literal of one span is no span (a step of it is no
/// step of the place); a `Let` again of the local, of no one place, leaves
/// it viewing none, and of no form, of no value.
#[test]
fn a_let_of_a_span_of_one_place_views_it() {
    use crate::alias::with_views;
    let mut tys = Types::default();
    let span = tys.intern(TyKind::Span(Types::U32));
    let spans = tys.intern(TyKind::Array(span, 1));
    let views = |t| t == span || t == spans;
    let of = |ty, kind| Expr::new(ty, sp(), kind);
    let span_of = |l| of(span, ExprKind::SpanOf(Box::new(local(l))));
    let arg = |expr| Arg { mode: Mode::Borrow, expr };
    let v = of(span, ExprKind::Local(LocalId(3)));
    let slice = of(span, ExprKind::Prim { prim: crate::prim::Prim::Slice, args: vec![arg(v), arg(n(0)), arg(n(1))] });
    let lets = vec![("v", span_of(XS)), ("u", slice), ("w", of(spans, ExprKind::Array(vec![span_of(B)])))];
    let t = with_views(&with_lets(lets.clone()), &tys, &views);
    let of_xs = Path { root: XS, steps: Vec::new() };
    assert_eq!((t.viewed(LocalId(3)), t.viewed(LocalId(4))), (Some(&of_xs), Some(&of_xs)));
    assert_eq!(t.viewed(LocalId(5)), None);
    let value = |l| Block { stmts: Vec::new(), value: Some(Box::new(span_of(l))) };
    let either = ExprKind::IfExpr { cond: Box::new(n(1)), then: value(XS), else_: value(B) };
    let t = with_views(&with_lets([lets.clone(), vec![("v", of(span, either))]].concat()), &tys, &views);
    assert_eq!((t.viewed(LocalId(3)), t.viewed(LocalId(4))), (None, Some(&of_xs)));
    // W8-03 C4d: of a `Let` again of no form, the value before is none (what
    // an `inout` of it writes is its own place).
    let t = with_views(&with_lets([lets, vec![("v", of(span, ExprKind::Local(LocalId(4))))]].concat()), &tys, &views);
    let (v, mut written) = (of(span, ExprKind::Local(LocalId(3))), Vec::new());
    crate::alias::written(&t, &v, &mut |p| written.push(matches!(p.kind, ExprKind::Local(LocalId(3)))));
    assert_eq!(written, [true]);
}

/// W8-03 C4b3: the bottom of a chain that is a value of a type that holds a
/// view, of no form whose values `paths::outermost` reads, is a place no
/// path knows (`None`), which meets every place; of a value of no view, the
/// chain reads nothing. No source makes one (E0710): a call here.
#[test]
fn a_chain_of_a_view_of_no_place_reads_no_known_place() {
    use crate::walk::{Child, Eval, Role};
    // Of a type of a view, the call; the index `b` is of none.
    let call = Expr::new(Types::BOOL, sp(), ExprKind::Call { callee: Callee::Fn(FnId(0)), args: Vec::new() });
    let e = field(index(call, local(B)), 0);
    let reads = |views: &dyn Fn(CTy) -> bool| {
        let mut got = Vec::new();
        crate::paths::reads(
            &aliases(),
            Child::Expr(&e, Eval::Always, Role::Read),
            &Types::default(),
            views,
            &mut |p| got.push(p),
        );
        got
    };
    let b = Some(Path { root: B, steps: Vec::new() });
    assert_eq!(reads(&|t| t == Types::BOOL), [None, b.clone()]);
    assert_eq!(reads(&|_| false), [b]);
}

/// W8-04 U2: a `Move` and a `Dup` read their place whole (through an alias,
/// the place it names), and the indices in it.
#[test]
fn a_move_and_a_dup_read_their_place() {
    use crate::walk::{Child, Eval, Role};
    let reads = |kind: ExprKind| {
        let (e, mut got) = (x(kind), Vec::new());
        crate::paths::reads(
            &aliases(),
            Child::Expr(&e, Eval::Always, Role::Read),
            &Types::default(),
            &|_| false,
            &mut |p| got.push(p),
        );
        got
    };
    let place = |e: &Expr| e.as_place().expect("a place");
    let (s0, row) = (field(local(S), 0), index(local(XS), local(B)));
    assert_eq!(reads(ExprKind::Move(place(&s0))), [Some(path(&s0))]);
    assert_eq!(reads(ExprKind::Dup(place(&local(Q)))), [Some(path(&s0))]);
    assert_eq!(reads(ExprKind::Dup(place(&row))), [Some(path(&row)), Some(path(&local(B)))]);
}
