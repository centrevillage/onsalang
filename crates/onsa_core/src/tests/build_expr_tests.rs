//! W8-07 U2: the `Build` of an array (`ExprKind::Build`), in a Core made by
//! hand (no lowering makes one yet): V-36, each rule broken alone; the
//! positions it may stand at in the normal form (V-09); the interval of its
//! variable (`bounds/`, V-25); what it reads while it is made
//! (`paths::built_reads`, (DST)); its name at a position of a tree; the
//! leaf of a value of the tests (`Module::leaf`). W8-07 U3: the `Build`
//! of `array.from_fn` at the places the normal form gives it.

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::verify::{Form, verify_form};
use crate::{Rule, VerifyError};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

/// The position of the node that breaks a rule.
fn at() -> Span {
    Span::new(FileId(0), 7, 9)
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: at(), kind }
}

fn u32_(n: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(n)))
}

fn local(l: LocalId, ty: CTy) -> Expr {
    Expr::new(ty, sp(), ExprKind::Local(l))
}

/// The locals of `g`: `xs: [U32; 3]`, `i`, `j`, `k: U32` (`i` and `j` the variables) and `ys: [U32; 3]`.
const XS: LocalId = LocalId(0);
const I: LocalId = LocalId(1);
const J: LocalId = LocalId(2);
const YS: LocalId = LocalId(4);

/// `[U32; n]`, of the types of [`module`] (`n <= 4`).
fn arr(n: u32) -> CTy {
    let mut m = Module::default();
    (0..=n).map(|k| m.tys.intern(TyKind::Array(Types::U32, k))).last().expect("a type")
}

/// `build var < n { stmts; value }` of `[U32; len]`.
fn build(var: LocalId, (len, n): (u32, u32), stmts: Vec<Stmt>, value: Expr) -> Expr {
    Expr::new(
        arr(len),
        at(),
        ExprKind::Build { var, n, body: Block { stmts, value: Some(Box::new(value)) }, call: false },
    )
}

/// `build i < 3 { i }`.
fn iota(var: LocalId) -> Expr {
    build(var, (3, 3), vec![], local(var, Types::U32))
}

/// `xs[index]`, checked.
fn xs_at(index: Expr) -> Expr {
    let base = Box::new(local(XS, arr(3)));
    Expr::new(Types::U32, sp(), ExprKind::Index { base, index: Box::new(index), bounds: Bounds::Checked })
}

/// The module of `g(xs: [U32; 3]) -> [U32; 3]` (by `sret`) of `stmts` and
/// the value `ys`, and `h(a: [U32; 3])`; its types interned of each array up
/// to 4 elements and of the array of `ys`.
fn module(stmts: Vec<Stmt>) -> Module {
    let mut m = Module::default();
    (0..=4).for_each(|n| _ = m.tys.intern(TyKind::Array(Types::U32, n)));
    let a = arr(3);
    let ret = |stmts, value: Expr| Some(Block { stmts, value: Some(Box::new(value)) });
    let f = |name: &str, params: Vec<Param>, ret_ty, locals, body| FnDef {
        env: 0,
        wrapper: false,
        name: name.into(),
        params,
        ret: ret_ty,
        sret: false,
        rt: false,
        locals,
        body,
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
    let locals = ["i", "j", "k"].map(|n| Local::value(n, Types::U32));
    let locals = [vec![Local::value("xs", a)], locals.to_vec(), vec![Local::value("ys", a)]].concat();
    let xs = Param { local: XS, mode: Mode::Borrow, ty: a };
    let mut g = f("g", vec![xs.clone()], a, locals, ret(stmts, local(YS, a)));
    g.sret = true;
    let unit = Expr::new(Types::UNIT, sp(), ExprKind::Lit(Lit::Unit));
    m.fns = vec![g, f("h", vec![xs], Types::UNIT, vec![Local::value("a", a)], ret(vec![], unit))];
    crate::lower::result::place(&mut m);
    m.fill_all_facts();
    m
}

/// `let ys = e`.
fn let_ys(e: Expr) -> Stmt {
    st(StmtKind::Let(YS, e))
}

fn rejected(m: &Module, rule: Rule, message: &str) -> VerifyError {
    let err = verify_form(m, Form::Normal).expect_err(message);
    assert!(err.message.contains(message) && err.rule == rule && err.span == Some(at()), "{rule}: {err}");
    err
}

/// V-36: each rule broken alone; V-04 and V-28 of its variable, V-09 of
/// where it stands.
#[test]
fn v36_rejects_each_rule_broken_alone() {
    let bad = |e: Expr| module(vec![let_ys(e)]);
    rejected(&bad(build(I, (3, 2), vec![], u32_(0))), Rule::V36, "a `Build` of 2 elements of an array of 3");
    let flag = Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true)));
    rejected(&bad(build(I, (3, 3), vec![], flag)), Rule::V36, "not of its element");
    // Its variable read past it (V-04), defined by a `let` too, before and past it.
    let read_i = st(StmtKind::Expr(Expr::new(Types::U32, at(), ExprKind::Local(I))));
    rejected(&module(vec![let_ys(iota(I)), read_i]), Rule::V04, "local `i` read before definition");
    let let_i = || st(StmtKind::Let(I, u32_(0)));
    rejected(&module(vec![let_i(), let_ys(iota(I))]), Rule::V36, "the variable 1 of a `Build` not a local of its own");
    rejected(&module(vec![let_ys(iota(I)), let_i()]), Rule::V36, "the variable 1 of a `Build` defined again");
    let two = vec![let_ys(iota(I)), st(StmtKind::Assign(Place::Local(YS), iota(I)))];
    rejected(&module(two), Rule::V36, "the variable 1 of a `Build` not a local of its own");
    // A parameter, a local not of `U32`, and a variable of a `for`.
    rejected(&bad(iota(XS)), Rule::V36, "the variable 0 of a `Build` not a local of its own");
    let mut flag = bad(iota(LocalId(3)));
    flag.fns[0].locals[3].ty = Types::BOOL;
    rejected(&flag, Rule::V36, "the variable 3 of a `Build` not a local of its own");
    let for_i = st(StmtKind::for_excluded(I, u32_(0), u32_(1), Block::default()));
    rejected(&module(vec![for_i, let_ys(iota(I))]), Rule::V36, "not a local of its own");
    // Written in its body (V-28).
    let write_i = st(StmtKind::Assign(Place::Local(I), u32_(0)));
    rejected(&bad(build(I, (3, 3), vec![write_i], u32_(0))), Rule::V28, "the variable 1 of a `for` written");
    // A way out of its body: a `return`, a jump of it and of a loop around it past it.
    let out = |s: Stmt| bad(build(I, (3, 3), vec![s], u32_(0)));
    rejected(&out(st(StmtKind::Return(Some(local(XS, arr(3)))))), Rule::V36, "Return out of the body of a `Build`");
    rejected(&out(st(StmtKind::Break(0))), Rule::V36, "Break(0) out of the body of a `Build`");
    rejected(&out(st(StmtKind::Continue(0))), Rule::V36, "Continue(0) out of the body");
    let inner = |s: Stmt| st(StmtKind::for_excluded(J, u32_(0), u32_(2), Block { stmts: vec![s], value: None }));
    rejected(&out(inner(st(StmtKind::Break(1)))), Rule::V36, "Break(1) out of the body of a `Build`");
    let around = |s: Stmt| {
        module(vec![st(StmtKind::While(
            Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true))),
            Block { stmts: vec![let_ys(build(I, (3, 3), vec![s], u32_(0)))], value: None },
        ))])
    };
    rejected(&around(st(StmtKind::Break(1))), Rule::V36, "Break(1) out of the body of a `Build`");
    let exits = |s: Stmt| {
        module(vec![st(StmtKind::exits(
            sp(),
            vec![Block {
                stmts: vec![let_ys(build(I, (3, 3), vec![s], u32_(0))), st(StmtKind::Leave(None))],
                value: None,
            }],
        ))])
    };
    // A `Leave` of an `Exits` around it is no end of an arm (V-07).
    rejected(&exits(st(StmtKind::Leave(None))), Rule::V07, "a `Leave` not at the end of an arm of an `Exits`");
    // At a position of a tree in the normal form (V-09): an argument.
    let args = vec![Arg { mode: Mode::Borrow, expr: iota(I) }];
    let base = Expr::new(Types::U32, sp(), ExprKind::Prim { prim: crate::prim::Prim::Len, args });
    let base = vec![st(StmtKind::Let(J, base)), let_ys(iota(LocalId(3)))];
    rejected(&module(base), Rule::V09, "a form of statements in a `let`, not at a statement");
}

/// V-36: it stands where its value goes (V-09), its body leaves none of
/// the loops and the `Exits` in it, and a jump of a loop around it is out
/// of its body: each is accepted in the normal form.
#[test]
fn v36_accepts_a_build_where_its_value_goes() {
    let cond = Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true)));
    let arms = ExprKind::IfExpr {
        cond: Box::new(cond.clone()),
        then: Block { stmts: vec![], value: Some(Box::new(iota(I))) },
        else_: Block { stmts: vec![], value: Some(Box::new(iota(J))) },
    };
    let inner = |s: Stmt| st(StmtKind::for_excluded(J, u32_(0), u32_(2), Block { stmts: vec![s], value: None }));
    let leave = st(StmtKind::exits(sp(), vec![Block { stmts: vec![st(StmtKind::Leave(None))], value: None }]));
    let bodies = [
        vec![let_ys(iota(I))],
        vec![let_ys(iota(I)), st(StmtKind::Assign(Place::Local(YS), iota(J)))],
        vec![let_ys(Expr::new(arr(3), sp(), arms))],
        vec![st(StmtKind::Expr(iota(I))), let_ys(iota(J))],
        vec![let_ys(build(
            I,
            (3, 3),
            vec![inner(st(StmtKind::Break(0))), inner(st(StmtKind::Continue(0))), leave],
            u32_(0),
        ))],
        vec![
            st(StmtKind::Expr(build(I, (0, 0), vec![], u32_(0)))),
            let_ys(iota(J)),
            st(StmtKind::While(cond.clone(), Block { stmts: vec![st(StmtKind::Break(0))], value: None })),
        ],
    ];
    for stmts in bodies {
        let text = format!("{stmts:?}");
        assert_eq!(verify_form(&module(stmts), Form::Normal), Ok(()), "{text}");
    }
    // Returned, and the value of the body, of no NRVO: in `__ret`.
    let mut m = module(vec![st(StmtKind::If(
        cond,
        Block { stmts: vec![st(StmtKind::Return(Some(iota(I))))], value: None },
        Block::default(),
    ))]);
    let g = &mut m.fns[0];
    (g.body.as_mut().unwrap().value, g.ret_local) = (Some(Box::new(iota(J))), None);
    crate::lower::result::place(&mut m);
    assert_eq!(verify_form(&m, Form::Normal), Ok(()));
    let dump = crate::dump_item(&m, "g");
    assert!(dump.contains("return build i < 3 {") && dump.contains("build j < 3 {"), "{dump}");
}

/// The interval of its variable (`bounds/`, the verifier's too, V-25):
/// `xs[i]` in `build i < 3` is known in range, and then accepted; of
/// `build i < 4` and of `build i < 0`, checked.
#[test]
fn the_variable_of_a_build_has_its_interval() {
    let index = |n: u32| {
        let mut m =
            module(vec![st(StmtKind::Expr(build(I, (n, n), vec![], xs_at(local(I, Types::U32))))), let_ys(iota(J))]);
        crate::bounds::module(&mut m);
        let mut found = None;
        crate::walk::walk_block(m.fns[0].body.as_ref().unwrap(), &mut |e| {
            if let ExprKind::Index { bounds, .. } = e.kind {
                found = Some(bounds);
            }
        });
        (found, verify_form(&m, Form::Normal))
    };
    assert_eq!(index(3), (Some(Bounds::Known), Ok(())));
    assert_eq!(index(4).0, Some(Bounds::Checked));
    assert_eq!(index(0).0, Some(Bounds::Checked));
}

/// `paths::built_reads` of a `Build` (the one reading of (DST) and V-13):
/// of each of its reads and writes in its body; assigned to `xs`, the body
/// that reads or writes `xs` meets it, made in a `let` first by the
/// normalization, and one that does not is made in `xs` (V-13 accepts both).
#[test]
fn a_build_meets_the_place_it_is_assigned_to_by_its_body() {
    let reads = build(I, (3, 3), vec![], xs_at(local(I, Types::U32)));
    let xs0 = Place::Index(Box::new(Place::Local(XS)), Box::new(u32_(0)), sp(), Bounds::Checked);
    let write = st(StmtKind::Assign(xs0, u32_(0)));
    let writes = build(I, (3, 3), vec![write], u32_(0));
    let neither = iota(I);
    for (e, meets) in [(reads, true), (writes, true), (neither, false)] {
        let mut m = module(vec![st(StmtKind::Assign(Place::Local(XS), e.clone()))]);
        m.fns[0].params[0].mode = Mode::Inout;
        let t = crate::alias::table(&m.fns[0], &m.tys);
        let mut met = false;
        crate::paths::built_reads(&t, &e, &m.tys, &|_| false, &mut |r| {
            met |= crate::paths::Path::of_place(&t, &Place::Local(XS))
                .iter()
                .any(|p| crate::paths::meets(r.as_ref(), Some(p)))
        });
        assert_eq!(met, meets, "{e:?}");
        let (body, _) = super::normalized_body(&m, &m.fns[0]).expect("normalized");
        let first = &body.expect("a body").stmts[0].kind;
        let named = matches!(first, StmtKind::Let(_, Expr { kind: ExprKind::Build { .. }, .. }));
        assert_eq!(named, meets, "{first:?}");
    }
}

/// At a position of a tree (an argument), the normalization names it in a
/// `let` first (R1), as it does a block.
#[test]
fn a_build_at_an_argument_is_named_by_the_normalization() {
    let arg = Arg { mode: Mode::Borrow, expr: iota(I) };
    let call = Expr::new(Types::UNIT, sp(), ExprKind::Call { callee: Callee::Fn(FnId(1)), args: vec![arg] });
    let m = module(vec![st(StmtKind::Expr(call))]);
    let (body, _) = super::normalized_body(&m, &m.fns[0]).expect("normalized");
    let stmts = &body.expect("a body").stmts;
    assert!(matches!(&stmts[0].kind, StmtKind::Let(_, Expr { kind: ExprKind::Build { .. }, .. })), "{stmts:?}");
    let StmtKind::Expr(Expr { kind: ExprKind::Call { args, .. }, .. }) = &stmts[1].kind else { panic!("{stmts:?}") };
    assert!(matches!(args[0].expr.kind, ExprKind::Local(_)), "{stmts:?}");
}

/// The leaf of a value of a test (`Module::leaf`): of no effect, the same of
/// any type, a value not Copy (a `Buf`, owned and dropped) and a base of a
/// tag too; of a type out of the module, the type is rejected (V-20) where
/// the leaf is, in its function.
#[test]
fn the_leaf_of_a_test_is_a_value_of_any_type() {
    let mut m = module(vec![]);
    let (buf, en) = (m.tys.intern(TyKind::Buf(Types::U32)), m.tys.intern(TyKind::Enum(TypeId(0))));
    m.types.push(TypeDef { name: "E".into(), kind: TypeDefKind::Enum { variants: vec![("A".into(), vec![])] } });
    m.fill_all_facts();
    let (b, e) = (m.leaf(buf, sp()), m.leaf(en, sp()));
    assert!([&b, &e].iter().all(|x| crate::effects::own(x, &m.tys) == crate::effects::Own::Pure));
    let tag = Expr::new(Types::int(IntKind::U8), sp(), ExprKind::Tag(Box::new(e)));
    let g = &mut m.fns[0];
    g.locals.push(Local::value("b", buf));
    let drop = st(StmtKind::Drop { place: Place::Local(LocalId(5)), when: DropWhen::Sure, via: None });
    let body = g.body.as_mut().unwrap();
    body.stmts = vec![st(StmtKind::Let(LocalId(5), b)), st(StmtKind::Expr(tag)), drop, let_ys(iota(I))];
    crate::lower::result::place(&mut m);
    let text = format!("{:?}", m.fns[0].body);
    assert_eq!(verify_form(&m, Form::Normal), Ok(()), "{text}");
    let mut other = Types::default();
    let far = (0..).map(|n| other.intern(TyKind::Array(Types::U32, n))).find(|t| t.index() > 40).expect("a type");
    let leaf = Expr { span: at(), ..m.leaf(far, sp()) };
    m.fns[0].body.as_mut().unwrap().stmts.insert(0, st(StmtKind::Expr(leaf)));
    let err = rejected(&m, Rule::V20, "out of range");
    assert_eq!(err.fn_name, "g", "{err}");
}

/// W8-07 U3: the `Build` of `from_fn`, an element of a literal at a
/// destination, is made apart (`walk::made_apart`) and stays in its part:
/// not taken out to a `let` (`order/node.rs`), accepted there by V-09, and
/// one whatever its body (a pure one too), so a node of effects before it is
/// taken out first (V-10); a node of effects after it takes it out not (§12.7).
/// As a statement it stays (`Expr`); of a `Repeat`, made once and copied, it
/// is named; of none, it is folded (`fold.rs`). Each function is verified as it is lowered.
#[test]
fn a_build_of_from_fn_stays_where_its_value_goes() {
    let src = "use std.array
pub struct P { a: I32, xs: [U32; 4] }
pub struct Z { ys: [U32; 4], z: U32 }
pub fn pure_after(x: I32, y: I32) -> P { P { a: x / y, xs: array.from_fn(fn(i) { i }) } }
pub fn panics_after(c: U32) -> Z { Z { ys: array.from_fn(fn(i) { i * 2 }), z: 100 / c } }
pub fn discarded() -> U32 {
  let _: [U32; 4] = array.from_fn(fn(i: U32) -> U32 { i * 3 })
  7
}
pub fn repeated() -> [[U32; 2]; 3] { [array.from_fn(fn(i: U32) -> U32 { i + 1 }); 3] }
pub fn none(k: U32) -> [U32; 0] { array.from_fn(fn(i: U32) -> U32 { i + k }) }
";
    let m = crate::tests::core(src);
    let item = |name: &str| crate::dump::dump_item(&m, &format!("t.{name}"));
    let body = "build __i < 4 call {\n    let i: U32 = __i\n    i\n  } }";
    let f = item("pure_after");
    assert!(f.contains(&format!("  let __t: I32 = (x / y)\n  t.P {{ a: __t, xs: {body}")), "{f}");
    let f = item("panics_after");
    assert!(
        f.contains("  t.Z { ys: build __i < 4 call {") && f.contains("}, z: (100:U32 / c) }") && !f.contains("__t"),
        "{f}"
    );
    let f = item("discarded");
    assert!(f.contains("{\n  build __i < 4 call {\n    let i: U32 = __i\n    (i * 3:U32)\n  }\n  7:U32\n}"), "{f}");
    let f = item("repeated");
    assert!(f.contains("  let __t: [U32; 2] = build __i < 2 call {") && f.contains("  [__t; 3]\n"), "{f}");
    // Of none, its body is never evaluated: folded to a literal of none (C reads no `k`).
    let f = item("none");
    assert!(f.contains("[U32; 0] sret {\n  []\n}"), "{f}");
}

/// W8-12 U2 (§7): a `par` outside a flow body is the `Build` of the
/// `array.from_fn` of the same value, at the places the normal form gives
/// it (a value, an element of a literal, nested, of `()`): `let i = __i`,
/// whose first `a` not 0 is `__i +% a` (no overflow: the check counts
/// `a + N - 1` in `U32`); `N` is of the type of the instance. Each function
/// is verified as it is lowered (V-36, V-28, V-25).
#[test]
fn a_par_outside_a_flow_body_is_the_build_of_from_fn() {
    let par = "pub fn st(k: U32) -> [U32; 3] { par i in 0 ..< 3 { 100 / (i + k) } }
pub fn ys() -> [[U32; 3]; 2] { par j in 0 ..< 2 { par i in 0 ..< 3 { i + j } } }
pub fn lit(k: U32) -> U32 {
  let xs: [[U32; 2]; 2] = [par i in 0 ..< 2 { i * k }, par i in 0 ..< 2 { i }]
  xs[1][1]
}
pub fn units() -> [(); 2] { par i in 0 ..< 2 { } }
";
    let from_fn = "use std.array
pub fn st(k: U32) -> [U32; 3] { array.from_fn(fn(i: U32) -> U32 { 100 / (i + k) }) }
pub fn ys() -> [[U32; 3]; 2] { array.from_fn(fn(j: U32) -> [U32; 3] { array.from_fn(fn(i: U32) -> U32 { i + j }) }) }
pub fn lit(k: U32) -> U32 {
  let xs: [[U32; 2]; 2] = [array.from_fn(fn(i: U32) -> U32 { i * k }), array.from_fn(fn(i: U32) -> U32 { i })]
  xs[1][1]
}
pub fn units() -> [(); 2] { array.from_fn(fn(i: U32) { }) }
";
    let (p, f) = (crate::tests::core(par), crate::tests::core(from_fn));
    for name in ["t.st", "t.ys", "t.lit", "t.units"] {
        let (a, b) = (crate::dump::dump_item(&p, name), crate::dump::dump_item(&f, name));
        // The `Build` of `from_fn` is of its `call` (R-363), not that of `par`.
        assert!(a.contains("build __i") && !a.contains(" call {"), "{a}");
        assert_eq!(a, b.replace(" call {", " {"));
    }
    let m = crate::tests::core("pub fn off() -> [U32; 3] {\n  par i in 2 ..= 4 { i * 2 }\n}\n");
    let f = crate::dump::dump_item(&m, "t.off");
    assert!(f.contains("build __i < 3 {\n    let i: U32 = (__i +% 2:U32)\n    (i * 2:U32)\n  }"), "{f}");
}
