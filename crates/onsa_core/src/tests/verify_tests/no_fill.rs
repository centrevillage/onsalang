//! V-39. The only difference between each rejected function and its
//! control is the record. In particular, Known alone need not mean a
//! single iteration ran (§7).
use super::*;
use crate::verify::{Form, verify_form};
use StmtKind::{Alias, Assign, Break, Continue, If, Let, Return, While};

fn bind(l: u32, x: Expr) -> Stmt {
    st(at(), Let(LocalId(l), x))
}

fn repeat(a: CTy, n: u32, x: Expr) -> Expr {
    Expr::new(a, at(), ExprKind::Repeat { elem: Box::new(x), n })
}

fn put(l: u32, i: Expr, x: Expr) -> Stmt {
    st(at(), Assign(known_place(Place::Local(LocalId(l)), i), x))
}

fn write(i: Expr) -> Stmt {
    put(0, i, one())
}

fn run(lo: Expr, hi: Expr, stmts: Vec<Stmt>) -> Stmt {
    st(at(), StmtKind::for_excluded(LocalId(1), lo, hi, Block { stmts, value: None }))
}

fn full(n: u32) -> Stmt {
    run(int(0), int(n.into()), vec![write(read(1))])
}

fn mark(m: &mut Module, tys: &[CTy], stmts: Vec<Stmt>, ids: &[u32]) {
    let locals = tys.iter().enumerate().map(|(i, &t)| Local::value(format!("x{i}"), t)).collect();
    let mut g = f("g", vec![], Types::UNIT, locals, stmts, lit(Types::UNIT, Lit::Unit));
    g.no_fill = ids.iter().copied().map(LocalId).collect();
    m.fns.push(g);
    m.fill_all_facts();
}

fn case(n: u32, make: impl FnOnce(CTy) -> Vec<Stmt>) -> Module {
    let mut m = Module::default();
    let a = m.tys.intern(TyKind::Array(Types::U32, n));
    let mut stmts = vec![bind(0, repeat(a, n, int(0)))];
    stmts.extend(make(a));
    mark(&mut m, &[a, Types::U32, a, Types::U32], stmts, &[0]);
    m
}

fn good(m: &Module) {
    verify_form(m, Form::Normal).unwrap();
}

fn bad(mut m: Module) {
    let e = verify_form(&m, Form::Normal).expect_err("unproved no_fill");
    assert!(e.rule == Rule::V39 && e.span.is_some(), "{e}");
    m.fns[0].no_fill.clear();
    good(&m);
}

#[test]
fn pipe() {
    let mut m = Module::default();
    let a = m.tys.intern(TyKind::Array(Types::U32, 44));
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let init = || repeat(a, 44, int(0));
    let body = vec![
        bind(0, init()),
        bind(2, init()),
        write(int(0)),
        run(one(), int(44), vec![write(read(1)), put(2, binary(BinOp::Sub, read(1), one()), one())]),
        put(2, int(43), one()),
        bind(3, Expr::new(pair, at(), ExprKind::Tuple(vec![local_at(a, 0), local_at(a, 2)]))),
    ];
    mark(&mut m, &[a, Types::U32, a, pair], body, &[0, 2]);
    let g = &mut m.fns[0];
    g.sret = true;
    g.ret = pair;
    g.ret_local = Some(ResultLocal { local: LocalId(3), by: ResultBy::Let });
    g.body.as_mut().unwrap().value = Some(Box::new(local_at(pair, 3)));
    g.homes = [0, 2]
        .into_iter()
        .enumerate()
        .map(|(i, l)| Home {
            local: LocalId(l),
            part: None,
            at: Place::Field(Box::new(Place::Local(LocalId(3))), i as u32),
        })
        .collect();
    good(&m);
    assert!(crate::dump(&m).contains("no_fill x0, x2"));
    let mut subset = m.clone();
    subset.fns[0].no_fill.remove(0);
    good(&subset);
    m.fns[0].no_fill.reverse();
    bad(m);
}

#[test]
fn contiguous() {
    good(&case(1, |_| vec![write(int(0))]));
    let mut result = case(1, |_| vec![write(int(0))]);
    let g = &mut result.fns[0];
    g.ret = g.locals[0].ty;
    g.sret = true;
    g.ret_local = Some(ResultLocal { local: LocalId(0), by: ResultBy::Let });
    g.body.as_mut().unwrap().value = Some(Box::new(local_at(g.ret, 0)));
    good(&result);
    let mut m = case(4, |_| {
        vec![
            full(2),
            run(
                one(),
                Expr::new(Types::U32, at(), ExprKind::Const(ConstId(0))),
                vec![write(binary(BinOp::Add, read(1), one()))],
            ),
        ]
    });
    m.consts.push(ConstDef::new("END".into(), Types::U32, sp(), onsa_sema::DefId(0), ConstInit::Expr(int(3))));
    good(&m);
    good(&case(4, |_| vec![full(3), run(one(), int(4), vec![write(read(1))])]));
    for (t, v) in [(Types::float(FloatKind::F32), Lit::F32(1.0)), (Types::BOOL, Lit::Bool(true))] {
        let mut m = Module::default();
        let a = m.tys.intern(TyKind::Array(t, 4));
        let body =
            vec![bind(0, repeat(a, 4, lit(t, v.clone()))), run(int(0), int(4), vec![put(0, read(1), lit(t, v))])];
        mark(&mut m, &[a, Types::U32], body, &[0]);
        good(&m);
    }
}

#[test]
fn holes() {
    for k in 0..3 {
        bad(case(3, |_| (0..3).filter(|&i| i != k).map(|i| write(int(i))).collect()));
    }
    bad(case(2, |_| vec![write(one()), write(int(0))]));
    bad(case(4, |_| vec![full(3)]));
    let mut checked = write(int(0));
    let Assign(Place::Index(_, _, _, bounds), _) = &mut checked.kind else { unreachable!() };
    *bounds = Bounds::Checked;
    bad(case(1, |_| vec![checked]));
    bad(case(1, |_| vec![run(one(), one(), vec![write(int(0))])]));
    bad(case(1, |_| vec![bind(3, one()), run(int(0), read(3), vec![write(int(0))])]));
    let mut i = binary(BinOp::Add, read(1), one());
    let ExprKind::Binary { overflow, .. } = &mut i.kind else { unreachable!() };
    *overflow = Overflow::Wrap;
    bad(case(2, |_| vec![write(int(0)), run(int(0), one(), vec![write(i)])]));
}

#[test]
fn before_full() {
    let get = |a| known_at(Types::U32, local_at(a, 0), int(0));
    bad(case(2, |a| vec![write(int(0)), put(0, one(), get(a))]));
    bad(case(2, |a| vec![bind(3, known_at(Types::U32, local_at(a, 0), one())), full(2)]));
    bad(case(1, |a| vec![bind(2, local_at(a, 0)), full(1)]));
    bad(case(1, |a| vec![write(binary(BinOp::BitAnd, get(a), int(0))), full(1)]));
    bad(case(2, |a| vec![run(int(0), int(2), vec![write(read(1)), bind(3, get(a))])]));
    let mut m = case(1, |_| vec![st(at(), Alias(LocalId(2), Place::Local(LocalId(0)))), full(1)]);
    m.fns[0].locals[2].kind = LocalKind::Alias { write: false };
    bad(m);
    let mut m = case(1, |_| vec![full(1)]);
    let a = m.fns[0].locals[0].ty;
    let view = m.tys.intern(TyKind::Span(Types::U32));
    let x = Expr::new(view, at(), ExprKind::SpanOf(Box::new(local_at(a, 0))));
    m.fns[0].locals[2].ty = view;
    m.fns[0].body.as_mut().unwrap().stmts.insert(1, bind(2, x));
    m.fill_all_facts();
    bad(m);
    let mut m = case(1, |a| {
        let args = vec![Arg { mode: Mode::Inout, expr: local_at(a, 0) }];
        vec![
            st(
                at(),
                StmtKind::Expr(Expr::new(Types::UNIT, at(), ExprKind::Call { callee: Callee::Fn(FnId(1)), args })),
            ),
            full(1),
        ]
    });
    let p = Param { local: LocalId(0), mode: Mode::Inout, ty: a };
    let mut g = f("use", vec![p], Types::UNIT, vec![Local::value("v", a)], vec![], lit(Types::UNIT, Lit::Unit));
    g.body = None;
    m.fns.push(g);
    bad(m);
}

#[test]
fn control() {
    for jump in [Break(0), Continue(0), Return(None)] {
        bad(case(2, |_| vec![run(int(0), int(2), vec![st(at(), jump), write(read(1))])]));
    }
    let arm = || Block { stmts: vec![write(int(0))], value: None };
    bad(case(1, |_| vec![st(at(), If(yes(), arm(), Block::default()))]));
    bad(case(1, |_| vec![st(at(), While(yes(), arm()))]));
    bad(case(1, |_| {
        vec![run(
            int(0),
            one(),
            vec![st(at(), StmtKind::for_excluded(LocalId(3), int(0), one(), arm())), write(int(0))],
        )]
    }));
    let choice = ExprKind::IfExpr { cond: Box::new(yes()), then: block(vec![], one()), else_: block(vec![], one()) };
    bad(case(1, |_| vec![put(0, int(0), Expr::new(Types::U32, at(), choice))]));
}

#[test]
fn barriers_and_redefinitions() {
    bad(case(1, |_| vec![st(at(), While(yes(), Block::default())), full(1)]));
    bad(case(1, |a| vec![full(1), run(int(0), one(), vec![bind(0, repeat(a, 1, one()))])]));
    let mut m = case(1, |_| vec![full(1)]);
    let g = &mut m.fns[0];
    g.params.push(Param { local: LocalId(0), mode: Mode::Inout, ty: g.locals[0].ty });
    bad(m);

    let mut m = case(1, |_| vec![full(1)]);
    m.types.push(TypeDef { name: "Empty".into(), kind: TypeDefKind::Enum { variants: vec![] } });
    let ty = m.tys.intern(TyKind::Enum(TypeId(0)));
    let g = &mut m.fns[0];
    g.locals[2].ty = ty;
    g.params.push(Param { local: LocalId(2), mode: Mode::Borrow, ty });
    let switch = ExprKind::Switch { scrutinee: Box::new(local_at(ty, 2)), arms: vec![], default: None };
    g.body.as_mut().unwrap().stmts.insert(1, bind(3, Expr::new(Types::U32, at(), switch)));
    m.fill_all_facts();
    bad(m);
}

#[test]
fn process_ranges() {
    let process = |writes: Vec<Stmt>| {
        let mut m = crate::tests::core("pub flow f(x: F32 at sample) -> F32 at sample { x }\n");
        let a = m.tys.intern(TyKind::Array(Types::U32, 1));
        let mut body = vec![bind(0, repeat(a, 1, int(0)))];
        body.extend(writes);
        m.flows[0].fns.process_body = Some(FnId(m.fns.len() as u32));
        mark(&mut m, &[a, Types::U32], body, &[0]);
        m
    };
    let shifted = write(binary(BinOp::Sub, read(1), one()));
    for mut m in [process(vec![run(int(0), int(2), vec![shifted])]), process(vec![full(2)])] {
        assert_eq!(verify_form(&m, Form::Normal).unwrap_err().rule, Rule::V39);
        m.fns.last_mut().unwrap().no_fill.clear();
        good(&m);
    }
    // An overlong span contributes nothing, so a later exact write still suffices.
    good(&process(vec![full(2), full(1)]));
}

#[test]
fn stale_record() {
    let mut m = case(1, |_| vec![full(1)]);
    m.form = Form::Normal;
    m.fns[0].body.as_mut().unwrap().stmts.clear();
    crate::lower::storage_and_moves(&mut m, &Default::default());
    assert!(m.fns[0].no_fill.is_empty());
}

#[test]
fn records() {
    let mut m = case(1, |_| vec![full(1)]);
    assert_eq!(verify(&m).unwrap_err().rule, Rule::V39);
    for ids in [vec![0, 0], vec![4], vec![1]] {
        let mut other = m.clone();
        other.fns[0].no_fill = ids.into_iter().map(LocalId).collect();
        bad(other);
    }
    m.fns[0].body = None;
    bad(m);
    bad(case(1, |a| vec![full(1), bind(0, repeat(a, 1, one()))]));
    let mut m = case(1, |_| vec![full(1)]);
    let a = m.fns[0].locals[0].ty;
    m.fns[0].body.as_mut().unwrap().stmts.splice(0..1, [bind(3, one()), bind(0, repeat(a, 1, read(3)))]);
    bad(m);
    let mut m = case(1, |a| {
        vec![full(1), bind(2, repeat(a, 1, one())), st(at(), Assign(Place::Local(LocalId(0)), local_at(a, 2)))]
    });
    m.fns[0].homes.push(Home { local: LocalId(2), part: None, at: Place::Local(LocalId(0)) });
    bad(m);
}

#[test]
fn linear() {
    let count = |n: u32, len: u32| {
        let mut m = Module::default();
        let a = m.tys.intern(TyKind::Array(Types::U32, len));
        let ids: Vec<_> = (2..n + 2).collect();
        let mut stmts: Vec<_> = ids.iter().map(|&l| bind(l, repeat(a, len, one()))).collect();
        stmts.push(run(int(0), int(len.into()), ids.iter().map(|&l| put(l, read(1), one())).collect()));
        let mut tys = vec![a; n as usize + 2];
        tys[1] = Types::U32;
        mark(&mut m, &tys, stmts, &ids);
        crate::bounds::VISITS.set(0);
        good(&m);
        let visits = crate::bounds::VISITS.get();
        m.fns[0].no_fill.clear();
        crate::bounds::VISITS.set(0);
        good(&m);
        assert_eq!(crate::bounds::VISITS.get(), 0);
        visits
    };
    let one = count(1, 1);
    assert_eq!(one, 3);
    assert_eq!(one, count(1, 1 << 20));
    assert_eq!(count(2000, 1), 2000 * one);
}
