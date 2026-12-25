//! V-38 (§12.7). A one-word array stands for the aggregate state.
use super::*;
use crate::verify::{Form, verify_form};
use StmtKind::{Assign, Let};

fn root(n: u32) -> Place {
    Place::Local(LocalId(n))
}
fn field(p: Place, k: u32) -> Place {
    Place::Field(Box::new(p), k)
}
fn get(t: CTy, b: Expr, index: u32) -> Expr {
    Expr::new(t, at(), ExprKind::Field { base: Box::new(b), index })
}
fn home(l: u32, at: Place) -> Home {
    Home { save: None, local: LocalId(l), part: None, at }
}
fn bind(l: u32, x: Expr) -> Stmt {
    st(at(), Let(LocalId(l), x))
}
fn put(p: Place, x: Expr) -> Stmt {
    st(at(), Assign(p, x))
}
fn read(x: Expr) -> Stmt {
    st(at(), StmtKind::Expr(x))
}
fn fresh(a: CTy) -> Expr {
    Expr::new(a, at(), ExprKind::Array(vec![one()]))
}
fn unit() -> Expr {
    lit(Types::UNIT, Lit::Unit)
}
fn start() -> (Module, CTy) {
    let mut m = Module::default();
    let a = m.tys.intern(TyKind::Array(Types::U32, 1));
    (m, a)
}
fn tick(m: &mut Module, tys: &[CTy], homes: Vec<Home>, stmts: Vec<Stmt>) {
    let params = vec![Param { local: LocalId(0), mode: Mode::Inout, ty: tys[0] }];
    let locals = tys.iter().enumerate().map(|(i, &t)| Local::value(format!("x{i}"), t)).collect();
    let mut g = f("tick", params, Types::UNIT, locals, stmts, unit());
    g.homes = homes;
    m.fns.push(g);
    m.fill_all_facts();
}
fn check(m: &Module) -> Result<(), VerifyError> {
    verify_form(m, Form::Normal)
}
fn bad(m: &Module, why: &str) {
    let err = check(m).expect_err(why);
    assert!(err.rule == Rule::V38 && err.message.contains(why) && err.span.is_some(), "{why}: {err}");
    let mut plain = m.clone();
    plain.fns[0].homes.clear();
    check(&plain).expect("the body alone");
}
fn callee(m: &mut Module, args: &[(Mode, CTy)], ret: CTy) {
    let ps = args.iter().enumerate().map(|(i, &(mode, ty))| Param { local: LocalId(i as u32), mode, ty }).collect();
    let ls = args.iter().enumerate().map(|(i, &(_, t))| Local::value(format!("p{i}"), t)).collect();
    let mut g = f("step", ps, ret, ls, vec![], unit());
    g.body = None;
    g.sret = ret != Types::UNIT;
    m.fns.push(g);
}
fn call(ret: CTy, args: Vec<(Mode, Expr)>) -> Expr {
    let args = args.into_iter().map(|(mode, expr)| Arg { mode, expr }).collect();
    Expr::new(ret, at(), ExprKind::Call { callee: Callee::Fn(FnId(1)), args })
}

#[test]
fn cycle_osc() {
    let (mut m, a) = start();
    let s = m.tys.intern(TyKind::Tuple([Types::U32, Types::U32, Types::U32, a].into()));
    let pair = m.tys.intern(TyKind::Tuple([a, Types::U32].into()));
    let p = field(root(0), 3);
    let arm = |x| block(vec![], Expr::new(pair, at(), ExprKind::Tuple(vec![x, one()])));
    let choice = Expr::new(
        pair,
        at(),
        ExprKind::IfExpr {
            cond: Box::new(lit(Types::BOOL, Lit::Bool(true))),
            then: arm(call(a, vec![])),
            else_: arm(local_at(a, 2)),
        },
    );
    let mut homes: Vec<_> = (1..5).map(|i| home(i, p.clone())).collect();
    homes[2].part = Some(0);
    let body = vec![
        bind(1, get(a, local_at(s, 0), 3)),
        bind(2, local_at(a, 1)),
        read(local_at(a, 2)),
        bind(3, choice),
        bind(4, get(a, local_at(pair, 3), 0)),
        put(p, local_at(a, 4)),
    ];
    tick(&mut m, &[s, a, a, pair, a], homes, body);
    callee(&mut m, &[], a);
    check(&m).unwrap();
    assert!(crate::dump(&m).contains("let x1 at x0.3:"));
    m.fns[0].body.as_mut().unwrap().stmts.push(read(local_at(pair, 3)));
    bad(&m, "whole tuple");
}
#[test]
fn two() {
    let (mut m, a) = start();
    let s = m.tys.intern(TyKind::Tuple([a, a].into()));
    let body = vec![
        bind(1, get(a, local_at(s, 0), 1)),
        bind(2, fresh(a)),
        put(field(root(0), 0), local_at(a, 1)),
        put(field(root(0), 1), local_at(a, 2)),
    ];
    tick(&mut m, &[s, a, a], vec![home(1, field(root(0), 1))], body);
    check(&m).unwrap();
    m.fns[0].homes.push(home(2, field(root(0), 1)));
    bad(&m, "read");
}
#[test]
fn singing_v2() {
    let (mut m, a) = start();
    let step = |l| call(a, vec![(Mode::Borrow, local_at(a, l))]);
    let body = vec![bind(1, local_at(a, 0)), bind(2, step(1)), bind(3, step(2)), put(root(0), local_at(a, 3))];
    tick(&mut m, &[a, a, a, a], vec![home(1, root(0)), home(3, root(0))], body);
    callee(&mut m, &[(Mode::Borrow, a)], a);
    check(&m).unwrap();
    m.fns[0].homes.insert(1, home(2, root(0)));
    bad(&m, "construction");
}
#[test]
fn par_state() {
    let (mut m, a) = start();
    let row = m.tys.intern(TyKind::Tuple([a].into()));
    let rows = m.tys.intern(TyKind::Array(row, 2));
    let s = m.tys.intern(TyKind::Tuple([rows].into()));
    let i = local_at(Types::U32, 1);
    let value = get(a, known_at(row, get(rows, local_at(s, 0), 0), i.clone()), 0);
    let p = field(known_place(field(root(0), 0), i), 0);
    let body = block(vec![bind(2, value)], local_at(a, 2));
    let out = m.tys.intern(TyKind::Array(a, 2));
    let build = Expr::new(out, at(), ExprKind::Build { var: LocalId(1), n: 2, body, call: false });
    tick(&mut m, &[s, Types::U32, a, out], vec![home(2, p)], vec![bind(3, build)]);
    check(&m).unwrap();
    m.fns[0].homes[0].at = known_place(root(3), int(0));
    bad(&m, "visible");
}
#[test]
fn b1_match() {
    let (mut m, a) = start();
    let id = TypeId(0);
    m.types.push(TypeDef { name: "O".into(), kind: TypeDefKind::Enum { variants: vec![("Some".into(), vec![a])] } });
    m.facts.declare(id, true);
    let o = m.tys.intern(TyKind::Enum(id));
    let some = Expr::new(o, at(), ExprKind::Variant { ty: id, tag: 0, fields: vec![fresh(a)] });
    let payload = Expr::new(a, at(), ExprKind::Payload { base: Box::new(local_at(o, 0)), tag: 0, index: 0 });
    let body = vec![bind(1, payload), put(root(0), some), read(local_at(a, 1))];
    tick(&mut m, &[o, a], vec![home(1, Place::Payload(Box::new(root(0)), 0, 0))], body);
    bad(&m, "read");
    m.fns[0].body.as_mut().unwrap().stmts.truncate(1);
    check(&m).unwrap();
    m.fns[0].body.as_mut().unwrap().stmts.push(put(root(1), fresh(a)));
    bad(&m, "writable");
}
#[test]
fn inout_whole() {
    let (mut m, a) = start();
    let s = m.tys.intern(TyKind::Tuple([a; 4].into()));
    let body = vec![
        bind(1, get(a, local_at(s, 0), 3)),
        read(call(Types::UNIT, vec![(Mode::Inout, local_at(s, 0))])),
        read(local_at(a, 1)),
    ];
    tick(&mut m, &[s, a], vec![home(1, field(root(0), 3))], body);
    callee(&mut m, &[(Mode::Inout, s)], Types::UNIT);
    bad(&m, "read");
}
#[test]
fn call_arguments() {
    let (mut m, a) = start();
    let args = vec![(Mode::Inout, local_at(a, 0)), (Mode::Borrow, local_at(a, 1))];
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![bind(1, local_at(a, 0)), read(call(Types::UNIT, args))]);
    callee(&mut m, &[(Mode::Inout, a), (Mode::Borrow, a)], Types::UNIT);
    bad(&m, "argument");
    // Through the home, against the root.
    let args = vec![(Mode::Inout, local_at(a, 1)), (Mode::Borrow, local_at(a, 0))];
    m.fns[0].body.as_mut().unwrap().stmts[1] = read(call(Types::UNIT, args));
    bad(&m, "argument");
}
#[test]
fn copies_and_parts() {
    let (mut m, a) = start();
    let body = vec![bind(1, local_at(a, 0)), bind(2, local_at(a, 1)), read(local_at(a, 0)), read(local_at(a, 1))];
    tick(&mut m, &[a, a, a], vec![home(1, root(0)), home(2, root(0))], body);
    check(&m).unwrap();
    let b = &mut m.fns[0].body.as_mut().unwrap().stmts;
    b.push(put(known_place(root(1), int(0)), one()));
    bad(&m, "home lost at exit");
}
#[test]
fn lost_inout() {
    let (mut m, a) = start();
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![bind(1, fresh(a))]);
    bad(&m, "exit");
    m.fns[0].body.as_mut().unwrap().stmts.push(st(at(), StmtKind::Return(None)));
    bad(&m, "exit");
    m.fns[0].params[0].mode = Mode::Borrow;
    bad(&m, "writable");
}
#[test]
fn result_written() {
    let (mut m, a) = start();
    tick(&mut m, &[a, a, a], vec![home(1, root(2))], vec![bind(1, local_at(a, 0))]);
    let g = &mut m.fns[0];
    g.sret = true;
    g.ret = a;
    g.ret_local = Some(ResultLocal { local: LocalId(2), by: ResultBy::Unnamed });
    let make = || Expr::new(a, sp(), ExprKind::Array(vec![known_at(Types::U32, local_at(a, 1), int(0))]));
    g.body.as_mut().unwrap().value = Some(Box::new(make()));
    bad(&m, "construction");
    let b = m.fns[0].body.as_mut().unwrap();
    b.value = None;
    b.stmts.push(st(at(), StmtKind::Return(Some(make()))));
    bad(&m, "construction");
}
#[test]
fn loop_back_edge() {
    let (mut m, a) = start();
    let body = Block { stmts: vec![read(local_at(a, 1)), put(root(0), fresh(a))], value: None };
    let repeat = st(at(), StmtKind::ForRange { local: LocalId(2), lo: int(0), hi: int(2), inclusive: false, body });
    tick(&mut m, &[a, a, Types::U32], vec![home(1, root(0))], vec![bind(1, local_at(a, 0)), repeat]);
    bad(&m, "read");
}
#[test]
fn span_root() {
    let (mut m, a) = start();
    let s = m.tys.intern(TyKind::Span(a));
    tick(&mut m, &[s, a], vec![home(1, known_place(root(0), int(0)))], vec![bind(1, fresh(a))]);
    bad(&m, "root");
}
#[test]
fn shape_and_ids() {
    let (mut m, a) = start();
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![bind(1, local_at(a, 0))]);
    assert_eq!(verify(&m).unwrap_err().rule, Rule::V38);
    m.fns[0].homes.push(home(1, root(0)));
    bad(&m, "order");
    m.fns[0].homes = vec![home(1, root(1))];
    bad(&m, "root");
    m.fns[0].homes = vec![home(1, root(9))];
    assert_eq!(check(&m).unwrap_err().rule, Rule::V20);
    m.fns[0].homes = vec![home(9, root(0))];
    assert_eq!(check(&m).unwrap_err().rule, Rule::V20);
}

fn yes() -> Expr {
    lit(Types::BOOL, Lit::Bool(true))
}

#[test]
fn window_jump() {
    // A jump past the copy back: lost at the exit, or (of a `continue`) at a read of the next turn.
    for (jump, why) in [(StmtKind::Break(0), "exit"), (StmtKind::Continue(0), "read"), (StmtKind::Return(None), "exit")]
    {
        let (mut m, a) = start();
        let arm = Block { stmts: vec![st(at(), jump)], value: None };
        let branch = st(at(), StmtKind::If(yes(), arm, Block::default()));
        let mut stmts = vec![bind(1, fresh(a)), branch, put(root(0), local_at(a, 1))];
        if why == "read" {
            stmts.insert(0, read(local_at(a, 0)));
        }
        let body = Block { stmts, value: None };
        tick(&mut m, &[a, a], vec![home(1, root(0))], vec![st(at(), StmtKind::While(yes(), body))]);
        bad(&m, why);
    }
}
#[test]
fn nested_writeback() {
    let (mut m, a) = start();
    let arm = Block { stmts: vec![put(root(0), local_at(a, 1))], value: None };
    let branch = st(at(), StmtKind::If(yes(), arm.clone(), arm.clone()));
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![bind(1, fresh(a)), branch]);
    check(&m).unwrap();
    // One arm copies back: lost past the join.
    let b = &mut m.fns[0].body.as_mut().unwrap().stmts;
    b[1] = st(at(), StmtKind::If(yes(), arm, Block::default()));
    bad(&m, "home lost at exit");
    m.fns[0].body.as_mut().unwrap().stmts.push(read(local_at(a, 0)));
    bad(&m, "home read after write");
}
#[test]
fn outside_window() {
    let (mut m, a) = start();
    let write = put(known_place(root(1), int(0)), one());
    let body = vec![bind(1, fresh(a)), write.clone(), put(root(0), local_at(a, 1)), read(local_at(a, 1))];
    tick(&mut m, &[a, a], vec![home(1, root(0))], body);
    check(&m).unwrap();
    m.fns[0].body.as_mut().unwrap().stmts.push(write);
    bad(&m, "home lost at exit");
}
#[test]
fn raw_read() {
    let (mut m, a) = start();
    let body = vec![bind(1, fresh(a)), read(local_at(a, 0)), put(root(0), local_at(a, 1))];
    tick(&mut m, &[a, a], vec![home(1, root(0))], body);
    bad(&m, "home read after write");
}
#[test]
fn root_let() {
    let (mut m, a) = start();
    let body = vec![bind(2, fresh(a)), bind(1, fresh(a)), bind(2, fresh(a)), put(root(2), local_at(a, 1))];
    tick(&mut m, &[a, a, a], vec![home(1, root(2))], body);
    bad(&m, "home read after write");
}
fn returning(m: &mut Module, a: CTy, value: Expr) {
    let g = &mut m.fns[0];
    g.ret = a;
    g.sret = true;
    g.ret_local = Some(ResultLocal { local: LocalId(3), by: ResultBy::Unnamed });
    g.body.as_mut().unwrap().value = Some(Box::new(value));
}
#[test]
fn chain() {
    let (mut m, a) = start();
    let body = vec![bind(1, fresh(a)), bind(2, local_at(a, 1))];
    tick(&mut m, &[a, a, a, a], vec![home(1, root(3)), home(2, root(3))], body);
    returning(&mut m, a, local_at(a, 2));
    check(&m).unwrap();
    result_let(&mut m, a, local_at(a, 2));
    check(&m).unwrap();
    let body = &mut m.fns[0].body.as_mut().unwrap().stmts;
    body.push(read(local_at(a, 1)));
    check(&m).unwrap();
    m.fns[0].body.as_mut().unwrap().stmts.extend([put(root(3), fresh(a)), read(local_at(a, 1))]);
    bad(&m, "home read after write");
}

fn result_let(m: &mut Module, ty: CTy, init: Expr) {
    returning(m, ty, local_at(ty, 3));
    let g = &mut m.fns[0];
    g.ret_local.as_mut().unwrap().by = ResultBy::Let;
    g.body.as_mut().unwrap().stmts.push(bind(3, init));
}

#[test]
fn result_let_needs_every_tail() {
    let (mut m, a) = start();
    let body = vec![bind(1, fresh(a)), bind(2, local_at(a, 1))];
    tick(&mut m, &[a; 4], vec![home(1, root(3)), home(2, root(3))], body);
    let choice = |x| {
        Expr::new(
            a,
            at(),
            ExprKind::IfExpr { cond: Box::new(yes()), then: block(vec![], local_at(a, 2)), else_: block(vec![], x) },
        )
    };
    result_let(&mut m, a, choice(local_at(a, 1)));
    check(&m).unwrap();
    // A tail that is no copy writes the result: the homes on it are lost.
    m.fns[0].body.as_mut().unwrap().stmts[2] = bind(3, choice(fresh(a)));
    check(&m).unwrap();
    m.fns[0].body.as_mut().unwrap().stmts.push(read(local_at(a, 2)));
    bad(&m, "home read after write");
}

#[test]
fn nested_result_let() {
    let (mut m, a) = start();
    tick(&mut m, &[a; 4], vec![home(1, root(3))], vec![bind(1, fresh(a))]);
    let inner = block(vec![bind(3, local_at(a, 1))], local_at(a, 3));
    returning(&mut m, a, Expr::new(a, at(), ExprKind::Block(inner)));
    m.fns[0].ret_local.as_mut().unwrap().by = ResultBy::Let;
    check(&m).unwrap();
    let inner = block(vec![bind(3, fresh(a)), read(local_at(a, 1))], local_at(a, 3));
    m.fns[0].body.as_mut().unwrap().value = Some(Box::new(Expr::new(a, at(), ExprKind::Block(inner))));
    bad(&m, "home read after write");
}

#[test]
fn result_let_needs_the_same_field() {
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let literal = |x| Expr::new(pair, at(), ExprKind::Tuple(vec![x, fresh(a)]));
    let body = vec![bind(1, fresh(a)), bind(2, literal(fresh(a)))];
    tick(&mut m, &[pair, a, pair, pair], vec![home(1, field(root(3), 0))], body);
    result_let(&mut m, pair, literal(local_at(a, 1)));
    check(&m).unwrap();
    let mixed = ExprKind::IfExpr {
        cond: Box::new(yes()),
        then: block(vec![], literal(local_at(a, 1))),
        else_: block(vec![], literal(fresh(a))),
    };
    // A tail that is no copy of the field writes it: lost at a later read.
    for value in [Expr::new(pair, at(), mixed), local_at(pair, 2)] {
        m.fns[0].body.as_mut().unwrap().stmts[2] = bind(3, value);
        check(&m).unwrap();
        m.fns[0].body.as_mut().unwrap().stmts.push(read(local_at(a, 1)));
        bad(&m, "read");
        m.fns[0].body.as_mut().unwrap().stmts.pop();
    }
    m.fns[0].homes.push(home(2, root(3)));
    m.fns[0].body.as_mut().unwrap().stmts.push(read(local_at(a, 1)));
    bad(&m, "read");
}
#[test]
fn choose() {
    let (mut m, a) = start();
    let arm = |l| block(vec![bind(l, fresh(a))], local_at(a, l));
    tick(&mut m, &[a, a, a, a], vec![home(1, root(3)), home(2, root(3))], vec![]);
    let choice = ExprKind::IfExpr { cond: Box::new(yes()), then: arm(1), else_: arm(2) };
    returning(&mut m, a, Expr::new(a, at(), choice));
    check(&m).unwrap();
}
#[test]
fn singing_step() {
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let body = vec![bind(1, fresh(a)), bind(2, fresh(a))];
    tick(&mut m, &[pair, a, a, pair], vec![home(1, field(root(3), 0)), home(2, field(root(3), 1))], body);
    let value = ExprKind::Tuple(vec![local_at(a, 1), local_at(a, 2)]);
    returning(&mut m, pair, Expr::new(pair, at(), value));
    check(&m).unwrap();
}
#[test]
fn build_reads_body() {
    let (mut m, a) = start();
    let x = known_at(Types::U32, local_at(a, 0), int(0));
    let build = Expr::new(a, at(), ExprKind::Build { var: LocalId(2), n: 1, body: block(vec![], x), call: false });
    tick(&mut m, &[a, a, Types::U32], vec![home(1, root(0))], vec![bind(1, build), put(root(0), local_at(a, 1))]);
    bad(&m, "construction");
}

#[test]
fn window_leave() {
    let (mut m, a) = start();
    let arm = Block { stmts: vec![bind(1, fresh(a)), st(at(), StmtKind::Leave(None))], value: None };
    let exits = Expr::new(Types::UNIT, at(), ExprKind::Exits { arms: vec![arm] });
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![read(exits)]);
    bad(&m, "home lost at exit");
}
#[test]
fn writeback_keeps_home() {
    let (mut m, a) = start();
    let body = vec![
        bind(1, fresh(a)),
        bind(2, local_at(a, 1)),
        put(root(0), local_at(a, 2)),
        read(local_at(a, 1)),
        read(local_at(a, 0)),
    ];
    tick(&mut m, &[a, a, a], vec![home(1, root(0)), home(2, root(0))], body);
    check(&m).unwrap();
    m.fns[0].body.as_mut().unwrap().stmts.extend([put(root(0), fresh(a)), read(local_at(a, 1))]);
    bad(&m, "read");
}

#[test]
fn field_writeback_keeps_home() {
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let value = Expr::new(pair, at(), ExprKind::Tuple(vec![local_at(a, 1), fresh(a)]));
    let body = vec![bind(1, fresh(a)), put(root(0), value), read(local_at(a, 1))];
    tick(&mut m, &[pair, a], vec![home(1, field(root(0), 0))], body);
    check(&m).unwrap();
}

#[test]
fn call_view() {
    let (mut m, a) = start();
    let span = m.tys.intern(TyKind::Span(Types::U32));
    let view = Expr::new(span, at(), ExprKind::SpanOf(Box::new(local_at(a, 1))));
    let args = vec![(Mode::Inout, local_at(a, 0)), (Mode::Borrow, local_at(span, 2))];
    let body = vec![bind(1, local_at(a, 0)), bind(2, view), read(call(Types::UNIT, args))];
    tick(&mut m, &[a, a, span], vec![home(1, root(0))], body);
    callee(&mut m, &[(Mode::Inout, a), (Mode::Borrow, span)], Types::UNIT);
    bad(&m, "argument");
}

#[test]
fn call_capture() {
    let (mut m, a) = start();
    let sig = FnSig { params: vec![(Mode::Inout, a)], ret: Types::UNIT };
    let c = m.tys.intern(TyKind::Closure(Box::new(sig)));
    let capture = Expr::new(c, at(), ExprKind::Closure { fn_: FnId(1), caps: vec![local_at(a, 1)] });
    let callee_value = Callee::Value(Box::new(local_at(c, 2)));
    let args = vec![Arg { mode: Mode::Inout, expr: local_at(a, 0) }];
    let run = Expr::new(Types::UNIT, at(), ExprKind::Call { callee: callee_value, args });
    tick(&mut m, &[a, a, c], vec![home(1, root(0))], vec![bind(1, local_at(a, 0)), bind(2, capture), read(run)]);
    callee(&mut m, &[(Mode::Inout, a), (Mode::Borrow, a)], Types::UNIT);
    m.fns[1].env = 1;
    bad(&m, "argument");
}
#[test]
fn window_view() {
    let (mut m, a) = start();
    let span = m.tys.intern(TyKind::Span(Types::U32));
    let view = Expr::new(span, at(), ExprKind::SpanOf(Box::new(local_at(a, 0))));
    let body = vec![bind(2, view), bind(1, fresh(a)), read(local_at(span, 2)), put(root(0), local_at(a, 1))];
    tick(&mut m, &[a, a, span], vec![home(1, root(0))], body);
    bad(&m, "home read after write");
}
#[test]
fn stale_view() {
    let (mut m, a) = start();
    let span = m.tys.intern(TyKind::Span(Types::U32));
    let view = Expr::new(span, at(), ExprKind::SpanOf(Box::new(local_at(a, 1))));
    let body = vec![bind(1, local_at(a, 0)), bind(2, view), put(root(0), fresh(a)), read(local_at(span, 2))];
    tick(&mut m, &[a, a, span], vec![home(1, root(0))], body);
    bad(&m, "read");
}
#[test]
fn alias_writeback() {
    let (mut m, a) = start();
    let alias = st(at(), StmtKind::Alias(LocalId(2), root(0)));
    let body = vec![alias, bind(1, fresh(a)), put(root(2), local_at(a, 1)), read(local_at(a, 1))];
    tick(&mut m, &[a, a, a], vec![home(1, root(0))], body);
    m.fns[0].locals[2].kind = LocalKind::Alias { write: true };
    bad(&m, "read");
}

#[test]
fn root_defined_in_initializer() {
    let (mut m, a) = start();
    let value = Expr::new(a, at(), ExprKind::Block(block(vec![bind(2, fresh(a))], local_at(a, 2))));
    tick(&mut m, &[a, a, a], vec![home(1, root(2))], vec![bind(1, value)]);
    bad(&m, "visible");
}
#[test]
fn disjoint_arguments() {
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let args = vec![
        (Mode::Inout, get(a, local_at(pair, 0), 1)),
        (Mode::Borrow, local_at(a, 1)),
        (Mode::Inout, local_at(a, 2)),
    ];
    let body = vec![
        bind(1, get(a, local_at(pair, 0), 0)),
        bind(2, fresh(a)),
        read(call(Types::UNIT, args)),
        read(local_at(a, 1)),
    ];
    tick(&mut m, &[pair, a, a], vec![home(1, field(root(0), 0))], body);
    callee(&mut m, &[(Mode::Inout, a), (Mode::Borrow, a), (Mode::Inout, a)], Types::UNIT);
    check(&m).unwrap();
}

#[test]
fn another_window_stays_open() {
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let homes = vec![home(1, field(root(0), 0)), home(2, field(root(0), 1))];
    let body = vec![bind(1, fresh(a)), bind(2, fresh(a)), put(field(root(0), 0), local_at(a, 1))];
    tick(&mut m, &[pair, a, a], homes, body);
    bad(&m, "home lost at exit");
}

#[test]
fn payload_is_read_only() {
    let (mut m, a) = start();
    let id = TypeId(0);
    let variants = vec![("Some".into(), vec![a])];
    m.types.push(TypeDef { name: "O".into(), kind: TypeDefKind::Enum { variants } });
    m.facts.declare(id, true);
    let o = m.tys.intern(TyKind::Enum(id));
    let p = Place::Payload(Box::new(root(0)), 0, 0);
    tick(&mut m, &[o, a], vec![home(1, p.clone())], vec![bind(1, fresh(a)), put(p, local_at(a, 1))]);
    let err = check(&m).expect_err("a home written through a payload");
    assert!(err.rule == Rule::V38 && err.message.contains("home not writable"), "{err}");
}

#[test]
fn only_a_copy_type_has_a_home() {
    let (mut m, _) = start();
    let buf = m.tys.intern(TyKind::Buf(Types::U32));
    let owner = m.tys.intern(TyKind::Tuple([buf, Types::U32].into()));
    tick(&mut m, &[owner, owner], vec![home(1, root(0))], vec![]);
    let err = check(&m).expect_err("a home of an owner");
    assert!(err.rule == Rule::V38 && err.message.contains("invalid home local"), "{err}");
}

#[test]
fn call_unknown_root() {
    let (mut m, a) = start();
    // More than alias::MOST distinct captures give a view of unknown storage.
    let sig = FnSig { params: vec![(Mode::Inout, a)], ret: Types::UNIT };
    let c = m.tys.intern(TyKind::Closure(Box::new(sig)));
    let caps = (0..9).map(|i| local_at(a, i)).collect();
    let mut body: Vec<_> = (1..9).map(|i| bind(i, fresh(a))).collect();
    body.push(bind(9, local_at(a, 0)));
    body.push(bind(10, Expr::new(c, at(), ExprKind::Closure { fn_: FnId(1), caps })));
    let args = vec![Arg { mode: Mode::Inout, expr: local_at(a, 0) }];
    let callee_value = Callee::Value(Box::new(local_at(c, 10)));
    body.push(read(Expr::new(Types::UNIT, at(), ExprKind::Call { callee: callee_value, args })));
    tick(&mut m, &[&[a; 10][..], &[c]].concat(), vec![home(9, root(0))], body);
    let mut ps = [(Mode::Borrow, a); 10];
    ps[0].0 = Mode::Inout;
    callee(&mut m, &ps, Types::UNIT);
    m.fns[1].env = 9;
    bad(&m, "argument");
}

#[test]
fn split_second_root_overwritten() {
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let homes = (0..2).map(|i| Home { save: None, local: LocalId(2), part: Some(i), at: root(i) }).collect();
    let value = Expr::new(pair, at(), ExprKind::Tuple(vec![local_at(a, 0), local_at(a, 1)]));
    let body = vec![bind(1, fresh(a)), bind(2, value), put(root(1), fresh(a)), read(get(a, local_at(pair, 2), 1))];
    tick(&mut m, &[a, a, pair], homes, body);
    bad(&m, "home read after write");
}

fn reusable(t: CTy) -> FnDef {
    let p = Param { local: LocalId(0), mode: Mode::Borrow, ty: t };
    let mut g = f(
        "update",
        vec![p],
        t,
        vec![Local::value("b", t), Local::value("o", t)],
        vec![bind(1, local_at(t, 0))],
        local_at(t, 1),
    );
    g.sret = true;
    g.ret_local = Some(ResultLocal { local: LocalId(1), by: ResultBy::Let });
    g.reuse = Some(LocalId(0));
    g
}

fn v40(m: &Module) {
    let err = check(m).expect_err("unsafe reuse");
    assert!(err.rule == Rule::V40 && err.span.is_some(), "{err}");
}

/// An error of V-38 of the function at 0, and none with no `reuse`.
fn reuse_bad(m: &Module, why: &str) {
    let err = check(m).expect_err(why);
    assert!(err.rule == Rule::V38 && err.message.contains(why) && err.span.is_some(), "{why}: {err}");
    let mut plain = m.clone();
    plain.fns[0].reuse = None;
    check(&plain).expect("the body alone");
}

#[test]
fn reuse_contract() {
    let (mut m, a) = start();
    m.fns.push(reusable(a));
    m.fill_all_facts();
    check(&m).unwrap();
    assert_eq!(verify(&m).unwrap_err().rule, Rule::V40);
    let fail = |edit: &dyn Fn(&mut FnDef)| {
        let mut invalid = m.clone();
        edit(&mut invalid.fns[0]);
        v40(&invalid);
    };
    fail(&|g| g.body = None);
    fail(&|g| g.sret = false);
    fail(&|g| g.ret_local = None);
    fail(&|g| g.ret_local.as_mut().unwrap().by = ResultBy::Fields);
    fail(&|g| g.reuse = Some(LocalId(1)));
    fail(&|g| {
        g.locals.push(Local::value("copy", a));
        g.body.as_mut().unwrap().stmts = vec![bind(2, local_at(a, 0)), bind(1, local_at(a, 2))];
        g.reuse = Some(LocalId(2));
    });
    fail(&|g| g.params[0].mode = Mode::Inout);
    fail(&|g| g.params[0].ty = Types::U32);
    // M11-02 K3: of the body, only a use of the parameter after a write of the result.
    let ok = |edit: &dyn Fn(&mut FnDef)| {
        let mut valid = m.clone();
        edit(&mut valid.fns[0]);
        check(&valid).unwrap();
    };
    ok(&|g| g.body.as_mut().unwrap().stmts[0] = bind(1, fresh(a)));
    ok(&|g| {
        let b = g.body.as_mut().unwrap();
        b.stmts =
            vec![read(Expr::new(Types::UNIT, at(), ExprKind::Block(block(std::mem::take(&mut b.stmts), unit()))))];
    });
    ok(&|g| g.body.as_mut().unwrap().stmts.push(bind(1, fresh(a))));
    ok(&|g| {
        g.locals.push(Local::value("before", a));
        g.body.as_mut().unwrap().stmts = vec![bind(2, local_at(a, 0)), bind(1, fresh(a))];
    });
    let mut after = m.clone();
    after.fns[0].body.as_mut().unwrap().stmts.push(read(local_at(a, 0)));
    reuse_bad(&after, "home read after write");
    let span = m.tys.intern(TyKind::Span(Types::U32));
    let view = m.tys.intern(TyKind::Tuple([span].into()));
    let buf = m.tys.intern(TyKind::Buf(Types::U32));
    let owner = m.tys.intern(TyKind::Tuple([buf].into()));
    m.fill_all_facts();
    m.fns[0].params[0].ty = view;
    v40(&m);
    for ty in [view, owner, Types::U32] {
        m.fns[0] = reusable(ty);
        // A view also makes the return look like a later read. Require
        // rejection of the signature itself, before checking the body.
        v40(&m);
        assert!(check(&m).unwrap_err().message.contains("invalid reuse"));
    }
}

#[test]
fn reuse_indirect_reads() {
    let (mut m, a) = start();
    let span = m.tys.intern(TyKind::Span(Types::U32));
    let c = m.tys.intern(TyKind::Closure(Box::new(FnSig { params: vec![], ret: Types::UNIT })));
    m.fns.push(reusable(a));
    callee(&mut m, &[(Mode::Borrow, a)], Types::UNIT);
    m.fns[1].env = 1;
    m.fill_all_facts();
    for k in 0..4 {
        let mut g = reusable(a);
        let (t, def) = match k {
            0 => (a, st(at(), StmtKind::Alias(LocalId(2), root(0)))),
            1 => (span, bind(2, Expr::new(span, at(), ExprKind::SpanOf(Box::new(local_at(a, 0)))))),
            2 => (c, bind(2, Expr::new(c, at(), ExprKind::Closure { fn_: FnId(1), caps: vec![local_at(a, 0)] }))),
            _ => {
                g.homes = vec![home(2, root(0))];
                (a, bind(2, local_at(a, 0)))
            }
        };
        g.locals.push(Local::value("before", t));
        if k == 0 {
            g.locals[2].kind = LocalKind::Alias { write: false };
        }
        let b = g.body.as_mut().unwrap();
        b.stmts.insert(0, def);
        b.stmts.push(read(local_at(t, 2)));
        m.fns[0] = g;
        reuse_bad(&m, "home read after write");
    }
}

#[test]
fn reuse_call() {
    let (mut m, a) = start();
    let body = vec![
        bind(1, local_at(a, 0)),
        bind(2, call(a, vec![(Mode::Borrow, local_at(a, 1))])),
        put(root(0), local_at(a, 2)),
    ];
    tick(&mut m, &[a, a, a], vec![home(1, root(0)), home(2, root(0))], body);
    m.fns.push(reusable(a));
    check(&m).unwrap();
    let mut wrong = m.clone();
    wrong.fns[1].reuse = None;
    bad(&wrong, "construction");
    let mut indirect = m.clone();
    let ptr = indirect.tys.intern(TyKind::FnPtr(Box::new(FnSig { params: vec![(Mode::Borrow, a)], ret: a })));
    indirect.fill_all_facts();
    let callee_value = Callee::Value(Box::new(local_at(ptr, 3)));
    indirect.fns[0].locals.push(Local::value("fun", ptr));
    indirect.fns[0].body.as_mut().unwrap().stmts.insert(0, bind(3, Expr::new(ptr, at(), ExprKind::FnRef(FnId(1)))));
    let args = vec![Arg { mode: Mode::Borrow, expr: local_at(a, 1) }];
    indirect.fns[0].body.as_mut().unwrap().stmts[2] =
        bind(2, Expr::new(a, at(), ExprKind::Call { callee: callee_value, args }));
    bad(&indirect, "construction");
    let mut nested = m.clone();
    let step = call(a, vec![(Mode::Borrow, local_at(a, 1))]);
    let wrapped = Expr::new(a, at(), ExprKind::Block(block(vec![], step)));
    nested.fns[0].body.as_mut().unwrap().stmts[1] = bind(2, wrapped);
    // The call at a tail of the value reuses its argument as a direct one does (M11-02 U2).
    check(&nested).unwrap();
    let mut stale = m.clone();
    stale.fns[0].body.as_mut().unwrap().stmts.push(read(local_at(a, 1)));
    bad(&stale, "read after write");
    let span = m.tys.intern(TyKind::Span(Types::U32));
    let c = m.tys.intern(TyKind::Closure(Box::new(FnSig { params: vec![], ret: Types::UNIT })));
    callee(&mut m, &[(Mode::Borrow, a)], Types::UNIT);
    m.fns[2].env = 1;
    m.fill_all_facts();
    for t in [a, span, c] {
        let mut wrong = m.clone();
        let update = &mut wrong.fns[1];
        update.locals.push(Local::value("other", t));
        update.params.push(Param { local: LocalId(2), mode: Mode::Borrow, ty: t });
        let g = &mut wrong.fns[0];
        let b = g.body.as_mut().unwrap();
        let other = if t == a {
            1
        } else {
            let x = if t == span {
                ExprKind::SpanOf(Box::new(local_at(a, 1)))
            } else {
                ExprKind::Closure { fn_: FnId(2), caps: vec![local_at(a, 1)] }
            };
            g.locals.push(Local::value("v", t));
            b.stmts.insert(1, bind(3, Expr::new(t, at(), x)));
            3
        };
        let i = b.stmts.len() - 2;
        b.stmts[i] = bind(2, call(a, vec![(Mode::Borrow, local_at(a, 1)), (Mode::Borrow, local_at(t, other))]));
        bad(&wrong, "construction");
    }
}

#[test]
fn reuse_unknown_view() {
    let (mut m, a) = start();
    let c = m.tys.intern(TyKind::Closure(Box::new(FnSig { params: vec![], ret: Types::UNIT })));
    let mut g = reusable(a);
    let body = g.body.as_mut().unwrap();
    for i in 2..11 {
        g.locals.push(Local::value("a", a));
        body.stmts.insert(0, bind(i, fresh(a)));
    }
    let caps = (2..11).map(|i| local_at(a, i)).collect();
    g.locals.push(Local::value("c", c));
    body.stmts.insert(9, bind(11, Expr::new(c, at(), ExprKind::Closure { fn_: FnId(1), caps })));
    body.stmts.push(read(local_at(c, 11)));
    m.fns.push(g);
    callee(&mut m, &[(Mode::Borrow, a); 9], Types::UNIT);
    m.fns[1].env = 9;
    m.fill_all_facts();
    reuse_bad(&m, "unknown view");
}

/// M11-02 K3: the `reuse` parameter is a name of V-38 at the result. A use of
/// it after a write of the result through a home there is an error, and a
/// call made there may read it as its `reuse` argument alone (by its name or
/// one with a home at it), also in a loop it returns from.
#[test]
fn reuse_names_the_result() {
    let (mut m, a) = start();
    let mut g = reusable(a);
    g.locals.extend([Local::value("n", a), Local::value("c", a)]);
    m.fns.push(g);
    m.fns.push(reusable(a));
    m.fns[1].name = "step".into();
    m.fns[1].locals.push(Local::value("other", a));
    m.fns[1].params.push(Param { local: LocalId(2), mode: Mode::Borrow, ty: a });
    m.fill_all_facts();
    let with = |homes: Vec<Home>, stmts: Vec<Stmt>| {
        let mut m = m.clone();
        m.fns[0].homes = homes;
        m.fns[0].body.as_mut().unwrap().stmts = stmts;
        m
    };
    let (b, n, c) = (|| local_at(a, 0), || local_at(a, 2), || local_at(a, 3));
    let step = |x: Expr, y: Expr| call(a, vec![(Mode::Borrow, x), (Mode::Borrow, y)]);
    // Through a local at the result: b read before it, not after.
    check(&with(vec![home(2, root(1))], vec![read(b()), bind(2, b()), bind(1, n())])).unwrap();
    reuse_bad(&with(vec![home(2, root(1))], vec![bind(2, b()), read(b()), bind(1, n())]), "home read after write");
    // b is a name at the result even as the root of n at b: lost by a write of the result itself.
    reuse_bad(&with(vec![home(2, root(0))], vec![bind(2, b()), bind(1, fresh(a)), read(b())]), "home read after write");
    // The `reuse` argument b, or n at b; not b as another argument too.
    check(&with(vec![], vec![bind(3, fresh(a)), bind(1, step(b(), c()))])).unwrap();
    check(&with(vec![home(2, root(0))], vec![bind(3, fresh(a)), bind(2, b()), bind(1, step(n(), c()))])).unwrap();
    reuse_bad(&with(vec![], vec![bind(1, step(b(), b()))]), "construction");
    reuse_bad(&with(vec![home(2, root(0))], vec![bind(2, b()), bind(1, step(b(), n()))]), "construction");
    // A loop: a call returned leaves no write for its next turn; one kept in n at the result does.
    let looped = |homes, last: Stmt| {
        let mut m = with(homes, vec![bind(3, fresh(a)), st(at(), StmtKind::While(yes(), block(vec![last], unit())))]);
        m.fns[0].ret_local.as_mut().unwrap().by = ResultBy::Unnamed;
        m.fns[0].body.as_mut().unwrap().value = Some(Box::new(b()));
        m
    };
    check(&looped(vec![], st(at(), StmtKind::Return(Some(step(b(), c())))))).unwrap();
    // The V-13 of an assignment is at its tail, as of a function with homes.
    let mut made = with(
        vec![],
        vec![
            bind(1, b()),
            put(root(1), Expr::new(a, at(), ExprKind::Array(vec![known_at(Types::U32, local_at(a, 1), int(0))]))),
        ],
    );
    assert!(check(&made).unwrap_err().message.contains("overlap during construction"));
    made.fns[0].reuse = None;
    assert_eq!(check(&made).unwrap_err().rule, Rule::V13);
    reuse_bad(&looped(vec![home(2, root(1))], bind(2, step(b(), c()))), "home read");
}

#[test]
fn reuse_place_argument() {
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let dest = field(root(0), 0);
    let arg = || get(a, local_at(pair, 0), 0);
    let body = vec![bind(1, call(a, vec![(Mode::Borrow, arg())])), put(dest.clone(), local_at(a, 1))];
    tick(&mut m, &[pair, a], vec![home(1, dest)], body);
    m.fns.push(reusable(a));
    check(&m).unwrap();
    let mut stale = m.clone();
    stale.fns[0].body.as_mut().unwrap().stmts.insert(1, read(arg()));
    bad(&stale, "home read after write");
    // Another borrow of the place overlaps the output.
    let update = &mut m.fns[1];
    update.locals.push(Local::value("other", a));
    update.params.push(Param { local: LocalId(2), mode: Mode::Borrow, ty: a });
    m.fns[0].body.as_mut().unwrap().stmts[0] = bind(1, call(a, vec![(Mode::Borrow, arg()), (Mode::Borrow, arg())]));
    bad(&m, "construction");
}

/// M11-02 K2c: an element of a split tuple made where its `reuse` argument is (`(push(l, x), 1)`);
/// the exception is of that argument only: not of another element, another argument, or a call
/// that does not reuse it.
#[test]
fn reuse_element() {
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, Types::U32].into()));
    let tuple = |args: Vec<Expr>, second: Expr| {
        let first = call(a, args.into_iter().map(|x| (Mode::Borrow, x)).collect());
        bind(1, Expr::new(pair, at(), ExprKind::Tuple(vec![first, second])))
    };
    let back = put(root(0), get(a, local_at(pair, 1), 0));
    let homes = vec![Home { save: None, local: LocalId(1), part: Some(0), at: root(0) }];
    tick(&mut m, &[a, pair], homes, vec![tuple(vec![local_at(a, 0)], one()), back]);
    m.fns.push(reusable(a));
    check(&m).unwrap();
    let mut other = m.clone();
    other.fns[0].body.as_mut().unwrap().stmts[0] =
        tuple(vec![local_at(a, 0)], known_at(Types::U32, local_at(a, 0), int(0)));
    bad(&other, "construction");
    let mut not_reused = m.clone();
    not_reused.fns[1].reuse = None;
    bad(&not_reused, "construction");
    let update = &mut m.fns[1];
    update.locals.push(Local::value("other", a));
    update.params.push(Param { local: LocalId(2), mode: Mode::Borrow, ty: a });
    m.fns[0].body.as_mut().unwrap().stmts[0] = tuple(vec![local_at(a, 0), local_at(a, 0)], one());
    bad(&m, "construction");
}

#[test]
fn reuse_needs_identical_storage() {
    let (mut m, a) = start();
    // V-13 paths overlap at an index. That alone does not prove the
    // identity of the two slots required for the V-38 exception.
    let rows = m.tys.intern(TyKind::Array(a, 2));
    let target = known_place(root(0), int(1));
    let body = vec![
        bind(1, known_at(a, local_at(rows, 0), int(0))),
        bind(2, call(a, vec![(Mode::Borrow, local_at(a, 1))])),
        put(target.clone(), local_at(a, 2)),
    ];
    let homes = vec![home(1, known_place(root(0), int(0))), home(2, target)];
    tick(&mut m, &[rows, a, a], homes, body);
    m.fns.push(reusable(a));
    bad(&m, "construction");
}

#[test]
fn saved_element() {
    let (mut m, a) = start();
    let u = Types::U32;
    let element = |b, i| {
        Expr::new(
            u,
            at(),
            ExprKind::Index { base: Box::new(local_at(a, b)), index: Box::new(i), bounds: Bounds::Checked },
        )
    };
    let mut writer = home(2, root(0));
    writer.save = Some(LocalId(4));
    let body = vec![
        bind(1, local_at(a, 0)),
        bind(3, int(0)),
        bind(2, call(a, vec![(Mode::Borrow, local_at(a, 1))])),
        bind(4, element(1, local_at(u, 3))),
        put(root(0), local_at(a, 2)),
    ];
    tick(&mut m, &[a, a, a, u, u], vec![home(1, root(0)), writer], body);
    m.fns.push(reusable(a));
    check(&m).unwrap();
    let recorded = |mut m: Module, want| {
        m.form = Form::Normal;
        crate::lower::storage_and_moves(&mut m, &Default::default());
        check(&m).unwrap();
        assert_eq!(m.fns[0].saved_reads().len(), want, "{}", crate::dump(&m));
    };
    recorded(m.clone(), 1);
    // Only the base may read x1. Catch the stale index before checking its type.
    let mut stale = m.clone();
    stale.fns[0].body.as_mut().unwrap().stmts[3] = bind(4, element(1, local_at(a, 1)));
    let err = check(&stale).unwrap_err();
    assert_eq!(err.rule, Rule::V38);
    assert_eq!(err.message, "extra use after saved reuse");
    let mut constant = m.clone();
    constant.consts.push(ConstDef::new("I".into(), u, at(), DefId(0), ConstInit::Expr(int(0))));
    constant.fns[0].body.as_mut().unwrap().stmts[3] =
        bind(4, element(1, Expr::new(u, at(), ExprKind::Const(ConstId(0)))));
    bad(&constant, "saved");
    recorded(constant.clone(), 0);
    let mut values = crate::values::Values::default();
    let v = values.intern(&constant, u, crate::values::ValueNode::Scalar(0));
    constant.values = values;
    constant.settle(ConstId(0), Outcome::Value(v));
    check(&constant).unwrap();
    recorded(constant, 1);

    // The original index is known only after a guard which can panic.
    let mut guarded = m.clone();
    guarded.form = Form::Normal;
    guarded.messages.push("late".into());
    let b = &mut guarded.fns[0].body.as_mut().unwrap().stmts;
    b[1] = bind(3, known_at(u, local_at(a, 0), int(0)));
    b[3] = bind(4, known_at(u, local_at(a, 1), local_at(u, 3)));
    let cond = Expr::new(
        Types::BOOL,
        at(),
        ExprKind::Cmp { op: CmpOp::Ge, lhs: Box::new(local_at(u, 3)), rhs: Box::new(one()) },
    );
    let stop = read(Expr::new(
        Types::UNIT,
        at(),
        ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: vec![] },
    ));
    b.insert(
        3,
        st(at(), StmtKind::If(cond, Block { stmts: vec![stop], value: None }, Block { stmts: vec![], value: None })),
    );
    bad(&guarded, "saved index not known");
    recorded(guarded, 0);
    let reject = |edit: &dyn Fn(&mut Vec<Stmt>)| {
        let mut wrong = m.clone();
        edit(&mut wrong.fns[0].body.as_mut().unwrap().stmts);
        bad(&wrong, "saved");
        recorded(wrong, 0);
    };
    let arm = |stmt| {
        st(at(), StmtKind::If(yes(), Block { stmts: vec![stmt], value: None }, Block { stmts: vec![], value: None }))
    };
    reject(&|s| s.insert(3, put(root(3), one())));
    for local in [LocalId(3), LocalId(4)] {
        let body = Block { stmts: vec![], value: None };
        let repeat = st(at(), StmtKind::ForRange { local, lo: int(0), hi: int(2), inclusive: false, body });
        reject(&|s| s.insert(3, repeat.clone()));
    }
    reject(&|s| s.insert(1, bind(4, int(0))));
    reject(&|s| s.insert(1, arm(bind(4, int(0)))));
    let mut late = m.clone();
    late.fns[0].body.as_mut().unwrap().stmts.swap(1, 2);
    bad(&late, "invalid saved index");
    recorded(late, 0);
    reject(&|s| s.swap(2, 3));
    reject(&|s| s[3] = bind(4, int(0)));
    reject(&|s| s[3] = arm(s[3].clone()));
    reject(&|s| s.insert(3, arm(st(at(), StmtKind::Return(None)))));
    reject(&|s| s[3] = bind(4, element(2, int(0))));
    reject(&|s| s[3] = bind(4, known_at(u, local_at(a, 1), binary(BinOp::Add, int(0), int(0)))));
    reject(&|s| s.insert(4, read(local_at(a, 1))));
    reject(&|s| s.insert(3, read(element(1, int(0)))));
    let mut wrong = m.clone();
    wrong.fns[0].homes[1].save = Some(LocalId(3));
    bad(&wrong, "saved");
    let mut wrong = m.clone();
    wrong.fns[0].locals.push(Local::value("missing", u));
    wrong.fns[0].homes[1].save = Some(LocalId(5));
    bad(&wrong, "saved");
    for t in [Types::BOOL, a] {
        let outer = m.tys.intern(TyKind::Array(t, 1));
        let mut wrong = m.clone();
        let g = &mut wrong.fns[0];
        for l in &mut g.locals[..3] {
            l.ty = outer;
        }
        g.params[0].ty = outer;
        g.locals[4].ty = t;
        let body = &mut g.body.as_mut().unwrap().stmts;
        body[0] = bind(1, local_at(outer, 0));
        body[2] = bind(2, call(outer, vec![(Mode::Borrow, local_at(outer, 1))]));
        body[3] = bind(4, known_at(t, local_at(outer, 1), int(0)));
        body[4] = put(root(0), local_at(outer, 2));
        wrong.fns[1] = reusable(outer);
        wrong.fill_all_facts();
        bad(&wrong, "saved");
        recorded(wrong, 0);
    }
    m.fill_all_facts();
    let mut wrong = m.clone();
    let g = &mut wrong.fns[0];
    g.locals.push(Local { name: "alias".into(), ty: a, kind: LocalKind::Alias { write: false } });
    let body = &mut g.body.as_mut().unwrap().stmts;
    body[3] = bind(4, element(5, int(0)));
    body.insert(2, st(at(), StmtKind::Alias(LocalId(5), root(1))));
    bad(&wrong, "saved");
    recorded(wrong, 0);
    let mut wrong = m.clone();
    let span = wrong.tys.intern(TyKind::Span(u));
    let g = &mut wrong.fns[0];
    g.locals.push(Local::value("v", span));
    let body = &mut g.body.as_mut().unwrap().stmts;
    body.insert(2, bind(5, Expr::new(span, at(), ExprKind::SpanOf(Box::new(local_at(a, 1))))));
    body.push(read(local_at(span, 5)));
    wrong.fill_all_facts();
    bad(&wrong, "saved");
    recorded(wrong, 0);
    let mut wrong = m.clone();
    // A different logical copy on the same storage cannot own this save.
    let g = &mut wrong.fns[0];
    g.locals.push(Local::value("other", a));
    let b = &mut g.body.as_mut().unwrap().stmts;
    b[3] = bind(4, element(5, int(0)));
    b.insert(1, bind(5, local_at(a, 0)));
    g.homes.push(home(5, root(0)));
    bad(&wrong, "saved");
    let mut wrong = m.clone();
    // A real home of the argument, but on another array.
    let g = &mut wrong.fns[0];
    g.locals.push(Local::value("other", a));
    let b = &mut g.body.as_mut().unwrap().stmts;
    b[0] = bind(1, local_at(a, 5));
    b.insert(0, bind(5, fresh(a)));
    g.homes[0].at = root(5);
    bad(&wrong, "saved");
    recorded(wrong, 0);
    let mut wrong = m.clone();
    let closure = wrong.tys.intern(TyKind::Closure(Box::new(FnSig { params: vec![], ret: Types::UNIT })));
    callee(&mut wrong, &[(Mode::Borrow, a)], Types::UNIT);
    wrong.fns[2].env = 1;
    let g = &mut wrong.fns[0];
    g.locals.push(Local::value("captured", closure));
    let b = &mut g.body.as_mut().unwrap().stmts;
    b.insert(2, bind(5, Expr::new(closure, at(), ExprKind::Closure { fn_: FnId(2), caps: vec![local_at(a, 1)] })));
    b.push(read(local_at(closure, 5)));
    wrong.fill_all_facts();
    bad(&wrong, "saved");
    recorded(wrong, 0);
    let mut wrong = m.clone();
    wrong.fns[0].homes.remove(0);
    bad(&wrong, "saved");
    let b = &mut wrong.fns[0].body.as_mut().unwrap().stmts;
    b[2] = bind(2, call(a, vec![(Mode::Borrow, local_at(a, 0))]));
    b[3] = bind(4, element(0, int(0)));
    bad(&wrong, "invalid saved element");
    let mut wrong = m.clone();
    let g = &mut wrong.fns[0];
    g.locals.push(Local { name: "index".into(), ty: u, kind: LocalKind::Alias { write: false } });
    let b = &mut g.body.as_mut().unwrap().stmts;
    b[3] = bind(4, element(1, local_at(u, 5)));
    b.insert(2, st(at(), StmtKind::Alias(LocalId(5), root(3))));
    bad(&wrong, "saved");
    recorded(wrong, 0);
    let mut wrong = m.clone();
    wrong.fns[1].reuse = None;
    bad(&wrong, "saved");
    wrong.fns[1].body.as_mut().unwrap().stmts[0] = bind(1, fresh(a));
    recorded(wrong, 0);
    let mut wrong = m.clone();
    let g = &mut wrong.fns[1];
    g.params.push(Param { local: LocalId(2), mode: Mode::Inout, ty: u });
    g.locals.push(Local::value("p", u));
    g.body.as_mut().unwrap().stmts.push(put(root(2), one()));
    wrong.fns[0].body.as_mut().unwrap().stmts[2] =
        bind(2, call(a, vec![(Mode::Borrow, local_at(a, 1)), (Mode::Inout, local_at(u, 3))]));
    let mut narrow = wrong.clone();
    narrow.fns[1].body.as_mut().unwrap().stmts.pop();
    narrow.writes = crate::writes::module(&narrow);
    bad(&narrow, "saved");
    recorded(narrow, 0);
    bad(&wrong, "saved");
    recorded(wrong, 0);
}

fn repeat(stmts: Vec<Stmt>) -> Stmt {
    let body = Block { stmts, value: None };
    st(at(), StmtKind::ForRange { local: LocalId(2), lo: int(0), hi: int(2), inclusive: false, body })
}
fn when(stmts: Vec<Stmt>) -> Stmt {
    st(at(), StmtKind::If(yes(), Block { stmts, value: None }, Block::default()))
}
fn stop(m: &mut Module) -> Stmt {
    m.messages.push("stop".into());
    read(Expr::new(Types::UNIT, at(), ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: vec![] }))
}

#[test]
fn exits_copy_back() {
    let (mut m, a) = start();
    let leave = || st(at(), StmtKind::Leave(None));
    let back = || put(root(0), local_at(a, 1));
    let exits = |first| {
        let arms = vec![Block { stmts: vec![when(first)], value: None }, Block { stmts: vec![back()], value: None }];
        read(Expr::new(Types::UNIT, at(), ExprKind::Exits { arms }))
    };
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![bind(1, fresh(a)), exits(vec![back(), leave()])]);
    check(&m).unwrap();
    // The path that leaves does not copy back, the one that falls through the last arm does.
    m.fns[0].body.as_mut().unwrap().stmts[1] = exits(vec![leave()]);
    bad(&m, "home lost at exit");
}

#[test]
fn loop_turns() {
    let (mut m, a) = start();
    // The update in a loop, `for … { l = push(l, y) }` (M11-02 K1): its turn copies back.
    let update = || bind(1, call(a, vec![(Mode::Borrow, local_at(a, 0))]));
    let back = || put(root(0), local_at(a, 1));
    tick(&mut m, &[a, a, Types::U32], vec![home(1, root(0))], vec![repeat(vec![update(), back()])]);
    m.fns.push(reusable(a));
    check(&m).unwrap();
    // A turn, or its `continue`, that does not: lost at the call of the next turn.
    let skip = when(vec![st(at(), StmtKind::Continue(0))]);
    for stmts in [vec![update()], vec![update(), skip, back()]] {
        m.fns[0].body.as_mut().unwrap().stmts[0] = repeat(stmts);
        bad(&m, "read");
    }
}

#[test]
fn return_in_loop() {
    let (mut m, a) = start();
    // A `return` of a later turn, after the turn before lost the root.
    let ret = when(vec![st(at(), StmtKind::Return(None))]);
    let body = Block { stmts: vec![ret, bind(1, fresh(a))], value: None };
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![st(at(), StmtKind::While(yes(), body))]);
    bad(&m, "loop");
    // The `return` of a value writes the result: of no use of the turn before.
    let (mut m, a) = start();
    let ret = when(vec![st(at(), StmtKind::Return(Some(local_at(a, 1))))]);
    tick(&mut m, &[a, a, Types::U32, a], vec![home(1, root(3))], vec![repeat(vec![bind(1, fresh(a)), ret])]);
    returning(&mut m, a, fresh(a));
    check(&m).unwrap();
}

#[test]
fn panic_asks_nothing() {
    let (mut m, a) = start();
    let early = when(vec![st(at(), StmtKind::Return(None))]);
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![bind(1, fresh(a)), early, put(root(0), local_at(a, 1))]);
    bad(&m, "home lost at exit");
    let s = stop(&mut m);
    m.fns[0].body.as_mut().unwrap().stmts[1] = when(vec![s.clone()]);
    check(&m).unwrap();
    m.fns[0].body.as_mut().unwrap().stmts[2] = s;
    check(&m).unwrap();
}

#[test]
fn roots_are_not_forgotten() {
    // After the last use of a root: the write through a home loses it for a view of it, and at the exit.
    let (mut m, a) = start();
    let span = m.tys.intern(TyKind::Span(Types::U32));
    let view = Expr::new(span, at(), ExprKind::SpanOf(Box::new(local_at(a, 3))));
    let body = vec![bind(3, fresh(a)), bind(2, view), bind(1, fresh(a)), read(local_at(span, 2))];
    tick(&mut m, &[a, a, span, a], vec![home(1, root(3))], body);
    bad(&m, "home read after write");
    let (mut m, a) = start();
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![bind(1, call(a, vec![(Mode::Borrow, local_at(a, 0))]))]);
    m.fns.push(reusable(a));
    bad(&m, "home lost at exit");
}

#[test]
fn reuse_argument_lost() {
    let (mut m, a) = start();
    let update = |l| call(a, vec![(Mode::Borrow, local_at(a, l))]);
    let choice = ExprKind::IfExpr {
        cond: Box::new(yes()),
        then: block(vec![], local_at(a, 1)),
        else_: block(vec![], update(1)),
    };
    let body = vec![bind(1, local_at(a, 0)), bind(2, Expr::new(a, at(), choice)), put(root(0), local_at(a, 2))];
    tick(&mut m, &[a, a, a], vec![home(1, root(0)), home(2, root(0))], body);
    m.fns.push(reusable(a));
    check(&m).unwrap();
    // The argument read after the arm that reuses it.
    let mut wrong = m.clone();
    wrong.fns[0].body.as_mut().unwrap().stmts.insert(2, read(local_at(a, 1)));
    bad(&wrong, "home read after write");
    // Lost before the call.
    let mut wrong = m.clone();
    wrong.fns[0].body.as_mut().unwrap().stmts.insert(1, put(root(0), fresh(a)));
    bad(&wrong, "home read after write");
    // The same name: no reuse, as of V-13 with no home.
    let b = &mut m.fns[0].body.as_mut().unwrap().stmts;
    b.truncate(1);
    b.push(put(root(0), update(0)));
    m.fns[0].homes.pop();
    let err = check(&m).unwrap_err();
    assert!(err.rule == Rule::V38 && err.message.contains("construction"), "{err}");
}

#[test]
fn writes_through_names() {
    let (mut m, a) = start();
    let alias = st(at(), StmtKind::Alias(LocalId(2), root(0)));
    let step = |l| read(call(Types::UNIT, vec![(Mode::Inout, local_at(a, l))]));
    let body = vec![bind(1, local_at(a, 0)), alias, step(2), read(local_at(a, 0))];
    tick(&mut m, &[a, a, a], vec![home(1, root(0))], body);
    m.fns[0].locals[2].kind = LocalKind::Alias { write: true };
    callee(&mut m, &[(Mode::Inout, a)], Types::UNIT);
    // Through an alias of the root: the root is not lost.
    check(&m).unwrap();
    // Through the home, not copied back.
    m.fns[0].body.as_mut().unwrap().stmts[2] = step(1);
    bad(&m, "home read after write");
    // An output on the place of an `inout` argument.
    let (mut m, a) = start();
    let body = vec![bind(1, call(a, vec![(Mode::Inout, local_at(a, 0))])), put(root(0), local_at(a, 1))];
    tick(&mut m, &[a, a], vec![home(1, root(0))], body);
    callee(&mut m, &[(Mode::Inout, a)], a);
    bad(&m, "construction");
}

#[test]
fn index_not_restored() {
    // The path of an index is of any element: a copy back there restores nothing.
    let (mut m, a) = start();
    let rows = m.tys.intern(TyKind::Array(a, 2));
    let body = vec![bind(1, fresh(a)), put(known_place(root(0), int(1)), local_at(a, 1))];
    tick(&mut m, &[rows, a], vec![home(1, known_place(root(0), int(0)))], body);
    bad(&m, "home lost at exit");
}

#[test]
fn field_copy_back_keeps_whole() {
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let body = vec![bind(1, local_at(pair, 0)), put(field(root(0), 0), get(a, local_at(pair, 1), 0))];
    tick(&mut m, &[pair, pair], vec![home(1, root(0))], body);
    check(&m).unwrap();
    m.fns[0].body.as_mut().unwrap().stmts[0] = bind(1, fresh_pair(pair, a));
    bad(&m, "home lost at exit");
}
fn fresh_pair(pair: CTy, a: CTy) -> Expr {
    Expr::new(pair, at(), ExprKind::Tuple(vec![fresh(a), fresh(a)]))
}

#[test]
fn arms_undo() {
    // An arm that loses and copies back, then one that reads: each from the state before them.
    let (mut m, a) = start();
    let then = Block { stmts: vec![bind(1, fresh(a)), put(root(0), local_at(a, 1))], value: None };
    let other = |stmts| Block { stmts, value: None };
    let branch = |e| st(at(), StmtKind::If(yes(), then.clone(), e));
    let body = vec![branch(other(vec![read(local_at(a, 0)), bind(2, local_at(a, 0))])), read(local_at(a, 0))];
    tick(&mut m, &[a, a, a], vec![home(1, root(0)), home(2, root(0))], body);
    check(&m).unwrap();
    let lose = other(vec![read(local_at(a, 0)), bind(2, fresh(a))]);
    m.fns[0].body.as_mut().unwrap().stmts[0] = branch(lose);
    bad(&m, "home read after write");
}

#[test]
fn unknown_view_while_lost() {
    let (mut m, a) = start();
    let sig = FnSig { params: vec![], ret: Types::UNIT };
    let c = m.tys.intern(TyKind::Closure(Box::new(sig)));
    let caps = (0..9).map(|i| local_at(a, i)).collect();
    let mut body: Vec<_> = (1..9).map(|i| bind(i, fresh(a))).collect();
    body.push(bind(10, Expr::new(c, at(), ExprKind::Closure { fn_: FnId(1), caps })));
    body.push(bind(9, fresh(a)));
    body.push(put(root(0), local_at(a, 9)));
    body.push(read(local_at(c, 10)));
    tick(&mut m, &[&[a; 10][..], &[c]].concat(), vec![home(9, root(0))], body);
    callee(&mut m, &[(Mode::Borrow, a); 9], Types::UNIT);
    m.fns[1].env = 9;
    m.fill_all_facts();
    check(&m).unwrap();
    m.fns[0].body.as_mut().unwrap().stmts.swap(10, 11);
    bad(&m, "unknown view");
}

fn arms2(then: Vec<Stmt>, else_: Vec<Stmt>) -> Stmt {
    st(at(), StmtKind::If(yes(), Block { stmts: then, value: None }, Block { stmts: else_, value: None }))
}
fn times(var: u32, body: Vec<Stmt>) -> Stmt {
    let body = Block { stmts: body, value: None };
    st(at(), StmtKind::ForRange { local: LocalId(var), lo: int(0), hi: int(2), inclusive: false, body })
}
fn one_elem(l: u32) -> Stmt {
    put(known_place(root(l), int(0)), one())
}

#[test]
fn t_unknown_view_in_a_loop() {
    // A later turn reads through the closure the root its body lost.
    let (mut m, a) = start();
    let c = m.tys.intern(TyKind::Closure(Box::new(FnSig { params: vec![], ret: Types::UNIT })));
    let caps = (0..9).map(|i| local_at(a, i)).collect();
    let mut body: Vec<_> = (1..9).map(|i| bind(i, fresh(a))).collect();
    body.push(bind(9, local_at(a, 0)));
    body.push(bind(10, Expr::new(c, at(), ExprKind::Closure { fn_: FnId(1), caps })));
    let kind = ExprKind::Call { callee: Callee::Value(Box::new(local_at(c, 10))), args: vec![] };
    let run = read(Expr::new(Types::UNIT, at(), kind));
    body.push(times(11, vec![run, one_elem(9)]));
    body.push(put(root(0), local_at(a, 9)));
    tick(&mut m, &[&[a; 10][..], &[c, Types::U32]].concat(), vec![home(9, root(0))], body);
    callee(&mut m, &[(Mode::Borrow, a); 9], Types::UNIT);
    m.fns[1].env = 9;
    m.fill_all_facts();
    bad(&m, "used in a loop");
}

#[test]
fn t_let_of_a_root_in_an_arm() {
    // A `let` of a root in an arm keeps it of before the loop.
    let (mut m, a) = start();
    let maybe = arms2(vec![bind(1, fresh(a))], vec![]);
    let body =
        vec![bind(1, fresh(a)), bind(2, local_at(a, 1)), times(3, vec![maybe, read(local_at(a, 1)), one_elem(2)])];
    tick(&mut m, &[a, a, a, Types::U32], vec![home(2, root(1))], body);
    bad(&m, "used in a loop");
}

#[test]
fn t_restored_on_every_path_out_of_loops() {
    // The back edge removes none of the places restored on the paths that leave.
    let (mut m, a) = start();
    let inner = st(
        at(),
        StmtKind::While(yes(), Block { stmts: vec![arms2(vec![st(at(), StmtKind::Break(1))], vec![])], value: None }),
    );
    let outer =
        st(at(), StmtKind::While(yes(), Block { stmts: vec![put(root(0), local_at(a, 1)), inner], value: None }));
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![bind(1, fresh(a)), outer, read(local_at(a, 0))]);
    check(&m).unwrap();
    let arm = arms2(vec![put(root(0), local_at(a, 1)), st(at(), StmtKind::Break(0))], vec![]);
    let w = st(at(), StmtKind::While(yes(), Block { stmts: vec![arm], value: None }));
    m.fns[0].body.as_mut().unwrap().stmts[1] = w;
    check(&m).unwrap();
}

#[test]
fn t_undo_keeps_positions() {
    // An arm undone puts a place it restored back where it was.
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let homes = vec![home(1, field(root(0), 0)), home(2, field(root(0), 1))];
    let arm = vec![one_elem(2), put(field(root(0), 0), local_at(a, 1)), put(field(root(0), 1), local_at(a, 2))];
    let other = vec![read(get(a, local_at(pair, 0), 0))];
    let body = vec![
        bind(1, get(a, local_at(pair, 0), 0)),
        bind(2, get(a, local_at(pair, 0), 1)),
        one_elem(1),
        arms2(arm, other),
        put(field(root(0), 0), local_at(a, 1)),
        put(field(root(0), 1), local_at(a, 2)),
    ];
    tick(&mut m, &[pair, a, a], homes, body);
    bad(&m, "home read after write");
}

#[test]
fn t_home_restored_by_its_own_write() {
    // A home lost by a write of its root is restored by its own write.
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let body = vec![
        bind(1, get(a, local_at(pair, 0), 0)),
        put(field(root(0), 0), fresh(a)),
        put(root(1), fresh(a)),
        read(local_at(a, 1)),
        put(field(root(0), 0), local_at(a, 1)),
    ];
    tick(&mut m, &[pair, a], vec![home(1, field(root(0), 0))], body);
    check(&m).unwrap();
}

#[test]
fn t_restore_is_of_one_root() {
    // A split tuple names two roots: a write of part 0 restores not part 1.
    let (mut m, a) = start();
    let pair = m.tys.intern(TyKind::Tuple([a, a].into()));
    let homes = (0..2).map(|i| Home { save: None, local: LocalId(2), part: Some(i), at: root(i) }).collect();
    let value = Expr::new(pair, at(), ExprKind::Tuple(vec![local_at(a, 0), local_at(a, 1)]));
    let body = vec![
        bind(1, fresh(a)),
        bind(2, value),
        put(root(0), fresh(a)),
        put(root(1), fresh(a)),
        put(field(root(2), 0), fresh(a)),
        put(root(0), get(a, local_at(pair, 2), 0)),
        read(get(a, local_at(pair, 2), 1)),
    ];
    tick(&mut m, &[a, a, pair], homes, body);
    bad(&m, "home read after write");
}

#[test]
fn t_loop_variable_home_is_read_only() {
    // A home at an element of a loop variable index is not written through.
    let (mut m, a) = start();
    let rows = m.tys.intern(TyKind::Array(a, 2));
    let all = Expr::new(rows, at(), ExprKind::Array(vec![fresh(a), fresh(a)]));
    let elem = known_at(a, local_at(rows, 0), local_at(Types::U32, 2));
    let at_i = known_place(root(0), local_at(Types::U32, 2));
    let body = vec![bind(0, all), times(2, vec![bind(1, elem), one_elem(1)])];
    let mut g = f(
        "local_rows",
        vec![],
        Types::UNIT,
        vec![Local::value("x0", rows), Local::value("x1", a), Local::value("x2", Types::U32)],
        body,
        unit(),
    );
    g.homes = vec![home(1, at_i)];
    m.fns.push(g);
    m.fill_all_facts();
    bad(&m, "home not writable");
}

#[test]
fn t_write_through_a_view_of_a_lost_root() {
    // A write through a view of a lost root is no use of it.
    let (mut m, a) = start();
    let span = m.tys.intern(TyKind::Span(Types::U32));
    let view = Expr::new(span, at(), ExprKind::SpanOf(Box::new(local_at(a, 0))));
    let other = Expr::new(span, at(), ExprKind::SpanOf(Box::new(local_at(a, 3))));
    let body =
        vec![bind(3, fresh(a)), bind(2, view), bind(1, fresh(a)), put(root(2), other), put(root(0), local_at(a, 1))];
    tick(&mut m, &[a, a, span, a], vec![home(1, root(0))], body);
    check(&m).unwrap();
}

/// h = x9 at x0; the closure captures x1..x9 (9 places: an unknown view). `tail` runs it.
fn unknown_view_of_a_name(tail: impl Fn(CTy, Stmt, Stmt) -> Vec<Stmt>) -> Module {
    let (mut m, a) = start();
    let c = m.tys.intern(TyKind::Closure(Box::new(FnSig { params: vec![], ret: Types::UNIT })));
    let caps = (1..10).map(|i| local_at(a, i)).collect();
    let mut body: Vec<_> = (1..9).map(|i| bind(i, fresh(a))).collect();
    body.push(bind(9, local_at(a, 0)));
    body.push(bind(10, Expr::new(c, at(), ExprKind::Closure { fn_: FnId(1), caps })));
    let kind = ExprKind::Call { callee: Callee::Value(Box::new(local_at(c, 10))), args: vec![] };
    let run = read(Expr::new(Types::UNIT, at(), kind));
    body.extend(tail(a, run, put(root(0), fresh(a))));
    tick(&mut m, &[&[a; 10][..], &[c, Types::U32]].concat(), vec![home(9, root(0))], body);
    callee(&mut m, &[(Mode::Borrow, a); 9], Types::UNIT);
    m.fns[1].env = 9;
    m
}

// Fails today: x9 is forgotten after the capture, so `lost()` is false.
#[test]
fn unknown_view_of_a_forgotten_name() {
    let m = unknown_view_of_a_name(|_, run, w| vec![run.clone(), w, run]);
    bad(&m, "unknown view");
}

// Fails today: the unknown view is a use of the roots only, not of x9.
#[test]
fn unknown_view_of_a_name_in_the_next_turn() {
    let m = unknown_view_of_a_name(|a, run, w| {
        vec![times(11, vec![run, w]), put(root(9), fresh(a)), put(root(0), local_at(a, 9))]
    });
    bad(&m, "home read");
}

// Passes today; kills "grow without the retain".
#[test]
fn back_edge_of_an_inner_loop_loses_what_the_break_restored() {
    let (mut m, a) = start();
    let w = |stmts| st(at(), StmtKind::While(yes(), Block { stmts, value: None }));
    let inner = w(vec![arms2(vec![st(at(), StmtKind::Break(1))], vec![]), one_elem(1)]);
    let outer = w(vec![put(root(0), fresh(a)), inner]);
    let body = vec![bind(1, local_at(a, 0)), one_elem(1), outer, read(local_at(a, 0))];
    tick(&mut m, &[a, a], vec![home(1, root(0))], body);
    bad(&m, "read after write");
}

// Passes today; kills "a root's first naming taken as outside every loop".
#[test]
fn root_first_named_in_a_loop() {
    let (mut m, a) = start();
    let turn = vec![bind(2, fresh(a)), bind(1, local_at(a, 2)), read(local_at(a, 2)), one_elem(1)];
    tick(&mut m, &[a, a, a, Types::U32], vec![home(1, root(2))], vec![times(3, turn)]);
    check(&m).unwrap();
}
