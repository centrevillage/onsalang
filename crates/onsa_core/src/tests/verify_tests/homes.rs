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
    Home { local: LocalId(l), part: None, at }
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
}
#[test]
fn copies_and_parts() {
    let (mut m, a) = start();
    let body = vec![bind(1, local_at(a, 0)), bind(2, local_at(a, 1)), read(local_at(a, 0)), read(local_at(a, 1))];
    tick(&mut m, &[a, a, a], vec![home(1, root(0)), home(2, root(0))], body);
    check(&m).unwrap();
    let b = &mut m.fns[0].body.as_mut().unwrap().stmts;
    b.push(put(known_place(root(1), int(0)), one()));
    bad(&m, "writable");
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
    for jump in [StmtKind::Break(0), StmtKind::Continue(0), StmtKind::Return(None)] {
        let (mut m, a) = start();
        let arm = Block { stmts: vec![st(at(), jump)], value: None };
        let branch = st(at(), StmtKind::If(yes(), arm, Block::default()));
        let body = Block { stmts: vec![bind(1, fresh(a)), branch, put(root(0), local_at(a, 1))], value: None };
        tick(&mut m, &[a, a], vec![home(1, root(0))], vec![st(at(), StmtKind::While(yes(), body))]);
        bad(&m, "exit");
    }
}
#[test]
fn nested_writeback() {
    let (mut m, a) = start();
    let arm = Block { stmts: vec![put(root(0), local_at(a, 1))], value: None };
    let branch = st(at(), StmtKind::If(yes(), arm.clone(), arm));
    tick(&mut m, &[a, a], vec![home(1, root(0))], vec![bind(1, fresh(a)), branch]);
    bad(&m, "window");
}
#[test]
fn outside_window() {
    let (mut m, a) = start();
    let write = put(known_place(root(1), int(0)), one());
    let body = vec![bind(1, fresh(a)), write.clone(), put(root(0), local_at(a, 1)), read(local_at(a, 1))];
    tick(&mut m, &[a, a], vec![home(1, root(0))], body);
    check(&m).unwrap();
    m.fns[0].body.as_mut().unwrap().stmts.push(write);
    bad(&m, "writable");
}
#[test]
fn raw_read() {
    let (mut m, a) = start();
    let body = vec![bind(1, fresh(a)), read(local_at(a, 0)), put(root(0), local_at(a, 1))];
    tick(&mut m, &[a, a], vec![home(1, root(0))], body);
    bad(&m, "window");
}
#[test]
fn root_let() {
    let (mut m, a) = start();
    let body = vec![bind(2, fresh(a)), bind(1, fresh(a)), bind(2, fresh(a)), put(root(2), local_at(a, 1))];
    tick(&mut m, &[a, a, a], vec![home(1, root(2))], body);
    bad(&m, "window");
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
    m.fns[0].body.as_mut().unwrap().stmts[2] = bind(3, choice(fresh(a)));
    bad(&m, "window");
}

#[test]
fn nested_result_let() {
    let (mut m, a) = start();
    tick(&mut m, &[a; 4], vec![home(1, root(3))], vec![bind(1, fresh(a))]);
    let inner = block(vec![bind(3, local_at(a, 1))], local_at(a, 3));
    returning(&mut m, a, Expr::new(a, at(), ExprKind::Block(inner)));
    m.fns[0].ret_local.as_mut().unwrap().by = ResultBy::Let;
    bad(&m, "window");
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
    m.fns[0].body.as_mut().unwrap().stmts[2] = bind(3, Expr::new(pair, at(), mixed));
    bad(&m, "window");
    m.fns[0].body.as_mut().unwrap().stmts[2] = bind(3, local_at(pair, 2));
    bad(&m, "window");
    m.fns[0].homes.push(home(2, root(3)));
    bad(&m, "window");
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
    bad(&m, "exit from home window");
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
    bad(&m, "window");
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
    bad(&m, "open home window");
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
    let homes = (0..2).map(|i| Home { local: LocalId(2), part: Some(i), at: root(i) }).collect();
    let value = Expr::new(pair, at(), ExprKind::Tuple(vec![local_at(a, 0), local_at(a, 1)]));
    let body = vec![bind(1, fresh(a)), bind(2, value), put(root(1), fresh(a)), read(get(a, local_at(pair, 2), 1))];
    tick(&mut m, &[a, a, pair], homes, body);
    bad(&m, "home read after write");
}
