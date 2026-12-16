//! Explicit evaluation stack (§12.5). Build and drop the deep Core on a command thread.
use super::*;
use crate::place::{ArgVal, Frame};

fn st(kind: StmtKind) -> Stmt {
    Stmt { kind, span: sp() }
}

fn yes() -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true)))
}

fn body(s: StmtKind) -> Block {
    Block { stmts: vec![st(s)], value: None }
}

#[test]
fn deep_statements_values_and_calls_on_256_kib() {
    on_stack(|| {
        let mut m = recursion_under_additions(4000);
        let mut b = m.fns[0].body.take().unwrap();
        b.stmts.push(st(StmtKind::Return(b.value.take().map(|x| *x))));
        for _ in 0..4000 {
            b = body(StmtKind::If(yes(), b, Block::default()));
        }
        m.fns[0].body = Some(b);
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(256 << 10)
                .spawn_scoped(scope, || {
                    let it = Interp::new(&m);
                    let args = vec![ArgVal::Val(Value::U32(128))];
                    assert!(matches!(it.machine_body(FnId(0), args), Ok(Value::U32(0))));
                    assert_eq!(it.depth.get(), 0);
                })
                .unwrap()
                .join()
                .unwrap();
        });
    });
}

#[test]
fn unwind_discards_partial_operands() {
    on_stack(|| {
        let block = |s| Expr::new(u32_(), sp(), ExprKind::Block(body(s)));
        let add = |x| bin(BinOp::Add, Overflow::Checked, int(IntKind::U32, 5), x);
        let loop_ = |s| StmtKind::While(yes(), body(s));
        let jump = loop_(loop_(StmtKind::Expr(add(block(StmtKind::Break(1))))));
        let leave = StmtKind::Leave(Some(int(IntKind::U32, 7)));
        let arms = vec![body(StmtKind::Expr(add(block(leave))))];
        let exits = Expr::new(u32_(), sp(), ExprKind::Exits { arms });
        let ret = loop_(StmtKind::Expr(add(block(StmtKind::Return(Some(add(exits)))))));
        assert_eq!(as_i128(eval_with(vec![], vec![st(jump), st(ret)], int(IntKind::U32, 0)).unwrap()), 12);
        let bad = bin(BinOp::Sub, Overflow::Checked, int(IntKind::U32, 0), int(IntKind::U32, 1));
        let f = recursive_fn("r", bad, add(call(0, vec![n_minus_1()])), vec![]);
        let m = Module { tys: tys(), fns: vec![f], ..Default::default() };
        let p = panic_of(Interp::new(&m).call(FnId(0), vec![Value::U32(3)]).unwrap_err());
        assert_eq!(p.calls.len(), 3);
    });
}

#[test]
fn depth_and_steps_match_recursive_evaluation() {
    on_stack(|| {
        let m = recursion_under_additions(1);
        let it = Interp::new(&m);
        let run = |old, n, budget| {
            let e = call(0, vec![int(IntKind::U32, n)]);
            it.steps.set(Some(budget));
            let result = if old { it.eval(&mut Frame::new(vec![]), &e) } else { it.machine_expr(&e) };
            assert_eq!(it.depth.get(), 0);
            (result.map(as_i128).map_err(|s| Interp::failure_of(s, sp())), it.steps.take())
        };
        for (n, budget) in [(126, 128), (127, 127), (127, 128), (128, 128), (128, 129)] {
            let new = run(false, n, budget);
            assert_eq!(new, run(true, n, budget));
            assert_eq!(new.0.is_ok(), n < 128 && n < i128::from(budget));
        }
    });
}

#[test]
fn loop_back_edges_at_initializer_limit() {
    on_stack(|| {
        let mut m = recursion_under_additions(0);
        let iters = |n| {
            let inner = StmtKind::While(yes(), body(StmtKind::Continue(1)));
            st(StmtKind::ForRange {
                local: LocalId(0),
                lo: int(IntKind::U32, 0),
                hi: int(IntKind::U32, n),
                body: body(inner),
                inclusive: false,
            })
        };
        let limit = 1 << 20;
        for n in [limit - 1, limit, limit + 1] {
            let b = value_block(vec![iters(n)], int(IntKind::U32, 42));
            m.fns[0].body = Some(b);
            let it = Interp::new(&m);
            let run = |old| {
                it.steps.set(Some(limit as u32));
                let args = vec![ArgVal::Val(Value::U32(0))];
                let result = if old { it.run_body(FnId(0), args) } else { it.machine_body(FnId(0), args) };
                assert_eq!(it.depth.get(), 0);
                (result.map(as_i128).map_err(|s| Interp::failure_of(s, sp())), it.steps.take())
            };
            let new = run(false);
            assert_eq!(new, run(true));
            assert_eq!(new.1, Some((limit - n).max(0) as u32));
            if n <= limit {
                assert_eq!(new.0, Ok(42));
            } else {
                assert!(panic_of(new.0.unwrap_err()).message.contains("step limit"));
            }
        }
    });
}

fn function(locals: &[CTy], stmts: Vec<Stmt>, value: Expr) -> FnDef {
    FnDef {
        name: "f".into(),
        env: 0,
        wrapper: false,
        params: vec![],
        ret: value.ty,
        sret: false,
        rt: false,
        locals: locals.iter().enumerate().map(|(i, &t)| Local::value(format!("l{i}"), t)).collect(),
        body: Some(value_block(stmts, value)),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: vec![],
        ret_local: None,
    }
}

#[test]
fn deep_aggregates_and_build_on_256_kib() {
    on_stack(|| {
        const N: usize = 4000;
        for kind in 0..4 {
            let mut m = Module::default();
            let mut e = int(IntKind::U32, 42);
            let mut locals = vec![];
            for i in 0..N {
                e = match kind {
                    0 => {
                        let t = m.tys.intern(TyKind::Tuple(Box::new([e.ty])));
                        Expr::new(t, sp(), ExprKind::Tuple(vec![e]))
                    }
                    1 => {
                        let ty = TypeId(i as u32);
                        let fields = vec![("x".into(), e.ty)];
                        m.types.push(TypeDef { name: format!("S{i}"), kind: TypeDefKind::Struct { fields } });
                        let t = m.tys.intern(TyKind::Struct(ty));
                        Expr::new(t, sp(), ExprKind::Struct { ty, fields: vec![(0, e)] })
                    }
                    2 => Expr::new(m.tys.intern(TyKind::Array(e.ty, 1)), sp(), ExprKind::Array(vec![e])),
                    _ => {
                        locals.push(Types::U32);
                        let t = m.tys.intern(TyKind::Array(e.ty, 1));
                        let body = value_block(vec![], e);
                        Expr::new(t, sp(), ExprKind::Build { var: LocalId(i as u32), n: 1, body, call: false })
                    }
                };
            }
            m.fns.push(function(&locals, vec![], e));
            std::thread::scope(|scope| {
                std::thread::Builder::new()
                    .stack_size(256 << 10)
                    .spawn_scoped(scope, || {
                        let Ok(mut v) = Interp::new(&m).machine_body(FnId(0), vec![]) else { panic!() };
                        // Peel the result here too: Rust's recursive drop is outside the machine.
                        for _ in 0..N {
                            let mut xs = match (kind, v) {
                                (0, Value::Tuple(xs))
                                | (1, Value::Struct(xs))
                                | (2 | 3, Value::Array(crate::ArrayData::Any(xs))) => xs,
                                _ => panic!(),
                            };
                            v = xs.pop().unwrap();
                            assert!(xs.is_empty());
                        }
                        assert_eq!(as_i128(v), 42);
                    })
                    .unwrap()
                    .join()
                    .unwrap();
            });
        }
    });
}

#[test]
fn build_and_repeat_charge_before_allocating() {
    on_stack(|| {
        let mut m = Module::default();
        let pair = m.tys.intern(TyKind::Tuple(Box::new([u32_(); 2])));
        let row = m.tys.intern(TyKind::Array(pair, 3));
        let rows = m.tys.intern(TyKind::Array(row, 2));
        let item = Expr::new(pair, sp(), ExprKind::Tuple(vec![u32_local(0), call(1, vec![])]));
        let repeat = Expr::new(row, sp(), ExprKind::Repeat { elem: Box::new(item), n: 3 });
        let e = build(rows, 2, vec![], repeat);
        m.fns.push(function(&[u32_()], vec![st(StmtKind::Expr(e))], int(IntKind::U32, 9)));
        m.fns.push(function(&[], vec![], int(IntKind::U32, 1)));
        m.fill_all_facts();
        let it = Interp::new(&m);
        // Build 12, then twice (call 1, Repeat 6).
        for budget in [11, 12, 13, 18, 19, 20, 25, 26, 27] {
            let run = |old| {
                it.steps.set(Some(budget));
                let r = if old { it.run_body(FnId(0), vec![]) } else { it.machine_body(FnId(0), vec![]) };
                (r.map(as_i128).map_err(|s| Interp::failure_of(s, sp())), it.steps.take())
            };
            let new = run(false);
            assert_eq!(new, run(true));
            assert_eq!(new.0.is_ok(), budget >= 26);
        }
    });
}

// A Build cannot itself be left (V-36). Break inside its loop and return
// inside its callee after the first operand, with Core's drop on each exit.
#[test]
fn partial_tuples_in_build_release_buffers_once() {
    on_stack(|| {
        let mut m = Module::default();
        let buf = m.tys.intern(TyKind::Buf(u32_()));
        let pair = m.tys.intern(TyKind::Tuple(Box::new([buf, u32_()])));
        let array = m.tys.intern(TyKind::Array(u32_(), 3));
        let partial = |jump| {
            let place = Place::Local(LocalId(1));
            let free = st(StmtKind::Drop { place, when: DropWhen::IfLive, via: None });
            let first = Expr::new(buf, sp(), ExprKind::Local(LocalId(1)));
            let last = Expr::new(u32_(), sp(), ExprKind::Block(Block { stmts: vec![free, st(jump)], value: None }));
            let tuple = Expr::new(pair, sp(), ExprKind::Tuple(vec![first, last]));
            let alloc = prim(Prim::BufZeroed, buf, vec![int(IntKind::U32, 2)]);
            Block { stmts: vec![st(StmtKind::Let(LocalId(1), alloc)), st(StmtKind::Expr(tuple))], value: None }
        };
        let inner = st(StmtKind::While(yes(), partial(StmtKind::Break(0))));
        let e = build(array, 3, vec![inner], call(1, vec![]));
        m.fns.push(function(&[u32_(), buf], vec![], e));
        let ret = partial(StmtKind::Return(Some(int(IntKind::U32, 7))));
        m.fns.push(function(&[u32_(), buf], ret.stmts, int(IntKind::U32, 0)));
        let it = Interp::new(&m);
        let Value::Array(crate::ArrayData::Any(xs)) = it.call(FnId(0), vec![]).unwrap() else { panic!() };
        assert_eq!(xs.into_iter().map(as_i128).collect::<Vec<_>>(), [7; 3]);
        assert_eq!(it.bufs(), 0);
    });
}

#[test]
fn partial_build_and_tuple_release_references_on_failure() {
    on_stack(|| {
        // A panic (§9.2) or invalid Core jumping out of a Build (V-36).
        for jump in [None, Some(StmtKind::Return(None)), Some(StmtKind::Break(0))] {
            let mut m = Module::default();
            let buf = m.tys.intern(TyKind::Buf(u32_()));
            let pair = m.tys.intern(TyKind::Tuple(Box::new([buf, u32_()])));
            let array = m.tys.intern(TyKind::Array(pair, 2));
            m.messages.push("boom".into());
            let zero = || int(IntKind::U32, 0);
            let first = Expr::new(
                Types::BOOL,
                sp(),
                ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(u32_local(0)), rhs: Box::new(zero()) },
            );
            let invalid = jump.is_some();
            let exit = match jump {
                Some(s) => ExprKind::Block(body(s)),
                None => {
                    ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: vec![u32_local(0), zero()] }
                }
            };
            let boom = Expr::new(u32_(), sp(), exit);
            let choose = |a: Expr, b| {
                Expr::new(
                    a.ty,
                    sp(),
                    ExprKind::IfExpr {
                        cond: Box::new(first.clone()),
                        then: value_block(vec![], a),
                        else_: value_block(vec![], b),
                    },
                )
            };
            let moved = |i| Expr::new(buf, sp(), ExprKind::Move(Place::Local(LocalId(i))));
            let tuple = Expr::new(pair, sp(), ExprKind::Tuple(vec![choose(moved(1), moved(2)), choose(zero(), boom)]));
            let mut e = build(array, 2, vec![], tuple);
            let ExprKind::Build { call, .. } = &mut e.kind else { unreachable!() };
            *call = true;
            let mut f = function(&[u32_(), buf, buf], vec![], e);
            f.params = [1, 2].map(|i| Param { local: LocalId(i), mode: Mode::Move, ty: buf }).to_vec();
            m.fns.push(f);
            let it = Interp::new(&m);
            let alloc = prim(Prim::BufZeroed, buf, vec![int(IntKind::U32, 1)]);
            let args = [0, 1].map(|_| it.machine_expr(&alloc).unwrap());
            let refs = args.each_ref().map(|v| {
                let Value::Buf(b) = v else { panic!() };
                std::rc::Rc::downgrade(b)
            });
            let run = || it.call(FnId(0), args.into());
            if invalid {
                assert_eq!(internal_error_of(run), "a way out of the body of a `Build`");
            } else {
                let p = panic_of(run().unwrap_err());
                assert_eq!(p.shown, Some(["1".into(), "0".into()]));
                assert_eq!(p.calls.len(), 1);
                assert_eq!(p.calls[0].callee, None);
            }
            assert_eq!(it.bufs(), 2); // Neither failure runs Onsa drops.
            assert!(refs.iter().all(|r| r.upgrade().is_none()));
        }
    });
}
