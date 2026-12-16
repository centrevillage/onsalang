//! Explicit evaluation stack (§12.5). Build and drop the deep Core on a command thread.
use super::*;
use crate::place::ArgVal;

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
                    assert!(matches!(it.execute_body(FnId(0), args), Ok(Value::U32(0))));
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
fn depth_and_step_limits_at_a_call() {
    on_stack(|| {
        let m = recursion_under_additions(1);
        let cases = [(126, 128), (127, 127), (127, 128), (128, 128), (128, 129)]
            .map(|(n, budget)| (n, budget, call(0, vec![int(IntKind::U32, n)])));
        let it = Interp::new(&m);
        for &(n, budget, ref e) in &cases {
            it.steps.set(Some(budget));
            let result = it.execute_expr(e);
            assert_eq!(it.depth.get(), 0);
            if n < 128 && n < i128::from(budget) {
                assert_eq!(as_i128(result.unwrap()), 0);
            } else {
                let p = panic_of(Interp::failure_of(result.unwrap_err(), sp()));
                assert_eq!(p.span, sp());
                assert_eq!(
                    p.calls,
                    vec![crate::CallSite { span: sp(), callee: Some(FnId(0)) }; budget.min(128) as usize]
                );
                if n == 128 {
                    assert_eq!(p.message, limit_message());
                } else {
                    assert!(p.message.contains("step limit"));
                }
            }
            assert_eq!(it.steps.take(), Some(budget.saturating_sub((n as u32 + 1).min(128))));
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
            it.steps.set(Some(limit as u32));
            let args = vec![ArgVal::Val(Value::U32(0))];
            let result = it.execute_body(FnId(0), args).map(as_i128).map_err(|s| Interp::failure_of(s, sp()));
            assert_eq!(it.depth.get(), 0);
            assert_eq!(it.steps.take(), Some((limit - n).max(0) as u32));
            if n <= limit {
                assert_eq!(result, Ok(42));
            } else {
                assert!(panic_of(result.unwrap_err()).message.contains("step limit"));
            }
        }
    });
}

pub(super) fn function(locals: &[CTy], stmts: Vec<Stmt>, value: Expr) -> FnDef {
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
                        let Ok(mut v) = Interp::new(&m).execute_body(FnId(0), vec![]) else { panic!() };
                        // Peel the result here too: Rust's recursive drop is outside instruction execution.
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
        for (budget, left) in [(11, 11), (12, 0), (13, 0), (18, 5), (19, 0), (20, 0), (25, 5), (26, 0), (27, 1)] {
            it.steps.set(Some(budget));
            let result = it.execute_body(FnId(0), vec![]);
            assert_eq!(it.steps.take(), Some(left));
            if budget >= 26 {
                assert_eq!(as_i128(result.unwrap()), 9);
            } else {
                let p = panic_of(Interp::failure_of(result.unwrap_err(), sp()));
                assert_eq!(p.span, sp());
                assert!(p.calls.is_empty());
                assert!(p.message.contains("step limit"));
            }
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
            let args = [0, 1].map(|_| it.execute_expr(&alloc).unwrap());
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

fn zero() -> Expr {
    int(IntKind::U32, 0)
}

fn element(p: Place, i: Expr, at: Span) -> Place {
    Place::Index(Box::new(p), Box::new(i), at, Bounds::Checked)
}

fn one(e: Expr) -> Expr {
    Expr::new(ty(TyKind::Array(u32_(), 1)), sp(), ExprKind::Array(vec![e]))
}

#[test]
fn deep_indices_and_calls_on_256_kib() {
    on_stack(|| {
        let a = one(zero());
        let mut index = call(0, vec![n_minus_1()]);
        for _ in 0..4000 {
            index = bin(BinOp::Add, Overflow::Checked, zero(), index);
        }
        let read = Expr::new(
            u32_(),
            sp(),
            ExprKind::Index {
                base: Box::new(Expr::new(a.ty, sp(), ExprKind::Local(LocalId(1)))),
                index: Box::new(index),
                bounds: Bounds::Checked,
            },
        );
        let f = recursive_fn(
            "f",
            zero(),
            Expr::new(u32_(), sp(), ExprKind::Block(value_block(vec![st(StmtKind::Let(LocalId(1), a))], read))),
            vec![ty(TyKind::Array(u32_(), 1))],
        );
        let m = Module { tys: tys(), fns: vec![f], ..Default::default() };
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(256 << 10)
                .spawn_scoped(scope, || {
                    let it = Interp::new(&m);
                    let r = it.execute_body(FnId(0), vec![ArgVal::Val(Value::U32(128))]);
                    assert_eq!(r.map(as_i128).unwrap(), 0);
                    assert_eq!(it.depth.get(), 0);
                })
                .unwrap()
                .join()
                .unwrap();
        });
    });
}

#[test]
fn long_field_index_chain_on_256_kib() {
    on_stack(|| {
        // Keep the root alive outside instruction execution and dismantle the value iteratively.
        let mut m = Module::default();
        let mut levels = vec![];
        let mut t = u32_();
        for _ in 0..1000 {
            let row = m.tys.intern(TyKind::Array(t, 1));
            levels.push((row, t));
            t = m.tys.intern(TyKind::Tuple(Box::new([row])));
        }
        let mut e = Expr::new(t, sp(), ExprKind::Local(LocalId(0)));
        for (row, elem) in levels.into_iter().rev() {
            let base = Expr::new(row, sp(), ExprKind::Field { base: Box::new(e), index: 0 });
            e = Expr::new(
                elem,
                sp(),
                ExprKind::Index { base: Box::new(base), index: Box::new(zero()), bounds: Bounds::Checked },
            );
        }
        let mut f = function(&[t], vec![], e);
        f.params.push(Param { local: LocalId(0), mode: Mode::Inout, ty: t });
        m.fns.push(f);
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(256 << 10)
                .spawn_scoped(scope, || {
                    let mut v = Value::U32(42);
                    for _ in 0..1000 {
                        v = Value::Tuple(vec![Value::Array(crate::ArrayData::Any(vec![v]))]);
                    }
                    let root = crate::value::slot(v);
                    let p = crate::place::PlaceRef { root: root.clone(), projs: vec![] };
                    let r = Interp::new(&m).execute_body(FnId(0), vec![ArgVal::Place(p)]);
                    let mut v = root.replace(Value::Unit);
                    for _ in 0..1000 {
                        let Value::Tuple(mut fields) = v else { panic!() };
                        let Value::Array(crate::ArrayData::Any(mut xs)) = fields.pop().unwrap() else { panic!() };
                        v = xs.pop().unwrap();
                    }
                    assert_eq!(r.map(as_i128).unwrap(), 42);
                })
                .unwrap()
                .join()
                .unwrap();
        });
    });
}

#[test]
fn jumps_in_an_index_discard_the_partial_place() {
    on_stack(|| {
        for panic in [false, true] {
            let mut m = Module { tys: tys(), ..Default::default() };
            m.messages.push("index".into());
            let exit = if panic {
                ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: vec![] }
            } else {
                ExprKind::Block(body(StmtKind::Return(Some(int(IntKind::U32, 7)))))
            };
            let index = bin(BinOp::Add, Overflow::Checked, zero(), Expr::new(u32_(), sp(), exit));
            let p = element(Place::Local(LocalId(0)), index, sp());
            let a = one(zero());
            let stmts = vec![st(StmtKind::Let(LocalId(0), a)), st(StmtKind::Assign(p, zero()))];
            m.fns.push(function(&[], vec![], call(1, vec![])));
            m.fns.push(function(&[one(zero()).ty], stmts, zero()));
            let it = Interp::new(&m);
            let r = it.call(FnId(0), vec![]);
            assert_eq!(it.depth.get(), 0);
            if panic {
                let p = panic_of(r.unwrap_err());
                assert_eq!(p.message, "index");
                assert_eq!(p.calls.len(), 1);
            } else {
                assert_eq!(r.map(as_i128), Ok(7));
            }
        }
    });
}

// §3.5: each of f, g and h appends its digit to an inout local.
#[test]
fn assignment_checks_each_index_before_the_next_call() {
    on_stack(|| {
        let inner = Span::new(FileId(0), 1, 2);
        let outer = Span::new(FileId(0), 1, 3);
        for (bad, digits, at) in [(0, 123, None), (1, 1, Some(inner)), (2, 12, Some(outer))] {
            let mut m = Module { tys: tys(), ..Default::default() };
            let row = one(zero());
            let t = m.tys.intern(TyKind::Array(row.ty, 1));
            let a = Expr::new(t, sp(), ExprKind::Array(vec![row]));
            let invoke = |i| {
                Expr::new(
                    u32_(),
                    sp(),
                    ExprKind::Call {
                        callee: Callee::Fn(FnId(i)),
                        args: vec![Arg { mode: Mode::Inout, expr: u32_local(0) }],
                    },
                )
            };
            let p = element(element(Place::Local(LocalId(1)), invoke(1), inner), invoke(2), outer);
            let stmts = vec![st(StmtKind::Let(LocalId(1), a)), st(StmtKind::Assign(p, invoke(3)))];
            let param = Param { local: LocalId(0), mode: Mode::Inout, ty: u32_() };
            let mut f = function(&[u32_(), t], stmts, u32_local(0));
            f.params.push(param.clone());
            m.fns.push(f);
            for i in 1..=3 {
                let tens = bin(BinOp::Mul, Overflow::Checked, u32_local(0), int(IntKind::U32, 10));
                let v = bin(BinOp::Add, Overflow::Checked, tens, int(IntKind::U32, i));
                let record = st(StmtKind::Assign(Place::Local(LocalId(0)), v));
                let mut f = function(&[u32_()], vec![record], int(IntKind::U32, i128::from(i == bad)));
                f.params.push(param.clone());
                m.fns.push(f);
            }
            let it = Interp::new(&m);
            let root = crate::value::slot(Value::U32(0));
            let args = vec![ArgVal::Place(crate::place::PlaceRef { root: root.clone(), projs: vec![] })];
            let r = it.execute_body(FnId(0), args);
            assert_eq!(as_i128(root.replace(Value::Unit)), digits);
            if let Some(span) = at {
                let p = panic_of(Interp::failure_of(r.unwrap_err(), sp()));
                assert_eq!(p.span, span);
                assert!(p.calls.is_empty());
            } else {
                assert_eq!(r.map(as_i128).unwrap(), digits);
            }
        }
    });
}

// The first argument must still denote the caller's element after both
// the index and the following argument have suspended the call.
#[test]
fn index_call_resumes_the_remaining_arguments() {
    on_stack(|| {
        let mut m = Module { tys: tys(), ..Default::default() };
        let a = one(zero());
        let array = a.ty;
        let at = |index| {
            Expr::new(
                u32_(),
                sp(),
                ExprKind::Index {
                    base: Box::new(Expr::new(array, sp(), ExprKind::Local(LocalId(0)))),
                    index: Box::new(index),
                    bounds: Bounds::Checked,
                },
            )
        };
        let args = vec![
            Arg { mode: Mode::Inout, expr: at(call(1, vec![])) },
            Arg { mode: Mode::Borrow, expr: call(2, vec![]) },
        ];
        let set = Expr::new(u32_(), sp(), ExprKind::Call { callee: Callee::Fn(FnId(3)), args });
        let stmts = vec![st(StmtKind::Let(LocalId(0), a)), st(StmtKind::Expr(set))];
        m.fns.push(function(&[array], stmts, at(zero())));
        m.fns.push(function(&[], vec![], zero()));
        m.fns.push(function(&[], vec![], int(IntKind::U32, 42)));
        let write = st(StmtKind::Assign(Place::Local(LocalId(0)), u32_local(1)));
        let mut f = function(&[u32_(); 2], vec![write], zero());
        f.params = vec![
            Param { local: LocalId(0), mode: Mode::Inout, ty: u32_() },
            Param { local: LocalId(1), mode: Mode::Borrow, ty: u32_() },
        ];
        m.fns.push(f);
        assert_eq!(Interp::new(&m).call(FnId(0), vec![]).map(as_i128), Ok(42));
    });
}

#[test]
fn primitives_and_soft_calls_on_256_kib() {
    on_stack(|| {
        let mut m = recursion_under(Level::Min, 4000);
        let float = f64_(0.0).ty;
        let key = (MathFn::Sin, FloatKind::F64);
        let soft = prim(Prim::Math(key.0, key.1), float, vec![f64_(2.0)]);
        // A stand-in for the linked body, with another 127 calls below it.
        let descent = st(StmtKind::Expr(call(0, vec![int(IntKind::U32, 126)])));
        let mut f = function(&[float], vec![descent], Expr::new(float, sp(), ExprKind::Local(LocalId(0))));
        f.params.push(Param { local: LocalId(0), mode: Mode::Borrow, ty: float });
        m.soft.insert(key, FnId(1));
        m.fns.push(f);
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(256 << 10)
                .spawn_scoped(scope, || {
                    let it = Interp::new(&m);
                    let args = vec![ArgVal::Val(Value::U32(128))];
                    assert!(matches!(it.execute_body(FnId(0), args), Ok(Value::U32(0))));
                    it.steps.set(Some(128));
                    assert!(matches!(it.execute_expr(&soft), Ok(Value::F64(2.0))));
                    assert_eq!(it.steps.get(), Some(0));
                    assert_eq!(it.depth.get(), 0);
                })
                .unwrap()
                .join()
                .unwrap();
        });
    });
}

#[test]
fn jumps_discard_earlier_primitive_arguments() {
    on_stack(|| {
        for panic in [true, false] {
            let mut m = Module::default();
            m.messages.push("arg".into());
            let exit = if panic {
                ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: vec![] }
            } else {
                ExprKind::Block(body(StmtKind::Return(Some(int(IntKind::U32, 7)))))
            };
            let args = vec![zero(), Expr::new(u32_(), sp(), exit)];
            m.fns.push(function(&[], vec![], prim(Prim::IntMin(IntKind::U32), u32_(), args)));
            let e = call(0, vec![]);
            let it = Interp::new(&m);
            let r = it.execute_expr(&e);
            if panic {
                let p = panic_of(Interp::failure_of(r.unwrap_err(), sp()));
                assert_eq!(p.message, "arg");
                assert_eq!(p.calls.len(), 1);
            } else {
                assert_eq!(r.map(as_i128).unwrap(), 7);
            }
            assert_eq!(it.depth.get(), 0);
        }
    });
}

fn local(t: CTy, i: u32) -> Expr {
    Expr::new(t, sp(), ExprKind::Local(LocalId(i)))
}

fn index(t: CTy, x: Expr, i: Expr) -> Expr {
    Expr::new(t, sp(), ExprKind::Index { base: Box::new(x), index: Box::new(i), bounds: Bounds::Checked })
}

fn switch(x: Expr, stmts: Vec<Stmt>) -> Expr {
    let arms = vec![(0, value_block(stmts, zero()))];
    Expr::new(u32_(), sp(), ExprKind::Switch { scrutinee: Box::new(x), arms, default: None })
}

// §12.5. Only the initializer under test draws on this budget.
fn check_steps(m: &mut Module, f: FnDef, cost: u32) {
    let g = FnId(m.fns.len() as u32);
    m.fns.push(f);
    let it = Interp::new(m);
    for i in 0..m.consts.len() {
        it.eval_const(ConstId(i as u32)).unwrap();
    }
    it.steps.set(Some(1 << 20));
    it.execute_body(g, vec![]).unwrap();
    assert_eq!(it.steps.take(), Some((1 << 20) - cost), "{:?}", m.fn_(g).body);
    m.fns.pop();
}

#[test]
fn steps_for_reads_borrows_and_temporaries() {
    on_stack(|| {
        let mut m = Module { form: verify::Form::Normal, ..Default::default() };
        let pair = m.tys.intern(TyKind::Tuple(Box::new([u32_(); 2])));
        let row = m.tys.intern(TyKind::Array(pair, 3));
        let span = m.tys.intern(TyKind::Span(pair));
        let buf = m.tys.intern(TyKind::Buf(u32_()));
        let en = m.tys.intern(TyKind::Enum(TypeId(0)));
        let rec = m.tys.intern(TyKind::Struct(TypeId(1)));
        let fun = m.tys.intern(TyKind::Closure(Box::new(FnSig { params: vec![], ret: u32_() })));
        let variants = vec![("A".into(), vec![pair]), ("B".into(), vec![row])];
        m.types.push(TypeDef { name: "E".into(), kind: TypeDefKind::Enum { variants } });
        let fields = vec![("r".into(), row), ("x".into(), u32_())];
        m.types.push(TypeDef { name: "R".into(), kind: TypeDefKind::Struct { fields } });
        let p = Expr::new(pair, sp(), ExprKind::Tuple(vec![zero(), zero()]));
        let a = Expr::new(row, sp(), ExprKind::Array(vec![p.clone(); 3]));
        let v = Expr::new(en, sp(), ExprKind::Variant { ty: TypeId(0), tag: 0, fields: vec![p] });
        let fields = vec![(0, a.clone()), (1, zero())];
        let r = Expr::new(rec, sp(), ExprKind::Struct { ty: TypeId(1), fields });
        m.consts.push(ConstDef::new("K".into(), rec, sp(), DefId(0), ConstInit::Expr(r.clone())));
        for mode in [Mode::Borrow, Mode::Move] {
            let mut f = function(&[row], vec![], zero());
            f.params.push(Param { local: LocalId(0), mode, ty: row });
            m.fns.push(f);
        }
        m.fill_all_facts();
        let field = |x| Expr::new(row, sp(), ExprKind::Field { base: Box::new(x), index: 0 });
        let payload = |x| Expr::new(pair, sp(), ExprKind::Payload { base: Box::new(x), tag: 0, index: 0 });
        let k = Expr::new(rec, sp(), ExprKind::Const(ConstId(0)));
        let view = Expr::new(span, sp(), ExprKind::SpanOf(Box::new(field(k.clone()))));
        let bind = st(StmtKind::Let(LocalId(5), payload(local(en, 1))));
        let caps = vec![local(row, 0)];
        let closure = Expr::new(fun, sp(), ExprKind::Closure { fn_: FnId(0), caps });
        let drop = StmtKind::Drop { place: Place::Local(LocalId(0)), when: DropWhen::Sure, via: Some(FnId(1)) };
        let take = Expr::new(row, sp(), ExprKind::Move(Place::Local(LocalId(0))));
        let copy = Expr::new(row, sp(), ExprKind::Dup(Place::Local(LocalId(0))));
        let first = |e| Expr::new(u32_(), sp(), ExprKind::Field { base: Box::new(e), index: 0 });
        // A statement that drops its value copies none of it.
        let unread = |e| Expr::new(Types::UNIT, sp(), ExprKind::Block(body(StmtKind::Expr(e))));
        let alloc = prim(Prim::BufZeroed, buf, vec![zero()]);
        let init: Vec<_> = [a.clone(), v.clone(), r.clone(), view.clone(), alloc]
            .into_iter()
            .enumerate()
            .map(|(i, x)| st(StmtKind::Let(LocalId(i as u32), x)))
            .collect();
        for (expr, cost) in [
            (local(row, 0), 6),
            (local(en, 1), 7),
            (local(rec, 2), 7),
            (copy, 6),
            (field(local(rec, 2)), 6),
            (index(pair, local(row, 0), zero()), 2),
            (payload(local(en, 1)), 2),
            (switch(local(en, 1), vec![bind]), 2),
            (call(1, vec![local(row, 0)]), 1 + 6),
            (take, 6),
            (Expr::new(Types::UNIT, sp(), ExprKind::Block(body(drop))), 6 + 1),
            (k.clone(), 7),
            (field(k.clone()), 6),
            (index(pair, a, zero()), 0),
            (field(r), 0),
            (payload(v), 0),
            (local(span, 3), 0),
            (local(buf, 4), 0),
            (closure, 0),
            (switch(local(en, 1), vec![]), 0),
            (view, 0),
            (call(0, vec![field(k.clone())]), 1),
            (first(payload(local(en, 1))), 0),
            (unread(local(rec, 2)), 0),
            (unread(field(k.clone())), 0),
            (unread(index(pair, field(k), zero())), 0),
        ] {
            check_steps(&mut m, function(&[row, en, rec, span, buf, pair], init.clone(), expr), cost);
        }
    });
}

fn bulk(op: Prim, dst: Expr, src: Expr) -> Expr {
    let args = vec![Arg { mode: Mode::Inout, expr: dst }, Arg { mode: Mode::Borrow, expr: src }];
    Expr::new(Types::UNIT, sp(), ExprKind::Prim { prim: op, args })
}

#[test]
fn steps_for_sequence_primitives() {
    on_stack(|| {
        let mut m = Module { form: verify::Form::Normal, ..Default::default() };
        let pair = m.tys.intern(TyKind::Tuple(Box::new([u32_(); 2])));
        let en = m.tys.intern(TyKind::Enum(TypeId(0)));
        let variants = vec![("A".into(), vec![]), ("B".into(), vec![pair])];
        m.types.push(TypeDef { name: "E".into(), kind: TypeDefKind::Enum { variants } });
        let p = Expr::new(pair, sp(), ExprKind::Tuple(vec![zero(), zero()]));
        let e = Expr::new(en, sp(), ExprKind::Variant { ty: TypeId(0), tag: 0, fields: vec![] });
        for (x, cost) in [(f32_(1.0), 3), (zero(), 3), (p, 6), (e, 9)] {
            let row = m.tys.intern(TyKind::Array(x.ty, 3));
            let span = m.tys.intern(TyKind::Span(x.ty));
            let a = Expr::new(row, sp(), ExprKind::Array(vec![x.clone(); 3]));
            let view = |i| Expr::new(span, sp(), ExprKind::SpanOf(Box::new(local(row, i))));
            m.fill_all_facts();
            let mut ops = vec![(Prim::Fill, x.clone()), (Prim::CopyFrom, view(1))];
            if x.ty != en && x.ty != pair {
                ops.push((Prim::AddFrom, view(1)));
            }
            for (op, rhs) in ops {
                let init = [0, 1].map(|i| st(StmtKind::Let(LocalId(i), a.clone())));
                check_steps(&mut m, function(&[row; 2], init.into(), bulk(op, view(0), rhs)), cost);
            }
        }

        let float = f32_(0.0).ty;
        let buf = m.tys.intern(TyKind::Buf(float));
        let array = m.tys.intern(TyKind::Array(float, 3));
        let span = m.tys.intern(TyKind::Span(float));
        let a = Expr::new(array, sp(), ExprKind::Array(vec![f32_(2.0); 3]));
        m.consts.push(ConstDef::new("K".into(), array, sp(), DefId(0), ConstInit::Expr(a)));
        m.fill_all_facts();
        let k = Expr::new(array, sp(), ExprKind::Const(ConstId(0)));
        let s = Expr::new(span, sp(), ExprKind::SpanOf(Box::new(k)));
        // Exercise the shared-root fast path even for two views of K
        // (V-05 excludes this destination in verified Core).
        check_steps(&mut m, function(&[], vec![], bulk(Prim::CopyFrom, s.clone(), s)), 3);
        let alloc = prim(Prim::BufZeroed, buf, vec![int(IntKind::U32, 3)]);
        let init = vec![st(StmtKind::Let(LocalId(0), alloc))];
        let add = bulk(Prim::AddFrom, local(buf, 0), local(buf, 0));
        check_steps(&mut m, function(&[buf], init, add), 3 + 3);

        for op in [Prim::CopyFrom, Prim::AddFrom] {
            let mut f = function(&[buf; 2], vec![], bulk(op, local(buf, 0), local(buf, 1)));
            f.params = [0, 1].map(|i| Param { local: LocalId(i), mode: Mode::Borrow, ty: buf }).into();
            m.fns.push(f);
            let it = Interp::new(&m);
            for (n, message) in [(2, "span lengths differ"), (3, "step limit")] {
                let slot = |x, len| crate::value::slot(Value::Array(crate::ArrayData::F32(vec![x; len])));
                let dst = slot(1.0, 3);
                let args = [dst.clone(), slot(2.0, n)].map(|b| ArgVal::Val(Value::Buf(b))).into();
                it.steps.set(Some(2));
                let r = it.execute_body(FnId(0), args);
                let p = panic_of(Interp::failure_of(r.unwrap_err(), sp()));
                assert!(p.message.contains(message), "{p:?}");
                assert_eq!(it.steps.take(), Some(2));
                assert!(matches!(dst.replace(Value::Unit), Value::Array(crate::ArrayData::F32(xs)) if xs == [1.0; 3]));
            }
            m.fns.pop();
        }
    });
}

#[test]
fn repeated_table_lookups_and_switches_fit_the_initializer_budget() {
    on_stack(|| {
        let mut m = Module { form: verify::Form::Normal, ..Default::default() };
        let row = m.tys.intern(TyKind::Array(u32_(), 1024));
        let span = m.tys.intern(TyKind::Span(u32_()));
        let en = m.tys.intern(TyKind::Enum(TypeId(0)));
        let variants = vec![("A".into(), vec![row])];
        m.types.push(TypeDef { name: "E".into(), kind: TypeDefKind::Enum { variants } });
        let table = Expr::new(row, sp(), ExprKind::Repeat { elem: Box::new(zero()), n: 1024 });
        m.consts.push(ConstDef::new("K".into(), row, sp(), DefId(0), ConstInit::Expr(table.clone())));
        m.fill_all_facts();
        for t in [span, row] {
            let mut f = function(&[t, u32_()], vec![], index(u32_(), local(t, 0), u32_local(1)));
            f.params = [t, u32_()]
                .into_iter()
                .enumerate()
                .map(|(i, ty)| Param { local: LocalId(i as u32), mode: Mode::Borrow, ty })
                .collect();
            m.fns.push(f);
        }
        let k = Expr::new(row, sp(), ExprKind::Const(ConstId(0)));
        let v = Expr::new(en, sp(), ExprKind::Variant { ty: TypeId(0), tag: 0, fields: vec![table] });
        let init = st(StmtKind::Let(LocalId(1), v));
        let view = Expr::new(span, sp(), ExprKind::SpanOf(Box::new(k.clone())));
        let lookups = [call(0, vec![view, u32_local(0)]), call(1, vec![k, u32_local(0)]), switch(local(en, 1), vec![])];
        let body = Block { stmts: lookups.map(|x| st(StmtKind::Expr(x))).into(), value: None };
        let range = st(StmtKind::for_excluded(LocalId(0), zero(), int(IntKind::U32, 1024), body));
        check_steps(&mut m, function(&[u32_(), en], vec![init, range], zero()), 1024 + 1024 * 3);
    });
}

#[test]
fn translate_and_run_height_4224_on_256_kib() {
    on_stack(|| {
        let m = recursion_under_additions(4218);
        assert_eq!(item_depths(&m), [("f", 4224)]);
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(256 << 10)
                .spawn_scoped(scope, || {
                    let it = Interp::new(&m);
                    it.steps.set(Some(128));
                    let args = vec![ArgVal::Val(Value::U32(128))];
                    assert!(matches!(it.execute_body(FnId(0), args), Ok(Value::U32(0))));
                    assert_eq!(it.steps.get(), Some(0));
                    assert_eq!(it.depth.get(), 0);
                })
                .unwrap()
                .join()
                .unwrap();
        });
    });
}

#[test]
fn instructions_in_evaluation_order() {
    use crate::code::{
        BranchOp::*,
        ConstructOp::*,
        InvokeOp::*,
        Loop, Op,
        Op::{End, JumpLoop, Leave},
        PlaceOp::*,
        Source,
        ValueOp::*,
    };
    let l = LocalId(0);
    let p = Place::Local(l);
    let pick = Place::Pick { choice: Box::new(zero()), alts: vec![p.clone(), Place::Local(LocalId(1))] };
    let build = ExprKind::Build { var: l, n: 1, body: value_block(vec![], zero()), call: false };
    let exits = ExprKind::Exits { arms: vec![body(StmtKind::Leave(Some(zero())))] };
    let closure = Expr::new(u32_(), sp(), ExprKind::Closure { fn_: FnId(1), caps: vec![zero()] });
    let call = ExprKind::Call {
        callee: Callee::Value(Box::new(closure)),
        args: vec![Arg { mode: Mode::Borrow, expr: zero() }],
    };
    let expr = |kind| st(StmtKind::Expr(Expr::new(u32_(), sp(), kind)));
    let drop = st(StmtKind::Drop { place: p.clone(), when: DropWhen::Sure, via: Some(FnId(1)) });
    let again = body(StmtKind::Continue(0));
    type Case = (Vec<Stmt>, fn(&[crate::code::Op]) -> bool);
    let cases: [Case; 9] = [
        (vec![st(StmtKind::While(yes(), again.clone()))], |ops| {
            matches!(
                ops,
                [
                    Op::Value(Leaf(_)),
                    Op::Branch(While(Loop { next: 3, end: 4 }, _)),
                    JumpLoop(true, 0),
                    Op::Branch(Next(0, _))
                ]
            )
        }),
        (vec![st(StmtKind::for_excluded(l, zero(), zero(), again))], |ops| {
            matches!(
                ops,
                [
                    Op::Value(Leaf(_)),
                    Op::Value(Leaf(_)),
                    Op::Branch(For(_, Loop { next: 4, end: 5 })),
                    JumpLoop(true, 0),
                    Op::Branch(Next(3, _))
                ]
            )
        }),
        (vec![expr(exits)], |ops| {
            matches!(
                ops,
                [Op::Branch(Exits(4)), Op::Value(Leaf(_)), Leave, Op::Branch(Fallthrough(_)), Op::Place(Discard(_))]
            )
        }),
        (vec![expr(build)], |ops| {
            matches!(
                ops,
                [Op::Construct(Build(_, 3)), Op::Value(Leaf(_)), Op::Construct(Append(1)), Op::Place(Discard(_))]
            )
        }),
        (vec![st(StmtKind::Alias(l, pick))], |ops| {
            matches!(
                ops,
                [Op::Value(Leaf(_)), Op::Place(Pick(_, _, table)),
                 Op::Place(Addr(LocalId(0), _)), Op::Branch(Jump(6)),
                 Op::Place(Addr(LocalId(1), _)), Op::Branch(Jump(6)), Op::Place(Alias(_))]
                    if table.as_slice() == [2, 4]
            )
        }),
        (vec![st(StmtKind::Assign(element(p.clone(), zero(), sp()), zero()))], |ops| {
            matches!(
                ops,
                [
                    Op::Place(Addr(..)),
                    Op::Place(Index(_, _, _, Source::Leaf)),
                    Op::Value(Leaf(_)),
                    Op::Place(Write(_, true))
                ]
            )
        }),
        (vec![st(StmtKind::Assign(Place::Field(Box::new(p.clone()), 0), zero()))], |ops| {
            matches!(ops, [Op::Value(Leaf(_)), Op::Place(Addr(..)), Op::Place(Field(0, _)), Op::Place(Write(_, false))])
        }),
        (vec![drop, st(StmtKind::Assign(p, zero()))], |ops| {
            matches!(
                ops,
                [
                    Op::Construct(CheckDrop(_, 4)),
                    Op::Place(Addr(..)),
                    Op::Invoke(Drop(_, true, 4)),
                    Op::Construct(Finish(_, true)),
                    Op::Value(Leaf(_)),
                    Op::Place(Set(..))
                ]
            )
        }),
        (vec![expr(call)], |ops| {
            matches!(
                ops,
                [
                    Op::Value(Leaf(_)),
                    Op::Construct(Pack(_, 1)),
                    Op::Invoke(Callable(_)),
                    Op::Value(Leaf(_)),
                    Op::Invoke(Call(None, 1, _)),
                    Op::Place(Discard(_))
                ]
            )
        }),
    ];
    for (stmts, expected) in cases {
        let m = Module { tys: tys(), fns: vec![function(&[], stmts, zero())], ..Default::default() };
        let it = Interp::new(&m);
        assert!(
            matches!(it.code(FnId(0)), [ops @ .., Op::Value(Leaf(_)), End] if expected(ops)),
            "{:?}",
            m.fns[0].body
        );
    }
}
