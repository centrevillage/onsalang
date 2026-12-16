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
