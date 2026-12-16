//! W8-04 U9: a chain on a `const` is read in the constant's value, its leaf
//! copied only (`code/translate.rs::chain`): the constant first, then each
//! index evaluated and checked from the root out (§3.5, S-1274), with the
//! message and the position of a read of the value of each link.

use std::rc::Rc;

use onsa_core::*;
use onsa_diag::{FileId, Span};

use super::{on_stack, panic_of, sp};
use crate::{Interp, Value};

const U32: CTy = Types::U32;

fn at(n: u32) -> Span {
    Span::new(FileId(0), n, n + 1)
}

fn int(n: i128) -> Expr {
    Expr::new(U32, sp(), ExprKind::Lit(Lit::Int(n)))
}

fn index(ty: CTy, base: Expr, i: Expr, span: Span) -> Expr {
    Expr::new(ty, span, ExprKind::Index { base: Box::new(base), index: Box::new(i), bounds: Bounds::Checked })
}

fn div(a: Expr, b: Expr) -> Expr {
    let kind = ExprKind::Binary { op: BinOp::Div, overflow: Overflow::Checked, lhs: Box::new(a), rhs: Box::new(b) };
    Expr::new(U32, sp(), kind)
}

/// A module of `G: [[U32; 2]; 3]`, `G[i][j] = 10 i + j`, of `BAD: [U32; 2]`
/// whose initializer divides by 0, and of `f() -> U32` of the value `body`
/// (given the types: `[U32; 2]` and `[[U32; 2]; 3]`).
fn module(body: impl Fn(CTy, CTy) -> Expr) -> Module {
    let mut tys = Types::default();
    let row = tys.intern(TyKind::Array(U32, 2));
    let grid = tys.intern(TyKind::Array(row, 3));
    let rows = (0..3).map(|i| Expr::new(row, sp(), ExprKind::Array(vec![int(10 * i), int(10 * i + 1)]))).collect();
    let bad = Expr::new(row, sp(), ExprKind::Array(vec![int(1), div(int(1), int(0))]));
    let consts = vec![
        ConstDef::new(
            "G".into(),
            grid,
            sp(),
            onsa_core::DefId(0),
            ConstInit::Expr(Expr::new(grid, sp(), ExprKind::Array(rows))),
        ),
        ConstDef::new("BAD".into(), row, bad.span, onsa_core::DefId(0), ConstInit::Expr(bad)),
    ];
    let value = body(row, grid);
    let f = FnDef {
        env: 0,
        wrapper: false,
        name: "f".into(),
        params: Vec::new(),
        ret: value.ty,
        sret: false,
        rt: false,
        locals: Vec::new(),
        body: Some(Block { stmts: Vec::new(), value: Some(Box::new(value)) }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
    };
    Module { tys, consts, fns: vec![f], ..Default::default() }
}

fn konst(ty: CTy, i: u32) -> Expr {
    Expr::new(ty, sp(), ExprKind::Const(ConstId(i)))
}

/// `G[i][j]`, the inner index at `at(1)` and the outer at `at(2)`.
fn g_at(row: CTy, grid: CTy, i: Expr, j: Expr) -> Expr {
    index(U32, index(row, konst(grid, 0), i, at(1)), j, at(2))
}

/// Two reads of elements of one constant give their values, and the value
/// of the constant stays in its one slot: no read made a copy of it to read
/// from.
#[test]
fn reads_of_a_constant_share_its_slot() {
    on_stack(|| {
        let m = module(|row, grid| {
            let a = g_at(row, grid, int(2), int(1));
            let b = g_at(row, grid, int(1), int(0));
            Expr::new(
                U32,
                sp(),
                ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Checked, lhs: Box::new(a), rhs: Box::new(b) },
            )
        });
        let interp = Interp::new(&m);
        assert_eq!(interp.call(FnId(0), Vec::new()).ok().and_then(|v| v.to_i128()), Some(31));
        let (Ok(slot), Ok(again)) = (interp.const_slot(ConstId(0)), interp.const_slot(ConstId(0))) else {
            panic!("`G` evaluated")
        };
        assert!(Rc::ptr_eq(&slot, &again));
        drop(again);
        // The cell of the constant and `slot`: no other holder.
        assert_eq!(Rc::strong_count(&slot), 2);
        assert!(matches!(interp.const_value(ConstId(0)), Ok(Value::Array(_))));
    })
}

/// The order of the panics of a chain (§3.5, S-1274): the constant before
/// its first index, an index before its check, an inner check before an
/// outer index; each check at its own element with the message of a read
/// of the value of its base.
#[test]
fn a_chain_on_a_constant_panics_in_order() {
    on_stack(|| {
        let run = |m: &Module| panic_of(Interp::new(m).call(FnId(0), Vec::new()).expect_err("a panic"));
        // The initializer of `BAD` panics before the index `1 / 0` is evaluated.
        let p = run(&module(|row, _| index(U32, konst(row, 1), div(int(2), int(0)), at(3))));
        assert!(p.message.contains("division by zero") && p.span != at(3), "{p:?}");
        // The inner index out of range, before the outer one that divides by 0.
        let p = run(&module(|row, grid| g_at(row, grid, int(3), div(int(1), int(0)))));
        assert_eq!((p.message.as_str(), p.span), ("index 3 out of range for a sequence of length 3", at(1)));
        // The outer index evaluated, then checked.
        let p = run(&module(|row, grid| g_at(row, grid, int(2), div(int(1), int(0)))));
        assert!(p.message.contains("division by zero"), "{p:?}");
        let p = run(&module(|row, grid| g_at(row, grid, int(2), int(2))));
        assert_eq!((p.message.as_str(), p.span), ("index 2 out of range for a sequence of length 2", at(2)));
    })
}

/// The time of a read of an element of a constant does not grow with the
/// constant: of `BIG: [F32; n]`, `f(i) = BIG[i]` called for each `i`, a call
/// of the larger costs at most 4 times one of the smaller (16 times as
/// long, a copy of the whole would cost 16 times). The least of 3 runs.
#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_a_read_of_an_element_does_not_copy_the_constant() {
    on_stack(|| {
        let f32t = Types::float(FloatKind::F32);
        let per_call = |n: u32| {
            let mut tys = Types::default();
            let big = tys.intern(TyKind::Array(f32t, n));
            let one = Expr::new(f32t, sp(), ExprKind::Lit(Lit::F32(1.0)));
            let init = Expr::new(big, sp(), ExprKind::Repeat { elem: Box::new(one), n });
            let i = Expr::new(U32, sp(), ExprKind::Local(LocalId(0)));
            let f = FnDef {
                env: 0,
                wrapper: false,
                name: "f".into(),
                params: vec![Param { local: LocalId(0), mode: Mode::Borrow, ty: U32 }],
                ret: f32t,
                sret: false,
                rt: false,
                locals: vec![Local::value("i", U32)],
                body: Some(Block { stmts: Vec::new(), value: Some(Box::new(index(f32t, konst(big, 0), i, sp()))) }),
                span: sp(),
                fp_relaxed: false,
                test: None,
                decl: None,
                hoisted: Vec::new(),
                ret_local: None,
            };
            let mut m = Module {
                tys,
                consts: vec![ConstDef::new("BIG".into(), big, init.span, onsa_core::DefId(0), ConstInit::Expr(init))],
                fns: vec![f],
                ..Default::default()
            };
            m.fill_all_facts();
            let interp = Interp::new(&m);
            let runs = (0..3).map(|_| {
                let start = std::time::Instant::now();
                for k in 0..n {
                    assert!(interp.call(FnId(0), vec![Value::U32(k)]).is_ok(), "BIG[{k}]");
                }
                start.elapsed() / n
            });
            runs.min().expect("3 runs")
        };
        let (small, large) = (per_call(2048), per_call(32768));
        assert!(large < small * 4, "a call of 32768: {large:?}, of 2048: {small:?}");
    })
}

/// §12.5: a read costs no steps of its own. Use a small remainder
/// in the caller to exercise a continue and the pre-allocation checks.
#[test]
fn steps_belong_to_the_initializer() {
    on_stack(|| {
        let mut m = Module::default();
        let pair = m.tys.intern(TyKind::Tuple(Box::new([U32, U32])));
        let array = m.tys.intern(TyKind::Array(pair, 8));
        let elem = Expr::new(pair, sp(), ExprKind::Tuple(vec![int(0), int(1)]));
        let init = Expr::new(array, sp(), ExprKind::Repeat { elem: Box::new(elem), n: 8 });
        m.consts.push(ConstDef::new("A".into(), array, sp(), onsa_core::DefId(0), ConstInit::Expr(init.clone())));
        let buf = m.tys.intern(TyKind::Buf(Types::float(FloatKind::F32)));
        let zeroed = super::prim(prim::Prim::BufZeroed, buf, vec![int(32)]);
        let stmt = |kind| Stmt { span: sp(), kind };
        let body = Block { stmts: vec![stmt(StmtKind::Continue(0))], value: None };
        let range = StmtKind::for_excluded(LocalId(0), int(0), int(3), body);
        m.fns.push(super::instructions::function(&[U32], vec![stmt(range)], int(0)));
        m.fill_all_facts();
        let interp = Interp::new(&m);
        interp.const_value(ConstId(0)).unwrap();
        interp.steps.set(Some(12));
        assert!(interp.const_slot(ConstId(0)).is_ok());
        assert_eq!(interp.steps.get(), Some(12));

        interp.execute_body(FnId(0), vec![]).unwrap();
        assert_eq!(interp.steps.get(), Some(9));
        for e in [&init, &zeroed] {
            let err = interp.execute_expr(e).unwrap_err();
            assert!(panic_of(Interp::failure_of(err, sp())).message.contains("step limit"));
            assert_eq!(interp.steps.get(), Some(9));
        }
    });
}

#[test]
fn clock_failures_report_independent_panics_and_silence_readers() {
    on_stack(|| {
        for read in [konst(U32, 0), div(konst(U32, 0), int(0))] {
            let mut m = Module::default();
            for (n, e) in [div(int(1), int(0)), read, div(int(2), int(0))].into_iter().enumerate() {
                let mut c = ConstDef::new(format!("f.__k{n}"), U32, at(n as u32), DefId(0), ConstInit::Expr(e));
                c.kind = ConstKind::Clock;
                m.consts.push(c);
            }
            m.graph = ItemGraph::of(&m);
            let (failed, ds) = crate::consts::evaluate(&mut m, (vec![false; 3], Vec::new()));
            assert_eq!(failed, [true; 3]);
            assert!(ds.iter().all(|d| d.code == onsa_diag::Code::E0419));
            assert_eq!(ds.iter().map(|d| d.span).collect::<Vec<_>>(), [at(0), at(2)]);
        }
    });
}
