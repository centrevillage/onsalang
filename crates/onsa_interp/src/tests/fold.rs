//! M11-10 U6b1: a fold of whether a branch is never taken (§11.5, S-1555,
//! S-1564), of the outcomes of its leaves in three values: a leaf that
//! panics (deferred) or that the path of its constant skips is unknown, and
//! the fold gives no error.

use onsa_core::*;

use super::sp;
use crate::{Interp, Value};

fn clock(m: &mut Module, init: ConstInit, on_path: bool) -> ConstId {
    let mut c = ConstDef::new(format!("f.__k{}", m.consts.len()), Types::BOOL, sp(), DefId(0), init);
    (c.kind, c.on_path) = (ConstKind::Clock, on_path);
    m.consts.push(c);
    ConstId(m.consts.len() as u32 - 1)
}

fn expr(ty: CTy, kind: ExprKind) -> ConstInit {
    ConstInit::Expr(Expr::new(ty, sp(), kind))
}

/// The leaves `true`, `false`, one that panics on its path and one its path
/// skips, then of each fold of them, its value.
fn values(folds: &[Vec<FoldNode>]) -> Vec<bool> {
    let mut m = Module::default();
    m.messages.push("unreachable".into());
    let (yes, no) = (Lit::Bool(true), Lit::Bool(false));
    let (t, f) = (
        clock(&mut m, expr(Types::BOOL, ExprKind::Lit(yes)), false),
        clock(&mut m, expr(Types::BOOL, ExprKind::Lit(no)), false),
    );
    let int = |n| Box::new(Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(n))));
    let div = ExprKind::Binary { op: BinOp::Div, overflow: Overflow::Checked, lhs: int(1), rhs: int(0) };
    let panics = clock(&mut m, expr(Types::U32, div), true);
    let untaken = ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Untaken, shown: Vec::new() };
    let skipped = clock(&mut m, expr(Types::BOOL, untaken), false);
    assert_eq!([t, f, panics, skipped].map(|c| c.0), [0, 1, 2, 3]);
    let ids: Vec<ConstId> = folds.iter().map(|n| clock(&mut m, ConstInit::Fold(n.clone()), false)).collect();
    m.graph = ItemGraph::of(&m);
    let n = m.consts.len();
    let (failed, ds, limits, _) = crate::consts::evaluate(&mut m, (vec![false; n], Vec::new()));
    assert!(ds.is_empty() && limits.is_empty(), "{ds:?}");
    assert!(m.const_(ConstId(2)).outcome().is_some_and(|o| matches!(o, Outcome::Deferred(_))));
    assert!(m.const_(ConstId(3)).skipped());
    assert!(ids.iter().all(|k| !failed[k.0 as usize]));
    let interp = Interp::new(&m);
    ids.iter().map(|&k| matches!(interp.const_value(k), Ok(Value::Bool(true)))).collect()
}

#[test]
fn a_fold_is_true_where_its_leaves_decide_it() {
    use FoldNode::*;
    let leaf = |k| Leaf(ConstId(k));
    let folds = [
        vec![leaf(0)],
        vec![leaf(1), Not(0)],
        vec![leaf(2), leaf(0), Or(0, 1)],
        vec![leaf(3), leaf(1), Not(1), And(2, 0), Or(3, 2)],
        vec![leaf(1), Unknown, And(0, 1), Not(2)],
    ];
    assert_eq!(values(&folds), [true; 5]);
}

/// A leaf that panics or is skipped and an `Unknown` are none of `true` and `false`.
#[test]
fn a_fold_of_an_unknown_leaf_is_false() {
    use FoldNode::*;
    let leaf = |k| Leaf(ConstId(k));
    let folds = [
        vec![leaf(2)],
        vec![leaf(2), Not(0)],
        vec![leaf(3), Not(0)],
        vec![leaf(2), leaf(0), And(0, 1)],
        vec![Unknown, leaf(1), Or(0, 1)],
        vec![leaf(1)],
    ];
    assert_eq!(values(&folds), [false; 6]);
}

#[test]
fn a_fold_read_through_a_name_keeps_unknown() {
    use FoldNode::*;
    // S-1568 (1): let c = k && true; match c { b => if b { ... } else { ... } }.
    let folds = [vec![Unknown, Leaf(ConstId(0)), And(0, 1)], vec![Leaf(ConstId(4)), Not(0)]];
    assert_eq!(values(&folds), [false, false]);
}
