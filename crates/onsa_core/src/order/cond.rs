//! The inside of a condition (W8-03 C3b, memo 3.4): the right operand of a
//! `Logic` is walked at the root of an arm of its own (R4, `Walk::kids`),
//! and where that arm put statements out, or its root is a form or a node
//! that writes, the `Logic` is the `IfExpr` of the arm ([`logic`]), which
//! then stands as any other: at a position of a tree it goes to a
//! `let __t`, at a root it stays (`Walk::expr`). Nothing is foreseen: what
//! the right operand puts out is known once it is walked.

use crate::ir::{Block, Expr, ExprKind, Lit, LogicOp, Stmt};

/// The right operand of a `Logic` walked at the root of an arm (R4): the
/// statements it put out, and whether it leaves.
pub(crate) struct Arm {
    pub(super) stmts: Vec<Stmt>,
    pub(super) dead: bool,
}

/// `Logic` `x`, its right operand walked at the root of `arm`, as an
/// `IfExpr`: `a && b` is `if a { arm; b } else { false }`, `a || b` is
/// `if a { true } else { arm; b }`; of an arm that leaves, it has no value.
/// The arm of the constant is made, not walked.
pub(super) fn logic(x: &mut Expr, arm: Arm) {
    x.kind = match std::mem::replace(&mut x.kind, ExprKind::Zeroed) {
        ExprKind::Logic { op, lhs, rhs } => {
            let value = Expr::new(x.ty, x.span, ExprKind::Lit(Lit::Bool(op == LogicOp::Or)));
            let constant = Block { stmts: Vec::new(), value: Some(Box::new(value)) };
            let walked = Block { stmts: arm.stmts, value: (!arm.dead).then_some(rhs) };
            let (then, else_) = if op == LogicOp::And { (walked, constant) } else { (constant, walked) };
            ExprKind::IfExpr { cond: lhs, then, else_ }
        }
        kind => kind,
    };
}
