//! The inside of a condition (W8-03 C3b, memo 3.4): the right operand of a
//! `Logic` is walked at the root of an arm of its own (R4), the condition of
//! a `while` in a head of its own, both through one mouth of `Walk::kids`
//! ([`Walk::open`], [`Walk::shut`]). Where the arm of a `Logic` put
//! statements out, or its root is a form or a node that writes, the `Logic`
//! is the `IfExpr` of the arm ([`logic`]), which then stands as any other:
//! at a position of a tree it goes to a `let __t`, at a root it stays
//! (`Walk::expr`). Where the head put statements out, the `while` is a
//! `while true` that begins with them ([`looped`]), and a `break` or a
//! `continue` in it, of the loop around, leaves past that `while true` too
//! ([`Walk::jump`]: `break 1`). Nothing is foreseen: what a condition puts
//! out is known once it is walked.

use onsa_diag::Span;

use super::{Mark, R, Rest, Walk, internal};
use crate::ir::{Block, Expr, ExprKind, Lit, LogicOp, Stmt, StmtKind, Types, UnOp};
use crate::walk::Eval;

/// The right operand of a `Logic` walked at the root of an arm (R4), or the
/// condition of a `while` in its head: the statements it put out, and
/// whether it leaves.
pub(crate) struct Arm {
    pub(super) stmts: Vec<Stmt>,
    pub(super) dead: bool,
}

/// A condition walked apart from its node, which its head makes of it: the
/// arm of a `Logic` an `IfExpr` ([`logic`]), the head of a `while` a
/// `while true` ([`looped`]). Of the children of
/// `walk.rs`, an expression of `Eval::Loop` is only the condition of a
/// `While`, and one of `Eval::Conditional` only the right operand of a
/// `Logic`: a head or an arm met at another node is never reached.
pub(crate) enum Opened {
    Right(Arm),
    Head(Arm),
}

/// Where the walk was when a condition was opened: the statements put out
/// before it, the locals declared, and whether it is a head.
pub(super) struct Open {
    out: Vec<Stmt>,
    undo: usize,
    head: bool,
}

impl Walk<'_> {
    /// Before a child evaluated as `eval`: of the right operand of a `Logic`
    /// (`Conditional`) or the condition of a `while` (`Loop`), what was put
    /// out set aside, and of a head, it counted open ([`Walk::jump`]). The
    /// arms of a form are blocks, so of an expression these are the only
    /// ones (`walk.rs`).
    pub(super) fn open(&mut self, eval: Eval) -> Option<Open> {
        let head = match eval {
            Eval::Conditional => false,
            Eval::Loop => true,
            Eval::Always | Eval::Observed => return None,
        };
        if let (true, Some(n)) = (head, self.heads.last_mut()) {
            *n += 1;
        }
        Some(Open { out: std::mem::take(&mut self.out), undo: self.undo.len(), head })
    }

    /// The condition opened at `open` walked since `m` to `rest`, its root
    /// a form or a node that writes when `root`: of no statement put out
    /// and no such root, as it was, in the tree; else its arm, closed as a
    /// block (C3a1a から (3): no `undo`). A jump is a statement, in a form
    /// (V-09): a head that has one is a `while true` ([`Walk::jump`]).
    pub(super) fn shut(&mut self, open: Open, rest: &Rest, m: Mark, root: bool) -> Option<Opened> {
        if let (true, Some(n)) = (open.head, self.heads.last_mut()) {
            *n -= 1;
        }
        if self.out.is_empty() && !root {
            self.out = open.out;
            return None;
        }
        self.done(rest, m);
        let stmts = std::mem::replace(&mut self.out, open.out);
        let arm = Arm { stmts, dead: self.close(open.undo) };
        Some(if open.head { Opened::Head(arm) } else { Opened::Right(arm) })
    }

    /// The `n` of a jump past `n` bodies of loops (`StmtKind::Break`), past
    /// the `while true` of each head open in those bodies and in the one it
    /// leaves too, as a jump in a head is of the loop around it (§7).
    pub(super) fn jump(&self, n: u32) -> u32 {
        n + self.heads.iter().rev().take(n as usize + 1).sum::<u32>()
    }
}

/// `true` or `false`, at `at`.
fn bool_at(b: bool, at: Span) -> Expr {
    Expr::new(Types::BOOL, at, ExprKind::Lit(Lit::Bool(b)))
}

/// `Logic` `x`, its right operand walked at the root of `arm`, as an
/// `IfExpr`: `a && b` is `if a { arm; b } else { false }`, `a || b` is
/// `if a { true } else { arm; b }`; of an arm that leaves, it has no value.
/// The arm of the constant is made, not walked. Of no `Logic`, an internal
/// error, never reached ([`Opened`]).
pub(super) fn logic(x: &mut Expr, arm: Arm) -> R<()> {
    let ExprKind::Logic { op, lhs, rhs } = std::mem::replace(&mut x.kind, ExprKind::Lit(Lit::Unit)) else {
        return internal(x.span, "an arm of no `Logic`");
    };
    let value = Expr::new(x.ty, x.span, ExprKind::Lit(Lit::Bool(op == LogicOp::Or)));
    let constant = Block { stmts: Vec::new(), value: Some(Box::new(value)) };
    let walked = Block { stmts: arm.stmts, value: (!arm.dead).then_some(rhs) };
    let (then, else_) = if op == LogicOp::And { (walked, constant) } else { (constant, walked) };
    x.kind = ExprKind::IfExpr { cond: lhs, then, else_ };
    Ok(())
}

/// The `while` of condition `c` and body `b`, its condition walked in the
/// head `arm`, as `while true { arm; if !c { break }; b }`; of a head that
/// leaves, `while true { arm }`, its body dropped (not walked) and the loop
/// kept (the review B of U7a3).
pub(super) fn looped(c: &mut Expr, b: &mut Block, arm: Arm) {
    let (span, mut stmts) = (c.span, arm.stmts);
    let cond = std::mem::replace(c, bool_at(true, span));
    if arm.dead {
        b.value = None;
    } else {
        let not = Expr::new(Types::BOOL, span, ExprKind::Unary(UnOp::Not, Box::new(cond)));
        let leave = Block { stmts: vec![Stmt { span, kind: StmtKind::Break(0) }], value: None };
        stmts.push(Stmt { span, kind: StmtKind::If(not, leave, Block::default()) });
        stmts.append(&mut b.stmts);
    }
    b.stmts = stmts;
}
