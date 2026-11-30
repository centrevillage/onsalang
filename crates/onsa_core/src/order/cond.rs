//! The inside of a condition (W8-03 C3b, memo 3.4): the right operand of a
//! `Logic` is walked at the root of an arm of its own (R4), the condition of
//! a `while` in a head of its own, both through one mouth of `Walk::kids`
//! ([`Walk::open`], [`Walk::shut`]). Where the arm of a `Logic` put
//! statements out, or its root is a form or a node that writes, the `Logic`
//! is the `IfExpr` of the arm ([`logic`]), which then stands as any other:
//! at a position of a tree it goes to a `let __t`, at a root it stays
//! (`Walk::expr`). Where the head put statements out, the `while` is a
//! `while true` that begins with them ([`looped`]), and a `break` or a
//! `continue` in it, of the loop around, sets a flag and leaves the
//! `while true` ([`Walk::jump`]), the flag tried after it ([`Walk::flagged`]).
//! Nothing is foreseen: what a condition puts out is known once it is walked.

use onsa_diag::Span;

use super::{Mark, R, Rest, Walk, internal};
use crate::ir::{Block, Expr, ExprKind, Lit, Local, LocalId, LogicOp, Place, Stmt, StmtKind, Types, UnOp};
use crate::walk::Eval;

/// The right operand of a `Logic` walked at the root of an arm (R4), or the
/// condition of a `while` in its head: the statements it put out, and
/// whether it leaves.
pub(crate) struct Arm {
    pub(super) stmts: Vec<Stmt>,
    pub(super) dead: bool,
}

/// The flags of a head, made by a `break` or a `continue` in it (memo 3.4).
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct Flags {
    brk: Option<LocalId>,
    cont: Option<LocalId>,
}

/// A condition walked apart from its node, which its head makes of it: the
/// arm of a `Logic` an `IfExpr` ([`logic`]), the head of a `while` a
/// `while true` ([`looped`]) with the flags it made. Of the children of
/// `walk.rs`, an expression of `Eval::Loop` is only the condition of a
/// `While`, and one of `Eval::Conditional` only the right operand of a
/// `Logic`: a head or an arm met at another node is never reached.
pub(crate) enum Opened {
    Right(Arm),
    Head(Arm, Flags),
}

/// Where the walk was when a condition was opened: the statements put out
/// before it, the locals declared, and of a head, the flags around it.
pub(super) struct Open {
    out: Vec<Stmt>,
    undo: usize,
    flags: Option<Option<Flags>>,
}

impl Walk<'_> {
    /// Before a child evaluated as `eval`: of the right operand of a `Logic`
    /// (`Conditional`) or the condition of a `while` (`Loop`), what was put
    /// out set aside, and of a head, its flags. The arms of a form are
    /// blocks, so of an expression these are the only ones (`walk.rs`).
    pub(super) fn open(&mut self, eval: Eval) -> Option<Open> {
        let flags = match eval {
            Eval::Conditional => None,
            Eval::Loop => Some(self.flags.replace(Flags::default())),
            Eval::Always | Eval::Observed => return None,
        };
        Some(Open { out: std::mem::take(&mut self.out), undo: self.undo.len(), flags })
    }

    /// The condition opened at `open` walked since `m` to `rest`, its root
    /// a form or a node that writes when `root`: of no statement put out
    /// and no such root, as it was, in the tree (a flag puts a statement
    /// out); else its arm, closed as a block (C3a1a から (3): no `undo`).
    pub(super) fn shut(&mut self, open: Open, rest: &Rest, m: Mark, root: bool) -> Option<Opened> {
        let flags = open.flags.map(|outer| std::mem::replace(&mut self.flags, outer));
        if self.out.is_empty() && !root {
            self.out = open.out;
            return None;
        }
        self.done(rest, m);
        let stmts = std::mem::replace(&mut self.out, open.out);
        let arm = Arm { stmts, dead: self.close(open.undo) };
        Some(match flags {
            Some(f) => Opened::Head(arm, f.unwrap_or_default()),
            None => Opened::Right(arm),
        })
    }

    /// The statements of a `break` (when `brk`) or a `continue` at `at`: in
    /// a head, of the loop around it, its flag set and a `break` that leaves
    /// the `while true` of the head (the flag made at the first).
    pub(super) fn jump(&mut self, brk: bool, at: Span) -> Vec<Stmt> {
        let st = |kind| Stmt { span: at, kind };
        let Some(mut flags) = self.flags else {
            return vec![st(if brk { StmtKind::Break } else { StmtKind::Continue })];
        };
        let (slot, name) = if brk { (&mut flags.brk, "__break") } else { (&mut flags.cont, "__continue") };
        let l = *slot.get_or_insert_with(|| self.local(Local::value(name, Types::BOOL)));
        self.flags = Some(flags);
        vec![st(StmtKind::Assign(Place::Local(l), bool_at(true, at))), st(StmtKind::Break)]
    }

    /// Of the flags made in a head of a `while` at `at`: their `let`s, to go
    /// before the `while true`, and the statements that try them, after it,
    /// each a jump where the walk is (of an outer head, its flag).
    pub(super) fn flagged(&mut self, f: Flags, at: Span) -> (Vec<Stmt>, Vec<Stmt>) {
        let (mut lets, mut tries) = (Vec::new(), Vec::new());
        for (l, brk) in [(f.brk, true), (f.cont, false)] {
            let Some(l) = l else { continue };
            lets.push(Stmt { span: at, kind: StmtKind::Let(l, bool_at(false, at)) });
            let jump = Block { stmts: self.jump(brk, at), value: None };
            let flag = Expr::new(Types::BOOL, at, ExprKind::Local(l));
            tries.push(Stmt { span: at, kind: StmtKind::If(flag, jump, Block::default()) });
        }
        (lets, tries)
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
    let ExprKind::Logic { op, lhs, rhs } = std::mem::replace(&mut x.kind, ExprKind::Zeroed) else {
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
        let leave = Block { stmts: vec![Stmt { span, kind: StmtKind::Break }], value: None };
        stmts.push(Stmt { span, kind: StmtKind::If(not, leave, Block::default()) });
        stmts.append(&mut b.stmts);
    }
    b.stmts = stmts;
}
