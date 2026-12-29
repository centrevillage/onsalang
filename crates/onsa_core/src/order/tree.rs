//! The positions of an expression (W8-03 C3, R1): at a root (a statement,
//! the value of a block) a form of statements and a node that writes stay,
//! at a position of a tree they go out to a `let __t` before, read once
//! they are walked; a block is flattened at both.

use super::{Mark, Position, Rest, Stack, Step, Walk};
use crate::effects;
use crate::ir::{Expr, ExprKind, Lit, Local, LocalKind, Stmt, StmtKind};
use crate::walk::{Role, chain_in};

impl Walk<'_> {
    /// `x`, of `role`, read as a place when `place` (N6), its value stored
    /// where it goes when `dest`, the base of a place when `base`, at a
    /// position of a tree when `tree` (else at a root): what is left of it,
    /// and what it leaves to the earlier children: of a literal there, its
    /// parts. A form at a position of a tree goes to a `let`, so the values
    /// of its arms are stored where they go; so does one read as a place
    /// that is no chain (`walk::chain`).
    pub(super) fn expr(&mut self, stack: &mut Stack, pos: Position) {
        // Flatten the base chain before reading its outermost place. Only
        // move values here: their heads are read after the statements. If
        // one leaves, the rest of the chain is unreachable too.
        let mut x = stack.parts[pos.i].expr();
        let mut stmts = Vec::new();
        let valid = 'bases: loop {
            while let ExprKind::Block(b) = &mut x.kind {
                if stmts.is_empty() {
                    stmts = std::mem::take(&mut b.stmts);
                } else {
                    stmts.append(&mut b.stmts);
                }
                let Some(v) = b.value.take() else {
                    x.kind = ExprKind::Lit(Lit::Unit);
                    break 'bases false;
                };
                *x = *v;
            }
            if pos.base {
                break true;
            }
            let Some(base) = crate::paths::base_mut(x) else { break true };
            x = base;
        };
        if valid && stmts.is_empty() {
            self.node(stack, pos);
        } else {
            stack.todo.push(Step::Node(pos, valid));
            if !stmts.is_empty() {
                stack.todo.push(Step::Stmts(stmts.into_iter()));
            }
        }
    }

    pub(super) fn end_expr(&mut self, x: &mut Expr, pos: Position, rest: Rest) -> Rest {
        let Position { tree, place, role, m, .. } = pos;
        // Once it is walked, as V-09 and V-31 read it: a `Logic` made a form (R4) too.
        if tree && !self.dead && self.observed == 0 && self.rooted(x, place) {
            self.extract(x, role, &rest, m);
            return Rest::default();
        }
        rest
    }

    /// A deferred hole can make the read an IfExpr (V-09), even at the
    /// root of a short-circuit operand. A skipped table can leave a panic
    /// in place of a chain (V-31).
    pub(super) fn rooted(&self, x: &Expr, place: bool) -> bool {
        effects::rooted(x, &self.m.tys)
            || place && !chain_in(x, self.m)
            || x.replica(&self.m.consts).is_some_and(|k| place || self.m.const_(k).on_path)
    }

    /// `x` of `role` evaluated into a new `__t` before, and replaced by it
    /// (R1), `rest` left of it since `m`.
    fn extract(&mut self, x: &mut Expr, role: Role, rest: &Rest, m: Mark) {
        let s = self.hold(x, role);
        self.put(s, rest, m);
    }

    /// The statement that evaluates `x` of `role` into a new `__t`, `x`
    /// replaced by it. Of a position that borrows (a read, a base, an
    /// `inout`), the `__t` of a value not Copy that is the bits of what
    /// places own does not own it (`owns::let_kind`, W8-04); of one that
    /// takes it, it does, and gives it there (`owns::taken`).
    pub(super) fn hold(&mut self, x: &mut Expr, role: Role) -> Stmt {
        let copy = self.m.facts(x.ty).copy;
        let kind = match role {
            Role::Read | Role::Base | Role::Inout => {
                crate::owns::let_kind(x, copy, &mut |ty| self.local(Local::value("__owned", ty)))
            }
            Role::Consume | Role::Dest => LocalKind::Value,
        };
        let l = self.local(Local { kind, ..Local::value("__t", x.ty) });
        let read = Expr::new(x.ty, x.span, ExprKind::Local(l));
        let given = match role {
            Role::Consume | Role::Dest => crate::owns::taken(read, copy),
            Role::Read | Role::Base | Role::Inout => read,
        };
        let e = std::mem::replace(x, given);
        Stmt { span: e.span, kind: StmtKind::Let(l, e) }
    }
}
