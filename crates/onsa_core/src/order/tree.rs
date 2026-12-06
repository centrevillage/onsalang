//! The positions of an expression (W8-03 C3, R1): at a root (a statement,
//! the value of a block) a form of statements and a node that writes stay,
//! at a position of a tree they go out to a `let __t` before, read once
//! they are walked; a block is flattened at both.

use super::{Left, Mark, R, Rest, Slot, Walk};
use crate::effects;
use crate::ir::{Expr, ExprKind, Lit, Local, LocalKind, Stmt, StmtKind};
use crate::walk::{Role, Shape, chain, shape};

impl Walk<'_> {
    /// `x`, of `role`, read as a place when `place` (N6), its value stored
    /// where it goes when `dest`, the base of a place when `base`, at a
    /// position of a tree when `tree` (else at a root): what is left of it,
    /// and what it leaves to the earlier children: of a literal there, its
    /// parts. A form at a position of a tree goes to a `let`, so the values
    /// of its arms are stored where they go; so does one read as a place
    /// that is no chain (`walk::chain`).
    pub(super) fn expr<'e>(
        &mut self,
        x: &'e mut Expr,
        (role, place): (Role, bool),
        dest: bool,
        base: bool,
        tree: bool,
    ) -> R<(Rest, Left<'e>)> {
        let m = self.mark();
        while let ExprKind::Block(_) = x.kind {
            if !self.flatten(x)? {
                return Ok((Rest::default(), Left::One(Slot::Expr(x))));
            }
        }
        if !base && !self.spine(x)? {
            return Ok((Rest::default(), Left::One(Slot::Expr(x))));
        }
        if dest && shape(x) == Shape::Literal {
            let (rest, parts, _) = self.node(x, role, dest, base)?;
            return Ok((rest, Left::Parts(parts)));
        }
        // At its head, where the values of the arms of a form go (C3a2 から (1)).
        let form = effects::form(x);
        let (rest, _, arm) = self.node(&mut *x, role, dest || form && tree, base)?;
        if let Some(arm) = arm {
            super::cond::logic(x, arm)?;
        }
        // Once it is walked, as V-09 and V-31 read it: a `Logic` made a form (R4) too.
        if tree && !self.dead && self.observed == 0 && (effects::rooted(x, &self.m.tys) || place && !chain(x)) {
            self.extract(x, role, &rest, m);
            return Ok((Rest::default(), Left::One(Slot::Expr(x))));
        }
        Ok((rest, Left::One(Slot::Expr(x))))
    }

    /// Block `x` flattened (`Scope::Inline`: it closes neither names nor
    /// lives): its statements put out, and `x` its value. False when it has
    /// none or leaves, `x` then `()`.
    fn flatten(&mut self, x: &mut Expr) -> R<bool> {
        let ExprKind::Block(b) = &mut x.kind else { return Ok(true) };
        let (stmts, value) = (std::mem::take(&mut b.stmts), b.value.take());
        x.kind = ExprKind::Lit(Lit::Unit);
        self.stmts(stmts)?;
        match value {
            Some(v) if !self.dead => *x = *v,
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// The blocks of the chain of bases of `x` (of its links,
    /// `paths::base_mut`, as `Path::of_expr`) flattened in their order, before its
    /// head is read (C4b2, S1): the one outermost node of a place holds its
    /// read (`Walk::node`), its bases walked as bases. They are evaluated
    /// first in `x`, so the order is the same. The blocks of its indices
    /// and of the range of a slice stay, after the bases. False when one leaves, as [`Walk::flatten`].
    fn spine(&mut self, x: &mut Expr) -> R<bool> {
        let mut x = x;
        while let Some(base) = crate::paths::base_mut(x) {
            while let ExprKind::Block(_) = base.kind {
                if !self.flatten(base)? {
                    return Ok(false);
                }
            }
            x = base;
        }
        Ok(true)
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
        // (DST) and V-13 read what a `__t` of a view views (`paths::tails`), the verifier's table.
        if self.m.facts(e.ty).views {
            self.alias.define(l, &e);
        }
        Stmt { span: e.span, kind: StmtKind::Let(l, e) }
    }
}
