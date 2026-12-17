//! The drop points of a body (R-32, §12.2): what the end of a scope, an
//! exit, a consumer that ran or an assignment leaves, and the items that
//! wait for them (the walk of the control and its items are `flow.rs`).

use onsa_diag::Span;
use onsa_diag::internal::bug;
use onsa_syntax::ast::{ExprId, ExprKind, PatId, PatKind};

use super::check::Walker;
use super::consume::Movable;
use super::flow::{Item, Nameless, Run};
use super::place::place_of;
use super::state::Releases;
use super::walk::Pos;
use crate::Kind;
use crate::binding::no_drop;
use crate::body::{DropPoint, Dropped, LocalId, Unbound};
use crate::sources::{Open, What, leaves};
use crate::ty::{ConstArg, Ty, TyId};

/// What leaves the items of a scope ([`Walker::drops`]): its end (of a
/// block, an arm, a consumer that ran, the iteration of an owned `for`), or
/// an exit (a `return`, a `?`, a `break`, a `continue`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Leave {
    End,
    Exit,
}

impl Walker<'_> {
    /// The drop points at the end of `scope`, of the items after the first
    /// `outer`: its bindings. A value made waits for its consumer, which
    /// ends in the scope ([`Walker::temps`]).
    pub(super) fn ends(&mut self, r: &Run, outer: usize, scope: Span) {
        if r.droppable(outer).any(|i| matches!(i, Item::Nameless(Nameless::Temp(_)))) {
            bug(Some(scope), "a value made that waits for no consumer at the end of a scope")
        }
        self.drops(r, outer, Span::empty(scope.file, scope.end), Leave::End);
    }

    /// The drop points of the items after the first `from`, which the end
    /// of their scope, of the call or the index that waits for them
    /// ([`Walker::ran`]), or an exit at `at` leaves (`leave`, R-32, §12.2;
    /// those that may be dropped, [`Run::droppable`]): each owned binding that
    /// may hold its value there, not Copy (surely if live on every path; of
    /// one released on every path, unless each release moves, S-1030); a
    /// value that waits (A-1), surely: it is made on every path to the
    /// exit, and consumed at the end of its consumer; one borrowed, there too;
    /// the rest of an owned `for` (S-1037), at its end (`iterate`) or left
    /// early; none where no path reaches (S-873). The one place that decides them.
    pub(super) fn drops(&mut self, r: &Run, from: usize, at: Span, leave: Leave) {
        let exit = leave == Leave::Exit;
        for item in r.droppable(from) {
            let (what, sure, unless) = match item {
                Item::Local(l) => {
                    let ty = self.info.locals[l.0 as usize].ty;
                    let Some((sure, unless)) = self.has_value(r, l, ty) else { continue };
                    (if exit { Dropped::Exit(l) } else { Dropped::End(l) }, sure, unless)
                }
                Item::Nameless(Nameless::Value(e)) if exit => (Dropped::Value(e), true, None),
                Item::Nameless(Nameless::Temp(e)) => {
                    (if exit { Dropped::Value(e) } else { Dropped::Temp(e) }, true, None)
                }
                Item::Nameless(Nameless::Value(_)) => continue,
                Item::Nameless(Nameless::IterRest(e, root)) => {
                    (Dropped::IterRest { iter: e, early: exit, root }, true, None)
                }
                Item::Nameless(Nameless::Discard(u, sure)) => (Dropped::Discard(u), sure, None),
            };
            self.drop_point(r, at, what, (sure, unless));
        }
    }

    /// Whether `l` may hold there a value of the type `ty` (a place of it)
    /// that is not Copy, and surely; of one released on every path, its
    /// releases (`Delta::lives`). The one test of
    /// [`Walker::drops`] and of an overwrite.
    fn has_value<'r>(&mut self, r: &'r Run, l: LocalId, ty: TyId) -> Option<(bool, Option<&'r Releases>)> {
        r.cur.state().lives(l).filter(|_| self.kind_of(ty) != Some(Kind::Copy))
    }

    /// The assignment to `target`, a place of `l`: the value the place held
    /// is dropped there (R-32, S-1038: of a `var`, a `move` or an `inout`
    /// parameter alike, by the type of the place), if it may hold one (not
    /// after the whole was moved on every path). The one place that decides it.
    pub(super) fn overwrite(&mut self, r: &Run, (l, whole): (LocalId, bool), target: ExprId) {
        let at = self.ast.expr(target).span;
        let Some(&ty) = self.info.expr_types.get(&target) else {
            bug(Some(at), "an assignment to a place with no type")
        };
        if let Some(held) = self.has_value(r, l, ty) {
            self.drop_point(r, at, Dropped::Overwrite(target, whole.then_some(l)), held);
        }
    }

    /// The operand `e`, walked at `pos` (of a call, a receiver, a literal,
    /// an assignment or an index, whose consumer runs after the operands
    /// after it): its value waits there for them (A-1), until the consumer
    /// runs ([`Walker::ran`]), if it is owned ([`Walker::owned`]) and `pos`
    /// consumes; a value made that it stands for (its tails, the bases of
    /// its paths and partial views, D2) where a call or an index borrows it,
    /// too (D3, R-483, [`Walker::temps`]).
    /// The one place that decides it.
    pub(super) fn waits(&mut self, r: &mut Run, e: ExprId, pos: Pos) {
        let x = self.value_of(e);
        if pos.row().consumes {
            if self.owned(x) {
                r.push(Nameless::Value(x));
            }
        } else if pos.row().waits {
            self.temps(r, x);
        }
    }

    /// The element `elem` of `[elem; N]`, the literal `e`, at `pos`: where
    /// the length may be 0 (0, or a const parameter), the value it puts, if
    /// owned ([`Walker::owned`]) and `pos` consumes, is put in no element and
    /// dropped there (S-1045, §2.4, §12.2). The one place that decides it.
    pub(super) fn repeated(&mut self, r: &Run, e: ExprId, elem: ExprId, pos: Pos) {
        let x = self.value_of(elem);
        let Some(&ty) = self.info.expr_types.get(&e) else { bug(Some(self.ast.expr(e).span), "an array with no type") };
        let Ty::Array(_, len) = self.a.types.get(ty) else { return };
        let zero = match self.a.types.const_arg(*len) {
            Some(ConstArg::Value(0)) => true,
            Some(ConstArg::Param(_)) => false,
            Some(ConstArg::Poly(p)) if p.may_be_zero() => false,
            Some(ConstArg::Poly(_) | ConstArg::Over(_)) => return,
            Some(ConstArg::Value(_) | ConstArg::Var(_) | ConstArg::Error) | None => return,
        };
        if pos.row().consumes && self.owned(x) {
            self.drop_point(r, self.ast.expr(x).span, Dropped::Unplaced { value: x, zero }, (true, None));
        }
    }

    /// The value `e` puts: without parentheses and `move`.
    pub(super) fn value_of(&self, e: ExprId) -> ExprId {
        let mut x = e;
        while let ExprKind::Move(y) = &self.ast.expr(x).kind {
            x = *y;
        }
        x
    }

    /// The values made that `e` stands for where a call or an index borrows
    /// them (D3, R-483: [`leaves`], its tails, the bases of its paths and
    /// partial views, the elements of a literal opened, §5.2, §5.3): each
    /// waits for the one consumer, whose end drops it (an index or a partial
    /// view keeps it waiting only over its operands, R-557: `Walker::call`,
    /// `Walker::expr`); a place is borrowed, not dropped. Linear in `e`.
    fn temps(&mut self, r: &mut Run, e: ExprId) {
        for leaf in leaves(self.cx(), e, Open::Arg) {
            if let What::Value(x) = leaf.what
                && self.made(x, false)
            {
                r.push(Nameless::Temp(x));
            }
        }
    }

    /// Whether the value of `x` is owned where it is consumed or dropped:
    /// an Affine place moved, a Dup value not Copy (released or copied,
    /// §5.2) that needs a drop (not a value that needs no drop, S-610,
    /// S-613, R-461, S-1065: the binding stage's [`no_drop`]), an Affine new
    /// value. The one place that decides it.
    pub(super) fn owned(&mut self, x: ExprId) -> bool {
        let Some(&ty) = self.info.expr_types.get(&x) else { return false };
        match (self.kind_of(ty), place_of(self.ast, self.names, x)) {
            (Some(Kind::Shared), _) => !no_drop(self.ast, self.names, self.info, x),
            (_, Some(p)) => self.movable(&p, ty) == Some(Movable::Owned),
            (kind, None) => kind == Some(Kind::Affine),
        }
    }

    /// The consumer of the items after the first `from` (a call, an index)
    /// ran: the values it borrows are dropped (R-32), the others it took.
    pub(super) fn ran(&mut self, r: &mut Run, from: usize, at: Span) {
        self.drops(r, from, at, Leave::End);
        r.forget(from);
    }

    /// The end of the body `root` walked in `r`: the drop points of the
    /// parameters.
    pub(super) fn body_end(&mut self, r: &Run, root: ExprId) {
        self.ends(r, 0, self.ast.expr(root).span);
    }

    /// A drop point met by the walk that reports, where a path reaches;
    /// `unless`: the releases it is one only if one of them copies.
    pub(super) fn drop_point(&mut self, r: &Run, at: Span, what: Dropped, (sure, unless): (bool, Option<&Releases>)) {
        if self.reports && r.cur.state().reaches() {
            if let Some(xs) = unless {
                self.m.unless.push((self.m.drops.len(), xs.clone()));
            }
            self.m.drops.push(DropPoint { at, what, sure });
        }
    }

    /// The parts of a value an owned head consumes that the pattern `p`
    /// binds to no name (§5.4, S-1036, S-1044), in the scope: of a `_`, a
    /// literal and a constant, the part it matches; of a struct pattern's
    /// last `_`, the fields it leaves; none of a variant with no payload;
    /// in a choice, maybe (`sure`). The one place that decides them.
    // A variant with no payload leaves nothing, nested too; a constant drops
    // the part it matches, as a literal does (S-1044).
    pub(super) fn discards(&mut self, r: &mut Run, p: PatId, sure: bool) {
        let ast = self.ast;
        self.discard(r, Unbound::Pat(p), sure);
        match &ast.pat(p).kind {
            PatKind::TupleStruct { elems: ps, .. } | PatKind::Tuple(ps) => {
                ps.iter().for_each(|&q| self.discards(r, q, sure))
            }
            PatKind::Or(ps) => ps.iter().for_each(|&q| self.discards(r, q, false)),
            PatKind::Struct { fields, .. } => fields.iter().for_each(|&(_, q)| self.discards(r, q, sure)),
            PatKind::Bind(_) | PatKind::Wild | PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Path(_) => {}
        }
    }

    /// `u` in the scope, if it binds a part that is not Copy to no name
    /// (`BodyInfo::discards`).
    pub(super) fn discard(&mut self, r: &mut Run, u: Unbound, sure: bool) {
        let info = self.info;
        let tys = info.discards.get(&u).map_or(&[][..], |d| &d.tys);
        if tys.iter().any(|&t| self.kind_of(t) != Some(Kind::Copy)) {
            r.push(Nameless::Discard(u, sure));
        }
    }
}
