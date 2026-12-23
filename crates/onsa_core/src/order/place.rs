//! The places of the normalization (W8-03 C3a2, memo 2.4 and 3.3): a place
//! walked from its root step by step, the prefix of a step named.

use onsa_diag::Span;

use super::{Finish, R, Stack, Walk, internal};
use crate::effects::{self, Own};
use crate::ir::{LocalId, Parts, Place, Stmt};
use crate::walk::{Of, PlaceRole, place_children};

impl Walk<'_> {
    /// Place `p`, used as `role`, its prefixes named written through when
    /// `write`, at `at` but of a step `Index`, at its own: a step is the
    /// node of its prefix and its index, whose check is an effect of it
    /// (E1), a step `Field` of its prefix alone, a local a leaf.
    pub(super) fn place(&mut self, stack: &mut Stack, i: usize, role: PlaceRole, write: bool, at: Span) {
        let p = stack.parts[i].place();
        let own = effects::place(p) != Own::Pure;
        let outer = at;
        let at = if let Place::Index(_, _, at, _) = p { *at } else { at };
        let stands = stack.stands.len();
        place_children(p, role, &mut |c| stack.stands.push(super::node::standing(Of::Place, &c, false, &self.m.tys)));
        let head = super::Head { own, write, ..super::Head::at(at) };
        stack.start(i, head, stands, Finish::Place(write, outer), self.reads.len());
    }

    /// The statement that names the prefix `b` of a step by a new `__r`,
    /// written through when `write`, `b` replaced by it: never copied. Its
    /// type is of its form ([`Parts::place`], of a local made too); a place
    /// of none is an internal error.
    pub(super) fn name(&mut self, b: &mut Place, write: bool, at: Span) -> R<Stmt> {
        let (root, n) = (b.root().0 as usize, self.f.locals.len());
        let local = if root < n { self.f.locals.get(root) } else { self.locals.get(root - n) };
        let parts = Parts { tys: &self.m.tys, types: &self.m.types };
        let Some(ty) = local.and_then(|l| parts.below(l.ty, b).ok()) else {
            return internal(at, "a prefix of a place of no type named");
        };
        let p = std::mem::replace(b, Place::Local(LocalId(0)));
        let (l, s) = self.named(ty, p, write, at);
        *b = Place::Local(l);
        Ok(s)
    }
}
