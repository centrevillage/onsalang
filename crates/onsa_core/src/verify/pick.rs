//! V-35: the place of a binding of a choice, `Place::Pick` (W8-06 U6).
//! It is at the top of the place of an `Alias`, a `Move` and a `Drop`, or
//! an alt of a `Pick`; its alts, two or more, are of one type and one root,
//! each index a literal, a constant or a local; its choice is a read of a
//! `U32` local of a value, no parameter, written nowhere past a `Pick` that
//! reads it (in the order of the walk, by the writes of V-11's facts).

use super::owned::wrote;
use super::{R, Rule, V};
use crate::effects::steady;
use crate::ir::{ExprKind, LocalKind, Place, Types};
use crate::walk::{Child, Of, PlaceRole};

impl V<'_> {
    /// Place `p`, a child of `of` used as `role`, before its parts: of a
    /// step, its base no `Pick`; of a `Pick`, its rule, its choice then picked.
    pub(super) fn pick_place(&mut self, of: Of<'_>, p: &Place, role: PlaceRole) -> R<()> {
        let fail = |v: &Self, msg: &str| Err(v.err(Rule::V35, msg));
        let (choice, alts) = match p {
            Place::Field(b, _) | Place::Index(b, ..) | Place::Payload(b, ..) if matches!(**b, Place::Pick { .. }) => {
                return fail(self, "a `Pick` under a step");
            }
            Place::Pick { choice, alts } => (choice, alts),
            _ => return Ok(()),
        };
        if !matches!(of, Of::Place)
            && !matches!(role, PlaceRole::Alias | PlaceRole::Move | PlaceRole::Dup | PlaceRole::Drop)
        {
            return fail(self, "a `Pick` not of an `Alias`, a `Move`, a `Dup` or a `Drop`");
        }
        let Some(f) = self.f else { return fail(self, "a `Pick` out of a function") };
        if alts.len() < 2 {
            return fail(self, "a `Pick` of fewer than two alts");
        }
        let ExprKind::Local(c) = choice.kind else { return fail(self, "the choice of a `Pick` not a local") };
        let local = f.locals.get(c.0 as usize);
        if !local.is_some_and(|l| l.kind == LocalKind::Value && l.ty == Types::U32)
            || f.params.iter().any(|q| q.local == c)
        {
            return fail(self, "the choice of a `Pick` not a local of a `U32` value");
        }
        let parts = self.parts();
        let ty = |a: &Place| parts.place(&f.locals, a).ok();
        if alts.iter().any(|a| a.root() != alts[0].root() || ty(a).is_none() || ty(a) != ty(&alts[0])) {
            return fail(self, "the alts of a `Pick` of different roots or types");
        }
        if !alts.iter().all(steady_indices) {
            return fail(self, "an index of an alt of a `Pick` neither steady nor a local");
        }
        if self.picked.is_empty() {
            self.picked = vec![false; f.locals.len()];
        }
        self.picked[c.0 as usize] = true;
        Ok(())
    }

    /// Of child `c` of `of` (past its children, `None`), no root it writes
    /// is the choice of a `Pick` walked.
    pub(super) fn pick_writes(&self, of: Of<'_>, c: Option<&Child<'_>>) -> R<()> {
        if self.picked.is_empty() {
            return Ok(());
        }
        let mut written = false;
        wrote(&self.aliases, of, c, &mut |l| written |= self.picked.get(l.0 as usize) == Some(&true));
        match written {
            true => Err(self.err(Rule::V35, "the choice of a `Pick` written past it")),
            false => Ok(()),
        }
    }
}

/// Whether each index of the steps of `p` (not into a `Pick`, its own) is
/// steady or a local.
fn steady_indices(p: &Place) -> bool {
    match p {
        Place::Local(_) | Place::Pick { .. } => true,
        Place::Field(b, _) | Place::Payload(b, ..) => steady_indices(b),
        Place::Index(b, i, ..) => (steady(i) || matches!(i.kind, ExprKind::Local(_))) && steady_indices(b),
    }
}
