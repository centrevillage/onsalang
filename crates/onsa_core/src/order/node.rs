//! What is left of a child once it is walked ([`Rest`]) and where the walk
//! was when it began ([`Mark`]: what it put out is after it), the walk of
//! the children of a node or a statement in order ([`Walk::kids`]), and the
//! one rule of whether an earlier child is taken before a later one
//! ([`Walk::before`], memo 2.1; how, `take.rs`).

use std::ops::Range;

use super::{Pending, R, Stop, Term, Walk};
use crate::effects::{self, Own};
use crate::ir::Expr;
use crate::paths;
use crate::walk::{ChildMut, Eval, Of, Role, Shape, Stand, expr_children, expr_children_mut, made_apart, shape, stand};
use crate::writes::{Seen, SeenMark};

/// What is left of a child in the tree once it is walked. An earlier child
/// still in the tree is its `Rest` with the child (`take.rs`); C3a2 keeps
/// the prefix of a place too (B-M4).
#[derive(Debug, Default)]
pub(crate) struct Rest {
    /// A node of effects is left: one `effects::own` does not call `Pure`,
    /// a form that acts.
    pub(crate) eff: bool,
    /// An element made apart is left (D2: of a literal at a destination, a
    /// call of an aggregate), which C evaluates before the tree.
    pub(crate) own: bool,
    /// What is left reads the places of this range of `Walk::reads`.
    pub(crate) reads: Range<usize>,
    /// What it wrote itself in `Walk::seen`, from the mark to the end, seen
    /// once its node is walked (as the verifier's `expr_end`): of a call,
    /// what its `inout` arguments write; of a form, what its arms do.
    pub(crate) seen: (SeenMark, usize),
}

impl Rest {
    /// Whether a place it wrote itself is seen out of it: what (w) reads.
    pub(super) fn writes(&self, seen: &Seen) -> bool {
        seen.outside(self.seen.0, self.seen.1)
    }
}

/// Where the walk was when a child began.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Mark {
    pub(super) out: usize,
    events: u32,
    pub(super) seen: SeenMark,
    pub(super) reads: usize,
}

/// What the head of a node tells the walk of its children.
#[derive(Debug, Default)]
pub(crate) struct Head {
    /// A literal at a destination: an element made apart is `own` (D2).
    literal: bool,
    /// A place (`paths::outermost`): a child of `Role::Base` is its base.
    place: bool,
    /// The first children an `inout` argument writes through (`written_kids`).
    thru: usize,
    /// It is itself a node of effects (E1).
    own: bool,
}

impl Walk<'_> {
    /// Node `x`, no block, as in [`Walk::expr`]. At its head, on a shared
    /// borrow before its children change: how each stands, what it writes,
    /// and its place read when it is an outermost one.
    pub(super) fn node(&mut self, x: &mut Expr, role: Role, dest: bool, base: bool) -> R<Rest> {
        let (m, f, tys) = (self.m, self.f, &self.m.tys);
        let own = effects::own(x, tys);
        let (path, place) = paths::outermost(&self.alias, x, base);
        let start = self.reads.len();
        if let Some(p) = path {
            self.reads.push((crate::writes::known(Some(f), m, p), true));
        }
        let mut writes = Vec::new();
        if own == Own::Writes
            && !m.writes.call(x, &self.alias, &mut |_, p| writes.push(crate::writes::known(Some(f), m, p)))
        {
            writes.push(None);
        }
        let mut stands = Vec::new();
        expr_children(x, &mut |c| stands.push(stand(Of::Expr(x), &c, dest, tys)));
        let thru = if role == Role::Inout { crate::walk::written_kids(x) } else { 0 };
        let form = effects::form(x);
        let head = Head { literal: dest && shape(x) == Shape::Literal, place, thru, own: own != Own::Pure && !form };
        let mut kids = Vec::new();
        expr_children_mut(x, &mut |c| kids.push(c));
        let mut rest = self.kids(kids, &stands, head)?;
        if !writes.is_empty() && !self.dead {
            let at = self.seen.mark();
            writes.into_iter().for_each(|w| self.seen.write(w));
            rest.seen = (at, self.seen.written());
        }
        Ok(Rest { reads: start..self.reads.len(), ..rest })
    }

    /// The children `kids` of a node or a statement, standing `stands`, in
    /// order: an expression at a root or at a position of the tree, a block
    /// as one that opens, a place (of no index) passed; before each, the
    /// earlier children [`Walk::before`] takes are taken (`Walk::settle`).
    /// What is left of them; of a form, its arms that act are an effect of
    /// it, as the effects left of its condition or its scrutinee are (B-M1).
    pub(super) fn kids<'e>(&mut self, kids: Vec<ChildMut<'e>>, stands: &[(Stand, bool)], head: Head) -> R<Rest> {
        let (start, mut pending, mut arms) = (self.reads.len(), Pending::<'e>::default(), None::<Mark>);
        for (k, (c, &(stand, dest))) in kids.into_iter().zip(stands).enumerate() {
            if self.dead {
                break;
            }
            // A base by the role of its node, before an `inout` writes through it (as `paths::reads`).
            let (x, eval, base, role) = match c {
                ChildMut::Expr(x, eval, role) => {
                    (x, eval, head.place && role == Role::Base, if k < head.thru { Role::Inout } else { role })
                }
                ChildMut::Block(b, ..) => {
                    arms.get_or_insert(self.mark());
                    self.block(b, Role::Read, dest)?;
                    continue;
                }
                ChildMut::Place(..) => continue,
            };
            let m = self.mark();
            let mut r = self.expr(&mut *x, role, dest, base, stand != Stand::Root)?;
            match eval {
                Eval::Conditional if self.out.len() > m.out => return Err(Stop::Logic),
                Eval::Loop if self.out.len() > m.out => return Err(Stop::Head),
                _ => {}
            }
            // Read once it is walked, a block flattened to one too (B-L1).
            if head.literal && made_apart(x, &self.m.tys) {
                r.own |= std::mem::take(&mut r.eff);
            }
            // A value a panic shows is not counted (memo 2.1).
            let counted = eval != Eval::Observed;
            let taken = self.before(&mut pending, m, &r, counted);
            self.settle(&mut pending, &taken, m)?;
            pending.push(x, (role, counted, dest), r, &self.seen);
        }
        // The effect of the node itself, after its children (E1).
        if head.own && !self.dead {
            let (m, only) = (self.mark(), Rest { eff: true, ..Rest::default() });
            let taken = self.before(&mut pending, m, &only, true);
            self.settle(&mut pending, &taken, m)?;
        }
        let eff = head.own || pending.eff > 0 || arms.is_some_and(|m| self.acts(m));
        let seen = arms.map_or_else(Default::default, |m| (m.seen, self.seen.written()));
        Ok(Rest { eff, own: pending.own > 0, reads: start..self.reads.len(), seen })
    }

    /// The earlier children of `pending` taken before child `r`, walked
    /// since `m`, from the last, each with the first term it meets (memo
    /// 2.1): (w) it writes and the child put statements out; (a) its effects
    /// or an element made apart are left and what the child put out acts;
    /// (a') its effects are left and the child is an element made apart;
    /// (b) it reads a place the child's statements write ([`Walk::overlaps`]);
    /// (c) its effects are left and so are the child's, both counted (of
    /// E1, the child is the node, `counted`). One taken whose effects or
    /// element made apart are left is evaluated before the child too, so
    /// the earlier ones meet (a) as if the child acted (the closure). The
    /// fold of `pending` first: where no term holds of it, none is looked at;
    /// where (b) holds of none, none past the last `Pend::live` one (M1).
    pub(crate) fn before(&self, pending: &mut Pending<'_>, m: Mark, r: &Rest, counted: bool) -> Vec<(usize, Term)> {
        let (put, mut acting, mut taken) = (self.out.len() > m.out, self.acts(m), Vec::new());
        let end = self.seen.written();
        let out = self.seen.outside(m.seen, end);
        let (any, wrote) = pending.fold();
        let reads = out && pending.may_read(&self.reads, self.seen.seen_out(m.seen, end));
        if term(put, acting, (&any, wrote), r, counted, || reads).is_none() {
            return taken;
        }
        let mut live = pending.live;
        for (j, p) in pending.list.iter().enumerate().rev() {
            if live == 0 && !reads {
                break;
            }
            live -= u32::from(p.live());
            let wrote = p.rest.writes(&self.seen);
            let count = counted && p.counted;
            let Some(t) = term(put, acting, (&p.rest, wrote), r, count, || self.overlaps(&p.rest, m)) else { continue };
            acting |= p.rest.eff || p.rest.own;
            taken.push((j, t));
        }
        taken
    }

    /// Whether what was put out since `m` acts: a node of effects left in
    /// a tree of it, a statement that loops or leaves, a place written seen
    /// out of it (C2's `acts`).
    pub(super) fn acts(&self, m: Mark) -> bool {
        self.events > m.events || self.seen.outside(m.seen, self.seen.written())
    }

    /// Whether `p` reads a place written since `m` and seen out of what was
    /// put out (`None`, of no known place, meets all).
    fn overlaps(&self, p: &Rest, m: Mark) -> bool {
        let reads = &self.reads[p.reads.clone()];
        !reads.is_empty()
            && self
                .seen
                .seen_out(m.seen, self.seen.written())
                .any(|w| reads.iter().any(|r| r.1 && paths::meets(r.0.as_ref(), w.as_ref())))
    }

    /// Where the walk is.
    pub(crate) fn mark(&self) -> Mark {
        Mark { out: self.out.len(), events: self.events, seen: self.seen.mark(), reads: self.reads.len() }
    }
}

/// The first term of [`Walk::before`] an earlier child leaving `p`, and a
/// write seen out of it when `wrote`, meets before child `r`: statements put
/// out when `put`, what acts when `acting`, both counted when `count`, and
/// `reads` whether it reads a place they write.
fn term(
    put: bool,
    acting: bool,
    (p, wrote): (&Rest, bool),
    r: &Rest,
    count: bool,
    reads: impl FnOnce() -> bool,
) -> Option<Term> {
    Some(if put && wrote {
        Term::Writes
    } else if acting && (p.eff || p.own) {
        Term::Acts
    } else if p.eff && r.own {
        Term::Apart
    } else if reads() {
        Term::Reads
    } else if count && p.eff && r.eff {
        Term::Count
    } else {
        return None;
    })
}
