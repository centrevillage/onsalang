//! Taking the earlier children of a node out of its tree before a later one
//! (W8-03 C3a1b, memo 2.2): the earlier children still in the tree with a
//! fold of them ([`Pending`]), and how one is taken, by its role alone
//! ([`Walk::settle`]).

use std::collections::HashMap;
use std::ops::Range;

use onsa_diag::Span;

use super::{Mark, R, Rest, Term, Walk, internal};
use crate::ir::{CTy, Expr, ExprKind, Local, LocalId, LocalKind, Place, Stmt, StmtKind};
use crate::paths::{self, Path};
use crate::walk::Role;
use crate::writes::Seen;

/// An earlier child (B-M4): an expression, or the prefix of a step of a
/// place, named written through when true, at the span.
pub(crate) enum Slot<'e> {
    Expr(&'e mut Expr),
    Place(&'e mut Place, bool, Span),
}

/// What a child walked leaves to the earlier ones of its node: itself, or,
/// of a literal at a destination, its parts, each an earlier child of its
/// own; the literal has none (memo 2.2, q1).
pub(crate) enum Left<'e> {
    One(Slot<'e>),
    Parts(Pending<'e>),
}

/// An earlier child still in a tree.
pub(crate) struct Pend<'e> {
    x: Slot<'e>,
    role: Role,
    pub(super) rest: Rest,
    /// Counted with the other children, as a value a panic shows
    /// (`Eval::Observed`) is not: of (c) and E1 (memo 2.1).
    pub(super) counted: bool,
    /// A write of it was seen out of it once it was walked.
    wrote: bool,
    /// Its reads are of [`Pending::roots`].
    folded: bool,
}

impl Pend<'_> {
    /// Whether it leaves effects, an element made apart or a write seen
    /// out: a term but (b) may hold of it.
    pub(super) fn live(&self) -> bool {
        self.rest.eff || self.rest.own || self.wrote
    }

    /// Whether something is left of it, a read too.
    fn left(&self) -> bool {
        self.live() || !self.rest.reads.is_empty()
    }
}

/// The earlier children still in a tree, of each something left, and a
/// fold of them: how many leave effects, an element made apart and a write
/// seen out, how many are [`Pend::live`], and of their reads folded, how
/// many are of each root (`None` of a place not known). Where no term of [`Walk::before`] holds of the
/// fold, none holds of any of them (memo 5.1); a child taken leaves it, so
/// it stays a bound once children are taken.
#[derive(Default)]
pub(crate) struct Pending<'e> {
    pub(crate) list: Vec<Pend<'e>>,
    pub(super) eff: u32,
    pub(super) own: u32,
    wrote: u32,
    pub(super) live: u32,
    roots: HashMap<Option<LocalId>, u32>,
    /// `list[..folded]` have their reads in `roots`, which are folded only
    /// when a child writes, once.
    folded: usize,
    /// A child left its parts: of an assignment, its value is a literal at
    /// a destination as it is walked (`Walk::expr`), which (DST) reads.
    pub(super) literal: bool,
}

type Reads = [(Option<Path>, bool)];

impl<'e> Pending<'e> {
    /// What child `x` walked to `rest` leaves, of `role`, counted when
    /// `counted`, as earlier ones, unless nothing is left of them.
    pub(crate) fn push(&mut self, x: Left<'e>, (role, counted): (Role, bool), rest: Rest, seen: &Seen) {
        match x {
            Left::One(x) => self.add(Pend { wrote: rest.writes(seen), x, role, rest, counted, folded: false }),
            Left::Parts(parts) => parts.list.into_iter().for_each(|p| self.add(Pend { folded: false, ..p })),
        }
    }

    fn add(&mut self, p: Pend<'e>) {
        if p.left() {
            (self.eff, self.own) = (self.eff + u32::from(p.rest.eff), self.own + u32::from(p.rest.own));
            (self.wrote, self.live) = (self.wrote + u32::from(p.wrote), self.live + u32::from(p.live()));
            self.list.push(p);
        }
    }

    /// What is left of the earlier children that are expressions, the parts
    /// of a literal: their ranges of reads.
    pub(super) fn parts(&self) -> impl Iterator<Item = Range<usize>> + '_ {
        self.list.iter().filter(|p| matches!(p.x, Slot::Expr(_))).map(|p| p.rest.reads.clone())
    }

    /// The fold as one child: what is left of it, and whether it wrote.
    pub(super) fn fold(&self) -> (Rest, bool) {
        (Rest { eff: self.eff > 0, own: self.own > 0, ..Rest::default() }, self.wrote > 0)
    }

    /// Whether a read of them may be of a place one of `writes` writes, by
    /// its root (M2), those not yet folded folded first.
    pub(super) fn may_read<'w>(&mut self, reads: &Reads, mut writes: impl Iterator<Item = &'w Option<Path>>) -> bool {
        for p in &mut self.list[self.folded..] {
            p.folded = true;
            count(&mut self.roots, &reads[p.rest.reads.clone()], true);
        }
        self.folded = self.list.len();
        let unknown = self.roots.contains_key(&None);
        writes.any(|w| match w {
            Some(w) => unknown || self.roots.contains_key(&Some(w.root)),
            None => !self.roots.is_empty(),
        })
    }

    /// Child `j` taken: it leaves the fold, its reads let go but those of
    /// `keep` (in `reads`), which it reads still.
    fn forget(&mut self, j: usize, keep: Range<usize>, reads: &mut Reads) {
        let p = &mut self.list[j];
        self.live -= u32::from(p.live());
        let rest = std::mem::take(&mut p.rest);
        (self.eff, self.own) = (self.eff - u32::from(rest.eff), self.own - u32::from(rest.own));
        self.wrote -= u32::from(std::mem::take(&mut p.wrote));
        if p.folded {
            count(&mut self.roots, &reads[rest.reads.clone()], false);
        }
        rest.reads.filter(|k| !keep.contains(k)).for_each(|k| reads[k].1 = false);
        if p.folded {
            count(&mut self.roots, &reads[keep.clone()], true);
        }
        p.rest.reads = keep;
    }
}

/// The reads of `reads` not let go counted in `roots`, by root, added or not.
fn count(roots: &mut HashMap<Option<LocalId>, u32>, reads: &Reads, add: bool) {
    for (r, _) in reads.iter().filter(|r| r.1) {
        let key = r.as_ref().map(|p| p.root);
        let n = roots.entry(key).or_default();
        *n = if add { *n + 1 } else { *n - 1 };
        if *n == 0 {
            roots.remove(&key);
        }
    }
}

impl Walk<'_> {
    /// The earlier children `taken` of `pending` (by [`Walk::before`], from
    /// the last) taken before the child walked since `m`, in their order,
    /// in one splice before what it put out (an outer node takes before an
    /// inner one so, at the mark of its child), each a statement counted as
    /// those put out (B-M1). By its role (memo 2.2): a place an `inout`
    /// writes through (B-L8) named `Alias { write: true }`, a base named; a
    /// place of an aggregate read named, unless what the child put out
    /// writes it or it is a name made already, then copied; any other value
    /// to a `let`; the prefix of a step named, written through as its place.
    /// Its reads are let go, but a name of a value reads its place still:
    /// when a later child writes that, (b) takes it again, to a copy. Of an
    /// `inout` of no place, a view goes to a `let` (`alias::with_views`
    /// resolves it) that reads nothing: it is a reference of a place and
    /// bounds fixed, what it views read in the callee after every argument
    /// (§3.5), and a later child writes that in no source (E0702).
    pub(crate) fn settle(&mut self, pending: &mut Pending<'_>, taken: &[(usize, Term)], m: Mark) -> R<()> {
        if taken.is_empty() {
            return Ok(());
        }
        let mut stmts = Vec::with_capacity(taken.len());
        for &(j, _) in taken.iter().rev() {
            let p = &mut pending.list[j];
            let (s, keep) = match &mut p.x {
                Slot::Place(b, write, at) => (self.name(b, *write, *at)?, 0..0),
                Slot::Expr(x) => {
                    // `Walk::node` reads first the place a child is.
                    let at = p.rest.reads.start..p.rest.reads.end.min(p.rest.reads.start + 1);
                    let named = matches!(x.kind, ExprKind::Local(l) if self.made(l));
                    match (x.as_place(), p.role) {
                        (Some(place), Role::Inout | Role::Base) => (self.alias(x, place, p.role == Role::Inout), 0..0),
                        (None, Role::Inout) if self.m.facts(x.ty).views => (self.hold(x), 0..0),
                        (None, Role::Inout) => return internal(x.span, "an `inout` of no place nor view taken"),
                        (Some(place), Role::Read | Role::Dest)
                            if self.m.tys.is_aggregate(x.ty) && !named && !self.writes_since(m, at.clone()) =>
                        {
                            (self.alias(x, place, false), at)
                        }
                        _ => (self.hold(x), 0..0),
                    }
                }
            };
            self.record(&s, &p.rest);
            pending.forget(j, keep, &mut self.reads);
            stmts.push(s);
        }
        self.out.splice(m.out..m.out, stmts);
        // Those after the first taken but not taken are as they were.
        let mut after = pending.list.split_off(taken[taken.len() - 1].0);
        after.retain(Pend::left);
        pending.list.append(&mut after);
        pending.folded = pending.list.partition_point(|p| p.folded);
        Ok(())
    }

    /// Whether what was put out since `m` writes the place read at `at` of
    /// `Walk::reads` (one of none, if any).
    fn writes_since(&self, m: Mark, at: Range<usize>) -> bool {
        let read = at.map(|k| &self.reads[k].0).next();
        let mut writes = self.seen.seen_out(m.seen, self.seen.written());
        writes.any(|w| read.is_none_or(|r| paths::meets(w.as_ref(), r.as_ref())))
    }

    /// The statement that names place `x` (`p`) by a new `__r`, written
    /// through when `write`, `x` replaced by it.
    fn alias(&mut self, x: &mut Expr, p: Place, write: bool) -> Stmt {
        let (l, s) = self.named(x.ty, p, write, x.span);
        x.kind = ExprKind::Local(l);
        s
    }

    /// A new `__r` of `ty`, written through when `write`, and the statement
    /// at `at` that names place `p` by it.
    pub(super) fn named(&mut self, ty: CTy, p: Place, write: bool, at: Span) -> (LocalId, Stmt) {
        let l = self.local(Local { name: "__r".into(), ty, kind: LocalKind::Alias { write } });
        (l, Stmt { span: at, kind: StmtKind::Alias(l, p) })
    }
}
