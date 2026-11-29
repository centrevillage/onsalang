//! Taking the earlier children of a node out of its tree before a later one
//! (W8-03 C3a1b, memo 2.2): the earlier children still in the tree with a
//! fold of them ([`Pending`]), and how one is taken, by its role alone
//! ([`Walk::settle`]).

use std::collections::HashMap;

use super::{Mark, R, Rest, Stop, Term, Walk};
use crate::ir::{Expr, ExprKind, Local, LocalId, LocalKind, Place, Stmt, StmtKind};
use crate::paths::{self, Path};
use crate::walk::{Role, Shape, shape};
use crate::writes::Seen;

/// An earlier child still in a tree.
pub(crate) struct Pend<'e> {
    x: &'e mut Expr,
    role: Role,
    pub(super) rest: Rest,
    /// Counted with the other children, as a value a panic shows
    /// (`Eval::Observed`) is not: of (c) and E1 (memo 2.1).
    pub(super) counted: bool,
    /// Its value is stored where it goes: a literal there is taken by its
    /// elements (C3a2).
    dest: bool,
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
}

type Reads = [(Option<Path>, bool)];

impl<'e> Pending<'e> {
    /// Child `x` walked to `rest`, of `role`, counted when `counted`, its
    /// value stored where it goes when `dest`, as an earlier one, unless
    /// nothing is left of it.
    pub(crate) fn push(&mut self, x: &'e mut Expr, (role, counted, dest): (Role, bool, bool), rest: Rest, seen: &Seen) {
        let p = Pend { wrote: rest.writes(seen), x, role, rest, counted, dest, folded: false };
        if p.left() {
            (self.eff, self.own) = (self.eff + u32::from(p.rest.eff), self.own + u32::from(p.rest.own));
            (self.wrote, self.live) = (self.wrote + u32::from(p.wrote), self.live + u32::from(p.live()));
            self.list.push(p);
        }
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

    /// Child `j` taken: it leaves the fold, its reads let go but the one of
    /// `keep` (in `reads`), which it reads still.
    fn forget(&mut self, j: usize, keep: Option<usize>, reads: &mut Reads) {
        let p = &mut self.list[j];
        self.live -= u32::from(p.live());
        let rest = std::mem::take(&mut p.rest);
        (self.eff, self.own) = (self.eff - u32::from(rest.eff), self.own - u32::from(rest.own));
        self.wrote -= u32::from(std::mem::take(&mut p.wrote));
        if p.folded {
            count(&mut self.roots, &reads[rest.reads.clone()], false);
        }
        reads[rest.reads].iter_mut().for_each(|r| r.1 = false);
        if let Some(k) = keep {
            reads[k].1 = true;
            p.rest.reads = k..k + 1;
            if p.folded {
                count(&mut self.roots, &reads[k..k + 1], true);
            }
        }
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
    /// to a `let`. Its reads are let go, but a name of a value reads its
    /// place still: when a later child writes that, (b) takes it again, to
    /// a copy. A literal at a destination and an `inout` of no place stop
    /// (C3a2).
    pub(super) fn settle(&mut self, pending: &mut Pending<'_>, taken: &[(usize, Term)], m: Mark) -> R<()> {
        if taken.is_empty() {
            return Ok(());
        }
        let mut stmts = Vec::with_capacity(taken.len());
        for &(j, _) in taken.iter().rev() {
            let p = &mut pending.list[j];
            // `Walk::node` reads first the place a child is.
            let at = p.rest.reads.clone().next();
            let named = matches!(p.x.kind, ExprKind::Local(l) if self.made(l));
            let (s, keep) = match (p.x.as_place(), p.role) {
                _ if p.dest && shape(p.x) == Shape::Literal => return Err(Stop::Descend),
                (Some(place), Role::Inout | Role::Base) => (self.alias(p.x, place, p.role == Role::Inout), None),
                (None, Role::Inout) => return Err(Stop::View),
                (Some(place), Role::Read | Role::Dest)
                    if self.m.tys.is_aggregate(p.x.ty) && !named && !self.writes_since(m, at) =>
                {
                    (self.alias(p.x, place, false), at)
                }
                _ => (self.hold(p.x), None),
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
    fn writes_since(&self, m: Mark, at: Option<usize>) -> bool {
        let read = at.map(|k| &self.reads[k].0);
        let mut writes = self.seen.seen_out(m.seen, self.seen.written());
        writes.any(|w| read.is_none_or(|r| paths::meets(w.as_ref(), r.as_ref())))
    }

    /// The statement that names place `x` (`p`) by a new `__r`, written
    /// through when `write`, `x` replaced by it.
    fn alias(&mut self, x: &mut Expr, p: Place, write: bool) -> Stmt {
        let l = self.local(Local { name: "__r".into(), ty: x.ty, kind: LocalKind::Alias { write } });
        x.kind = ExprKind::Local(l);
        Stmt { span: x.span, kind: StmtKind::Alias(l, p) }
    }
}
