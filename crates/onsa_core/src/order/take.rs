//! Taking the earlier children of a node out of its tree before a later one
//! (W8-03 C3a1b, memo 2.2): the earlier children still in the tree with a
//! fold of them and their reads by place ([`Pending`]), and how one is
//! taken, by its role alone ([`Walk::settle`]).

use std::ops::Range;

use onsa_diag::Span;

use super::index::Index;
use super::{Mark, Part, R, Rest, Term, Walk, internal};
use crate::effects;
use crate::ir::{
    BinOp, Bounds, CTy, Expr, ExprKind, Lit, Local, LocalId, LocalKind, Overflow, Place, Stmt, StmtKind, TyKind, Types,
};
use crate::paths::Path;
use crate::walk::Role;
use crate::writes::Seen;

/// An index in the stack of detached children (B-M4): an expression, or the prefix of a step of a
/// place, named written through when true, at the span.
pub(crate) enum Slot {
    Expr(usize),
    Place(usize, bool, Span),
}

/// What a child walked leaves to the earlier ones of its node: itself, or,
/// of a literal at a destination, its parts, each an earlier child of its
/// own; the literal has none (memo 2.2, q1).
pub(crate) enum Left {
    One(Slot),
    Parts(Pending),
}

/// An earlier child still in a tree.
pub(crate) struct Pend {
    x: Slot,
    role: Role,
    pub(super) rest: Rest,
    /// Counted with the other children, as a value a panic shows
    /// (`Eval::Observed`) is not: of (c) and E1 (memo 2.1).
    pub(super) counted: bool,
    /// A write of it was seen out of it once it was walked.
    wrote: bool,
}

impl Pend {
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

/// The earlier children of a tree, of each something left when it was
/// put, and a fold of them: how many leave effects, an element made apart
/// and a write seen out. Where no term of [`Walk::before`] holds of the
/// fold, none holds of any of them (memo 5.1); a child taken leaves it, so
/// it stays a bound once children are taken. A child taken stays where it
/// is, of what it keeps (memo 2.1, 3: their numbers never move); those
/// [`Pend::live`] are listed, and the reads of `list[..indexed]`, put in
/// [`Index`] once a child writes (memo 2.1, 5), are taken out by the
/// writes they meet.
#[derive(Default)]
pub(crate) struct Pending {
    pub(crate) list: Vec<Pend>,
    pub(super) eff: u32,
    pub(super) own: u32,
    wrote: u32,
    /// The children `Pend::live`, in order (of one taken, until `Walk::settle` ends).
    pub(super) live: Vec<u32>,
    index: Option<Box<Index>>,
    indexed: usize,
}

type Reads = [(Option<Path>, bool)];

impl Pending {
    /// What child `x` walked to `rest` leaves, of `role`, counted when
    /// `counted`, as earlier ones, unless nothing is left of them.
    pub(crate) fn push(&mut self, x: Left, (role, counted): (Role, bool), rest: Rest, seen: &Seen) {
        match x {
            Left::One(x) => self.add(Pend { wrote: rest.writes(seen), x, role, rest, counted }),
            Left::Parts(parts) => parts.list.into_iter().for_each(|p| self.add(p)),
        }
    }

    fn add(&mut self, p: Pend) {
        if p.left() {
            (self.eff, self.own) = (self.eff + u32::from(p.rest.eff), self.own + u32::from(p.rest.own));
            self.wrote += u32::from(p.wrote);
            if p.live() {
                self.live.push(self.list.len() as u32);
            }
            self.list.push(p);
        }
    }

    /// The fold as one child: what is left of it, and whether it wrote.
    pub(super) fn fold(&self) -> (Rest, bool) {
        (Rest { eff: self.eff > 0, own: self.own > 0, ..Rest::default() }, self.wrote > 0)
    }

    /// The children of which a read not let go (of `reads`) may be of a
    /// place one of `writes` writes, from the last, each once, with whether
    /// one of the reads met is of its place (`Rest::place`). Those not yet indexed are
    /// first; the reads met are taken out of the index, so each child of
    /// them is to be taken: [`Walk::before`] takes them, and `Walk::settle`
    /// lets go of their reads. One taken, or let go, may be met still, and
    /// is passed over: of a child, a read left out of its range by
    /// [`Pending::forget`] is one let go (its flag false).
    pub(super) fn met<'w>(
        &mut self,
        reads: &Reads,
        writes: impl Iterator<Item = &'w Option<Path>>,
    ) -> Vec<(u32, bool)> {
        if self.list.is_empty() {
            return Vec::new();
        }
        let index = self.index.get_or_insert_with(Box::default);
        for (j, p) in self.list.iter().enumerate().skip(self.indexed) {
            for k in p.rest.reads.clone().filter(|&k| reads[k].1) {
                index.insert(reads[k].0.as_ref(), (j as u32, k as u32));
            }
        }
        self.indexed = self.list.len();
        let mut hits = Vec::new();
        writes.for_each(|w| index.met(w.as_ref(), &mut hits));
        let mut met = Vec::new();
        for (j, k) in hits {
            let (p, k) = (&self.list[j as usize], k as usize);
            if reads[k].1 {
                met.push((j, p.rest.place.contains(&k)));
            }
        }
        met.sort_unstable_by(|a, b| b.cmp(a));
        // Of one child met by several reads, whether any is its place.
        met.dedup_by(|b, a| {
            let same = a.0 == b.0;
            a.1 |= same && b.1;
            same
        });
        met
    }

    /// Child `j` taken: it leaves the fold, its reads let go but those of
    /// `keep` (in `reads`), which it reads still, and which stay in the
    /// index, met by no write of what it is taken before. Its place is let
    /// go: a name taken again is copied whatever it meets (`Walk::settle`).
    fn forget(&mut self, j: usize, keep: Range<usize>, reads: &mut Reads) {
        let p = &mut self.list[j];
        let rest = std::mem::take(&mut p.rest);
        (self.eff, self.own) = (self.eff - u32::from(rest.eff), self.own - u32::from(rest.own));
        self.wrote -= u32::from(std::mem::take(&mut p.wrote));
        rest.reads.filter(|k| !keep.contains(k)).for_each(|k| reads[k].1 = false);
        p.rest.reads = keep;
    }
}

impl Walk<'_> {
    /// The earlier children `taken` of `pending` (by [`Walk::before`], from
    /// the last, of `pending` as it left it) taken before the child walked since `m`, in their order,
    /// in one splice before what it put out (an outer node takes before an
    /// inner one so, at the mark of its child), each a statement counted as
    /// those put out (B-M1). By its role (memo 2.2): a place an `inout`
    /// writes through (B-L8) named `Alias { write: true }`, a base named; a
    /// place of an aggregate read named, unless what the child put out
    /// writes it (its place met, of `taken`, [`Pending::met`]) or it is a
    /// name made already, then copied. An aggregate on a constant needs
    /// only its indices named and checked ([`constant_indices`]).
    /// Any other value goes to a `let`; the
    /// prefix of a step named, written through as its place. A place read
    /// holds the reads of its place (`Rest::place`), a view's of those it
    /// views (C4b3), but of a chain of a value of no view: of a `__t` made,
    /// which only its `Let` writes (P'), so it is named. A base holds none,
    /// its outer node does (B), so it is named. The base of a slice, its
    /// first argument, holds none either, but is of `Role::Read`, and may
    /// act and read its index (`chans[i].slice(…)`): a view, no aggregate,
    /// it goes to a `let`, never named of no read kept.
    /// Its reads are let go, but a name of a value reads its place still:
    /// when a later child writes that, (b) takes it again, to a copy. Of an
    /// `inout` of no place, a view goes to a `let` (`alias::with_views`
    /// resolves it) that reads nothing: it is a reference of a place and
    /// bounds fixed, what it views read in the callee after every argument
    /// (§3.5), and a later child writes that in no source (E0702).
    pub(crate) fn settle(
        &mut self,
        parts: &mut [Part],
        pending: &mut Pending,
        taken: &[(usize, Term, bool)],
        m: Mark,
    ) -> R<()> {
        if taken.is_empty() {
            return Ok(());
        }
        let mut stmts = Vec::with_capacity(taken.len());
        for &(j, _, since) in taken.iter().rev() {
            let p = &mut pending.list[j];
            let (s, keep) = match &mut p.x {
                Slot::Place(b, write, at) => (self.name(parts[*b].place(), *write, *at)?, 0..0),
                Slot::Expr(i) => {
                    let x = parts[*i].expr();
                    let named = matches!(x.kind, ExprKind::Local(l) if self.made(l));
                    match (x.as_place(), p.role) {
                        (Some(place), Role::Inout | Role::Base) => (self.alias(x, place, p.role == Role::Inout), 0..0),
                        (None, Role::Inout) if self.m.facts(x.ty).views => (self.hold(x, p.role), 0..0),
                        (None, Role::Inout) => return internal(x.span, "an `inout` of no place nor view taken"),
                        (None, _) if x.const_aggregate(&self.m.tys) => {
                            let start = stmts.len();
                            constant_indices(x, &self.m.tys, &mut stmts, &mut |i| self.hold(i, Role::Read));
                            for s in &stmts[start..] {
                                self.record(s, &p.rest);
                            }
                            pending.forget(j, 0..0, &mut self.reads);
                            continue;
                        }
                        (Some(place), Role::Read | Role::Dest) if self.m.tys.is_aggregate(x.ty) && !named && !since => {
                            (self.alias(x, place, false), p.rest.place.clone())
                        }
                        _ => (self.hold(x, p.role), 0..0),
                    }
                }
            };
            self.record(&s, &p.rest);
            pending.forget(j, keep, &mut self.reads);
            stmts.push(s);
        }
        self.out.splice(m.out..m.out, stmts);
        let Pending { list, live, .. } = pending;
        live.retain(|&j| list[j as usize].live());
        Ok(())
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
        let l = self.local(Local { kind: LocalKind::Alias { write }, ..Local::value("__r", ty) });
        (l, Stmt { span: at, kind: StmtKind::Alias(l, p) })
    }
}

/// Settle a constant chain without copying its rows (R-566). Only
/// indices can act or change. After the check, reducing the index
/// modulo the length leaves it unchanged and proves it in range
/// (V-25). The later read must be pure even next to a call (V-10).
pub(crate) fn constant_indices(
    x: &mut Expr,
    tys: &Types,
    stmts: &mut Vec<Stmt>,
    hold: &mut impl FnMut(&mut Expr) -> Stmt,
) {
    let Some(base) = crate::paths::base_mut(x) else { return };
    constant_indices(base, tys, stmts, hold);
    let ExprKind::Index { base, index, bounds } = &mut x.kind else { return };
    if !effects::steady(index) {
        stmts.push(hold(index));
    }
    if *bounds == Bounds::Known {
        return;
    }
    let TyKind::Array(_, n @ 1..) = *tys.kind(base.ty) else {
        // No index of an empty table can succeed.
        stmts.push(hold(x));
        return;
    };
    stmts.push(Stmt { span: x.span, kind: StmtKind::Expr(x.clone()) });
    let ExprKind::Index { index, bounds, .. } = &mut x.kind else { return };
    // A mask needs no remainder helper (or its stack frame).
    let (op, k) = if n.is_power_of_two() { (BinOp::BitAnd, n - 1) } else { (BinOp::Rem, n) };
    let rhs = Box::new(Expr::new(Types::U32, index.span, ExprKind::Lit(Lit::Int(i128::from(k)))));
    index.kind = ExprKind::Binary { op, overflow: Overflow::Checked, lhs: index.clone(), rhs };
    stmts.push(hold(index));
    *bounds = Bounds::Known;
}
