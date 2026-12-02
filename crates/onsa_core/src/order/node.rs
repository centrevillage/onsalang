//! What is left of a child once it is walked ([`Rest`]) and where the walk
//! was when it began ([`Mark`]: what it put out is after it), the walk of
//! the children of a node or a statement in order ([`Walk::kids`]), the
//! right operand of a `Logic` at the root of an arm (R4) and the condition of
//! a `while` in a head (`cond.rs`), and the one rule of whether an earlier
//! child is taken before a later one ([`Walk::before`], memo 2.1; how, `take.rs`).

use std::ops::Range;

use onsa_diag::Span;

use super::cond::{Arm, Opened};
use super::index::Index;
use super::{Left, Pending, R, Slot, Term, Walk, internal};
use crate::effects::{self, Own};
use crate::ir::{Expr, ExprKind, Types};
use crate::paths::{self, Path};
use crate::walk::{
    Child, ChildMut, Eval, Of, Role, Scope, Shape, Stand, expr_children, expr_children_mut, made_apart, read_as_place,
    shape, stand,
};
use crate::writes::{Seen, SeenMark};

/// What is left of a child in the tree once it is walked. An earlier child
/// still in the tree is its `Rest` with the child (`take.rs`), the prefix
/// of a step of a place too (B-M4).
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
    /// Of them, the reads of the places it is, which its node read at its
    /// head (`paths::outermost`, C4b3: of a view, those it views, one by
    /// tail); none of a base, whose outer node reads them (B), and of a
    /// chain of a value of no view, as of a place of a `__t` made (P').
    pub(crate) place: Range<usize>,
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
    gone: usize,
}

/// What the head of a node, a statement or a step of a place tells the
/// walk of its children.
#[derive(Debug)]
pub(crate) struct Head {
    /// A literal at a destination: an element made apart is `own` (D2).
    pub(super) literal: bool,
    /// A link (`paths::outermost`): its first child is its base.
    pub(super) place: bool,
    /// The first children an `inout` argument writes through (`written_kids`).
    pub(super) thru: usize,
    /// It is itself a node of effects (E1).
    pub(super) own: bool,
    /// A prefix of a place is named written through when `write`, at `at`.
    pub(super) write: bool,
    pub(super) at: Span,
    /// An assignment to a place with an index (of one with none, the place
    /// has no statement, read or effect, so no term holds of it): its value
    /// is one tree across its elements (V-10), and
    /// a form left there reads what its arms read (memo 2.4).
    pub(super) assign: bool,
}

/// What the walk of the children of a node, a statement or a step of a
/// place tells its head ([`Walk::kids`]).
pub(super) struct Kids {
    /// What is left of them.
    pub(super) rest: Rest,
    /// A child left its parts: of an assignment, its value is a literal at
    /// a destination as it is walked (`Walk::expr`), which (DST) reads.
    pub(super) literal: bool,
    /// Of a `Logic`, its right operand walked at the root of an arm to make
    /// the `IfExpr` of (R4, `cond::logic`); of a `while`, its condition
    /// walked in a head to make the `while true` of (`cond::looped`).
    pub(super) opened: Option<Opened>,
}

impl Head {
    /// Of nothing but `at`.
    pub(super) fn at(at: Span) -> Head {
        Head { literal: false, place: false, thru: 0, own: false, write: false, at, assign: false }
    }
}

impl Walk<'_> {
    /// Node `x`, no block, as in [`Walk::expr`]. At its head, on a shared
    /// borrow before its children change: how each stands, what it writes,
    /// and its place read when it is an outermost one. What is left of it,
    /// and of its children; of a `Logic`, the arm its right operand makes
    /// an `IfExpr` of, which the caller does (its children are borrowed).
    pub(crate) fn node<'e>(
        &mut self,
        x: &'e mut Expr,
        role: Role,
        dest: bool,
        base: bool,
    ) -> R<(Rest, Pending<'e>, Option<Arm>)> {
        let (m, tys) = (self.m, &self.m.tys);
        let own = effects::own(x, tys);
        let (start, reads, known) = (self.reads.len(), &mut self.reads, &self.known);
        let views = |t| m.facts(t).views;
        let place = paths::outermost(&self.alias, x, base, &views, &mut |p| {
            reads.push((p.and_then(|p| known.path(p)), true));
        });
        let read = start..self.reads.len();
        // A `Move` and a `Dup` read their place whole (as `paths::reads`);
        // a `Move` leaves its root gone once its place is walked (`Walk::gone`).
        let taken = match &x.kind {
            ExprKind::Move(p) => Some((Path::of_place(&self.alias, p), true)),
            ExprKind::Dup(p) => Some((Path::of_place(&self.alias, p), false)),
            _ => None,
        };
        if let Some((p, _)) = &taken {
            self.reads.push((self.known(p.clone()), true));
        }
        let mut writes = Vec::new();
        if own == Own::Writes && !m.writes.call(x, &self.alias, &mut |_, p| writes.push(self.known.path(p))) {
            writes.push(None);
        }
        let mut stands = Vec::new();
        expr_children(x, &mut |c| stands.push(standing(Of::Expr(x), &c, dest, tys)));
        let thru = if role == Role::Inout { crate::walk::written_kids(x) } else { 0 };
        let form = effects::form(x);
        let literal = dest && shape(x) == Shape::Literal;
        let head = Head { literal, place, thru, own: own != Own::Pure && !form, ..Head::at(x.span) };
        let (mut kids, mut pending, at) = (Vec::new(), Pending::default(), x.span);
        expr_children_mut(x, &mut |c| kids.push(c));
        let Kids { mut rest, opened, .. } = self.kids(kids, &stands, head, &mut pending)?;
        let arm = match opened {
            Some(Opened::Right(arm)) => Some(arm),
            // Never reached (`Opened`): a condition of a `while` is of a statement.
            Some(Opened::Head(..)) => return internal(at, "the head of a `while` at an expression"),
            None => None,
        };
        if !writes.is_empty() && !self.dead {
            let at = self.seen.mark();
            writes.into_iter().for_each(|w| self.seen.write(w));
            rest.seen = (at, self.seen.written());
        }
        if let Some((p, true)) = taken.filter(|_| !self.dead) {
            self.gone.push(self.known(Path { root: p.root, steps: Vec::new() }));
        }
        Ok((Rest { reads: start..self.reads.len(), place: read, ..rest }, pending, arm))
    }

    /// The children `kids` of a node, a statement or a step of a place,
    /// standing `stands`, in order: an expression at a root or at a position
    /// of the tree, a block as one that opens, a place; before each, the
    /// earlier children of `pending` [`Walk::before`] takes are taken
    /// (`Walk::settle`). The right operand of a `Logic` is walked at the
    /// root of an arm (R4): where the arm put statements out, or its root is
    /// a form or a node that writes, it is an arm as those of a form (no
    /// earlier child taken before it), else the operand as it was, in the
    /// tree. The condition of a `while` is walked at a position of the tree,
    /// in a head of its own through the same mouth (`cond.rs`). What is left
    /// of them; of a form, its arms that act are an effect of it, as the
    /// effects left of its condition or its scrutinee are (B-M1). A block not flattened is an internal error.
    pub(super) fn kids<'e>(
        &mut self,
        kids: Vec<ChildMut<'e>>,
        stands: &[(Stand, bool, bool)],
        head: Head,
        pending: &mut Pending<'e>,
    ) -> R<Kids> {
        let (start, mut arms, mut opened, mut literal) = (self.reads.len(), None::<Mark>, None, false);
        for (k, (c, &(stand, dest, place))) in kids.into_iter().zip(stands).enumerate() {
            if self.dead {
                break;
            }
            let (m, value) = (self.mark(), head.assign && k == 0);
            let (mut r, left, role, counted) = match c {
                // The base of a link, before an `inout` writes through it (as `paths::reads`).
                ChildMut::Expr(x, eval, role) => {
                    let base = head.place && paths::is_base(k, &Child::Expr(x, eval, role));
                    let role = if k < head.thru { Role::Inout } else { role };
                    if value {
                        self.recount(x);
                    }
                    // A right operand at the root of an arm, a condition of a `while` in a head (`cond.rs`).
                    let open = self.open(eval);
                    let tree = stand != Stand::Root && eval != Eval::Conditional;
                    // Under a value a panic shows nothing is taken out (`Walk::observed`).
                    let observed = u32::from(eval == Eval::Observed);
                    self.observed += observed;
                    let (mut r, left) = self.expr(x, (role, place), dest, base, tree)?;
                    self.observed -= observed;
                    if let Some(open) = open {
                        let root = matches!(&left, Left::One(Slot::Expr(x)) if effects::rooted(x, &self.m.tys));
                        if let Some(o) = self.shut(open, &r, m, root) {
                            // The body of a head that leaves is not walked (`cond::looped`); no
                            // source makes one (E0503), so no case sees it (W8-03 C4d).
                            let leaves = matches!(&o, Opened::Head(Arm { dead: true, .. }));
                            (opened, _) = (Some(o), arms.get_or_insert(m));
                            if leaves {
                                break;
                            }
                            continue;
                        }
                    }
                    // Read once it is walked, a block flattened to one too (B-L1).
                    if let Left::One(Slot::Expr(x)) = &left
                        && head.literal
                        && made_apart(x, &self.m.tys)
                    {
                        r.own |= std::mem::take(&mut r.eff);
                    }
                    // A value a panic shows is not counted (memo 2.1).
                    (r, left, role, eval != Eval::Observed)
                }
                ChildMut::Block(_, Scope::Inline, _) => return internal(head.at, "a block not flattened at a child"),
                ChildMut::Block(b, _, eval) => {
                    arms.get_or_insert(self.mark());
                    // The body of a loop, of the heads open in it (`Walk::jump`).
                    let body = eval == Eval::Loop;
                    self.heads.extend(body.then_some(0));
                    self.block(b, Role::Read, dest)?;
                    if body {
                        self.heads.pop();
                    }
                    continue;
                }
                ChildMut::Place(p, use_) => {
                    let r = self.place(&mut *p, use_, head.write, head.at)?;
                    (r, Left::One(Slot::Place(p, head.write, head.at)), Role::Base, true)
                }
            };
            let mut left = left;
            if value {
                r.reads.start = r.reads.start.min(m.reads);
                saturate(&mut left);
            }
            literal |= matches!(left, Left::Parts(_));
            self.take(pending, m, &r, counted)?;
            pending.push(left, (role, counted), r, &self.seen);
        }
        // The effect of the node itself, after its children (E1).
        if head.own && !self.dead {
            let (m, only) = (self.mark(), Rest { eff: true, ..Rest::default() });
            self.take(pending, m, &only, true)?;
        }
        let eff = head.own || pending.eff > 0 || arms.is_some_and(|m| self.acts(m));
        let seen = arms.map_or_else(Default::default, |m| (m.seen, self.seen.written()));
        let rest = Rest { eff, own: pending.own > 0, reads: start..self.reads.len(), place: 0..0, seen };
        Ok(Kids { rest, literal, opened })
    }

    /// The earlier children of `pending` taken before child `r`, walked
    /// since `m`, from the last, each with the first term it meets (memo
    /// 2.1): (w) it writes and the child put statements out; (a) its effects
    /// or an element made apart are left and what the child put out acts;
    /// (a') its effects are left and the child is an element made apart;
    /// (b) it reads a place the child's statements write ([`Pending::met`]),
    /// or the root of a place a `Move` of the child took (`Walk::gone`);
    /// (b') it wrote a place, seen out of it, that the child reads still;
    /// (c) its effects are left and so are the child's, both counted (of
    /// E1, the child is the node, `counted`). One taken whose effects or
    /// element made apart are left is evaluated before the child too, so
    /// the earlier ones meet (a) as if the child acted (the closure). The
    /// fold of `pending` first: where no term holds of it, none is looked
    /// at. Of (b), the children whose reads the writes meet are found by
    /// place ([`Pending::met`]); only those and the `Pend::live` ones are
    /// looked at, as no term holds of any other (memo 2.2). The reads met
    /// are taken out of `pending`, so what it gives is to be given to
    /// [`Walk::settle`] with `pending`, as [`Walk::take`] does (apart, a test
    /// alone): each child taken with its term, and whether a read met is its place.
    pub(crate) fn before(
        &self,
        pending: &mut Pending<'_>,
        m: Mark,
        r: &Rest,
        counted: bool,
    ) -> Vec<(usize, Term, bool)> {
        let (put, mut acting, mut taken) = (self.out.len() > m.out, self.acts(m), Vec::new());
        let end = self.seen.written();
        // Of (b), a root a `Move` took since `m` is written too (`Walk::gone`).
        let gone =
            || self.gone[m.gone..].iter().filter(|g| g.as_ref().is_none_or(|g| !self.seen.since(m.seen, g.root)));
        let out = self.seen.outside(m.seen, end) || gone().next().is_some();
        let (any, wrote) = pending.fold();
        let met =
            if out { pending.met(&self.reads, self.seen.seen_out(m.seen, end).chain(gone())) } else { Vec::new() };
        let (reads, read) = (!met.is_empty(), || !r.reads.is_empty());
        if term(put, acting, (&any, wrote), r, counted, (|| reads, read)).is_none() {
            return taken;
        }
        let (mut live, mut met) = (pending.live.iter().rev().copied().peekable(), met.into_iter().peekable());
        while let Some(j) = live.peek().copied().max(met.peek().map(|h| h.0)) {
            let (_, hit) = (live.next_if_eq(&j), met.next_if(|h| h.0 == j));
            let p = &pending.list[j as usize];
            let wrote = p.rest.writes(&self.seen);
            let count = counted && p.counted;
            let read = || self.meets([r.reads.clone()].into_iter(), self.seen.seen_out(p.rest.seen.0, p.rest.seen.1));
            let Some(t) = term(put, acting, (&p.rest, wrote), r, count, (|| hit.is_some(), read)) else { continue };
            acting |= p.rest.eff || p.rest.own;
            taken.push((j as usize, t, hit.is_some_and(|h| h.1)));
        }
        taken
    }

    /// The earlier children of `pending` taken before child `r`, walked
    /// since `m` ([`Walk::before`], then [`Walk::settle`]): the one way the
    /// walk takes them.
    fn take(&mut self, pending: &mut Pending<'_>, m: Mark, r: &Rest, counted: bool) -> R<()> {
        if self.observed > 0 {
            return Ok(());
        }
        let taken = self.before(pending, m, r, counted);
        self.settle(pending, &taken, m)
    }

    /// Whether what was put out since `m` acts: a node of effects left in
    /// a tree of it, a statement that loops or leaves, a place written seen
    /// out of it (C2's `acts`).
    pub(super) fn acts(&self, m: Mark) -> bool {
        self.events > m.events || self.seen.outside(m.seen, self.seen.written())
    }

    /// Whether a read of the ranges `reads` (of `Walk::reads`) not let go
    /// may be of a place of `writes` (`paths::meets`: `None`, of no known
    /// place, meets all), by a tree of `writes` each read is looked up in
    /// (the relation is the same both ways), in a time of both, not of their
    /// product: of (b'), many reads of a child after one of many writes.
    pub(super) fn meets<'w>(
        &self,
        reads: impl Iterator<Item = Range<usize>>,
        writes: impl Iterator<Item = &'w Option<Path>>,
    ) -> bool {
        let mut tree = Index::default();
        writes.for_each(|w| tree.insert(w.as_ref(), (0, 0)));
        let mut hit = Vec::new();
        reads.flat_map(|r| &self.reads[r]).filter(|r| r.1).any(|r| {
            tree.met(r.0.as_ref(), &mut hit);
            !hit.is_empty()
        })
    }

    /// Where the walk is.
    pub(crate) fn mark(&self) -> Mark {
        let (seen, reads, gone) = (self.seen.mark(), self.reads.len(), self.gone.len());
        Mark { out: self.out.len(), events: self.events, seen, reads, gone }
    }
}

/// How child `c` of `of` stands and whether its value goes where `of`'s
/// does ([`stand`]), and whether it is read as a place ([`read_as_place`], N6).
pub(super) fn standing(of: Of<'_>, c: &Child<'_>, dest: bool, tys: &Types) -> (Stand, bool, bool) {
    let (stand, dest) = stand(of, c, dest, tys);
    (stand, dest, read_as_place(of, c, tys))
}

/// Of the value of an assignment, which leaves `left`: one tree across its
/// elements (V-10, the saturation of C2), so (c) counts an element made apart
/// left in it (of a value left whole, none: a literal leaves its parts).
fn saturate(left: &mut Left<'_>) {
    if let Left::Parts(parts) = left {
        parts.list.iter_mut().for_each(|p| p.rest.eff |= p.rest.own);
    }
}

/// The first term of [`Walk::before`] an earlier child leaving `p`, and a
/// write seen out of it when `wrote`, meets before child `r`: statements put
/// out when `put`, what acts when `acting`, both counted when `count`;
/// `reads` whether it reads a place they write, `read` whether `r` reads
/// what it wrote.
fn term(
    put: bool,
    acting: bool,
    (p, wrote): (&Rest, bool),
    r: &Rest,
    count: bool,
    (reads, read): (impl FnOnce() -> bool, impl FnOnce() -> bool),
) -> Option<Term> {
    Some(if put && wrote {
        Term::Writes
    } else if acting && (p.eff || p.own) {
        Term::Acts
    } else if p.eff && r.own {
        Term::Apart
    } else if reads() {
        Term::Reads
    } else if wrote && read() {
        Term::Read
    } else if count && p.eff && r.eff {
        Term::Count
    } else {
        return None;
    })
}
