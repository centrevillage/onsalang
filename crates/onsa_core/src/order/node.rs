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
use super::{Finish, Left, Part, Pending, Position, R, Slot, Stack, Step, Term, Walk, internal};
use crate::effects::{self, Own};
use crate::ir::Types;
use crate::paths::{self, Path};
use crate::walk::{
    Child, Eval, Of, Role, Scope, Shape, Stand, built_apart, expr_children, made_apart, read_as_place, shape, stand,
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
}

impl Head {
    /// Of nothing but `at`.
    pub(super) fn at(at: Span) -> Head {
        Head { literal: false, place: false, thru: 0, own: false, write: false, at }
    }
}

impl Walk<'_> {
    /// Node `x`, no block, as in [`Walk::expr`]. At its head, on a shared
    /// borrow before its children change: how each stands, what it writes,
    /// and its place read when it is an outermost one. What is left of it,
    /// and of its children, are combined once the children are walked.
    pub(super) fn node(&mut self, stack: &mut Stack, pos: Position) {
        let Position { i, role, dest, base, tree, .. } = pos;
        let x = stack.parts[i].expr();
        let form = effects::form(x);
        let dest = dest || form && tree;
        let (m, tys) = (self.m, &self.m.tys);
        let own = effects::own(x, tys);
        let (start, reads, known) = (self.reads.len(), &mut self.reads, &self.known);
        let views = |t| m.facts(t).views;
        let place = paths::outermost(&self.alias, x, base, tys, &views, &mut |p| {
            reads.push((p.and_then(|p| known.path(p)), true));
        });
        let read = start..self.reads.len();
        // A `Move` and a `Dup` read their place whole (as `paths::reads`);
        // a `Move` leaves its root gone once its place is walked (`Walk::gone`).
        let taken = paths::whole(x).map(|(p, gone)| (Path::of_place(&self.alias, p), gone));
        for p in taken.iter().flat_map(|t| &t.0) {
            self.reads.push((self.known(p.clone()), true));
        }
        let mut writes = Vec::new();
        if own == Own::Writes && !m.writes.call(x, &self.alias, &mut |_, p| writes.push(self.known.path(p))) {
            writes.push(None);
        }
        let stands = stack.stands.len();
        expr_children(x, &mut |c| stack.stands.push(standing(Of::Expr(x), &c, dest, tys)));
        let thru = if role == Role::Inout { crate::walk::written_kids(x) } else { 0 };
        let literal = dest && shape(x) == Shape::Literal;
        let head = Head { literal, place, thru, own: own != Own::Pure && !form, ..Head::at(x.span) };
        // No earlier child to take or suspend for a leaf.
        if stands == stack.stands.len() && !literal {
            let rest = self.end_node(Rest { eff: head.own, ..Rest::default() }, read, taken, writes);
            stack.result = Some((self.end_expr(x, pos, rest), Left::One(Slot::Expr(i))));
        } else {
            stack.start(i, head, stands, Finish::Expr(pos, read, taken, writes), self.reads.len());
        }
    }

    fn end_node(
        &mut self,
        mut rest: Rest,
        read: Range<usize>,
        taken: Option<(Vec<Path>, bool)>,
        writes: Vec<Option<Path>>,
    ) -> Rest {
        if !writes.is_empty() && !self.dead {
            let at = self.seen.mark();
            writes.into_iter().for_each(|w| self.seen.write(w));
            rest.seen = (at, self.seen.written());
        }
        if let Some(p) = taken.filter(|t| t.1 && !self.dead).and_then(|t| t.0.into_iter().next()) {
            self.gone.push(self.known(Path { root: p.root, steps: Vec::new() }));
        }
        Rest { reads: read.start..self.reads.len(), place: read, ..rest }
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
    pub(super) fn kids(&mut self, stack: &mut Stack) -> R<()> {
        let f = stack.frames.last_mut().expect("node");
        let k = f.next;
        if !self.dead
            && let Some(&(stand, dest, place)) = stack.stands.get(f.stands + k)
        {
            f.next += 1;
            stack.todo.push(Step::Kids);
            let (i, m, head) = (f.first + k, self.mark(), &f.head);
            match &stack.parts[i] {
                Part::Expr(x, eval, role) => {
                    let (eval, role) = (*eval, *role);
                    let base = head.place && paths::is_base(k, &Child::Expr(x, eval, role));
                    let role = if k < head.thru { Role::Inout } else { role };
                    let open = self.open(eval);
                    let built = built_apart(x, (stand, dest));
                    let tree = stand != Stand::Root && eval != Eval::Conditional && !built;
                    self.observed += u32::from(eval == Eval::Observed);
                    stack.todo.push(Step::After(m, role, eval, built, open));
                    self.expr(stack, Position { i, m: self.mark(), role, dest, place, base, tree });
                }
                Part::Block(_, Scope::Inline, _) => return internal(head.at, "a block not flattened at a child"),
                Part::Block(..) => {
                    f.arms.get_or_insert(m);
                    self.block(stack, i, Role::Read, dest);
                }
                Part::Place(_, role) => {
                    stack.todo.push(Step::After(m, Role::Base, Eval::Always, false, None));
                    let (write, at) = (head.write, head.at);
                    self.place(stack, i, *role, write, at);
                }
                Part::Stmt(_) => unreachable!(),
            }
            return Ok(());
        }
        let super::Frame { i, first, head, mut pending, arms, opened, finish, start, stands, .. } =
            stack.frames.pop().expect("node");
        stack.stands.truncate(stands);
        // The effect of the node itself, after its children (E1).
        if head.own && !self.dead {
            let (m, only) = (self.mark(), Rest { eff: true, ..Rest::default() });
            self.take(&mut stack.parts, &mut pending, m, &only, true)?;
        }
        let eff = head.own || pending.eff > 0 || arms.is_some_and(|m| self.acts(m));
        let seen = arms.map_or_else(Default::default, |m| (m.seen, self.seen.written()));
        let rest = Rest { eff, own: pending.own > 0, reads: start..self.reads.len(), place: 0..0, seen };
        if !head.literal && first < stack.parts.len() {
            stack.join_literals(first);
            stack.join(i, first);
        }
        match finish {
            Finish::Stmt(m, block, to) => {
                let Some(Part::Stmt(s)) = stack.parts.pop() else { unreachable!() };
                self.end_stmt(s, m, block, to, rest, opened)?;
            }
            Finish::Place(write, at) => {
                if opened.is_some() {
                    return internal(head.at, "a condition in a place");
                }
                stack.result = Some((rest, Left::One(Slot::Place(i, write, at))));
            }
            Finish::Expr(pos, read, taken, writes) => {
                let rest = self.end_node(rest, read, taken, writes);
                if head.literal {
                    stack.result = Some((rest, Left::Parts(pending)));
                    return Ok(());
                }
                let x = stack.parts[i].expr();
                match opened {
                    Some(Opened::Right(arm)) => super::cond::logic(x, arm)?,
                    Some(Opened::Head(..)) => return internal(head.at, "the head of a `while` at an expression"),
                    None => {}
                }
                stack.result = Some((self.end_expr(x, pos, rest), Left::One(Slot::Expr(i))));
            }
        }
        Ok(())
    }

    /// Back at the parent, before the next child or the effect of the head.
    pub(super) fn after(
        &mut self,
        stack: &mut Stack,
        m: Mark,
        (role, eval, built): (Role, Eval, bool),
        open: Option<super::cond::Open>,
    ) -> R<()> {
        let (mut r, left) = stack.result.take().expect("walked child");
        let f = stack.frames.last_mut().expect("parent");
        self.observed -= u32::from(eval == Eval::Observed);
        if let Some(open) = open {
            let root =
                matches!(&left, Left::One(Slot::Expr(i)) if effects::rooted(stack.parts[*i].expr(), &self.m.tys));
            if let Some(o) = self.shut(open, &r, m, root) {
                // The body of a head that leaves is not walked (cond::looped).
                if matches!(&o, Opened::Head(Arm { dead: true, .. })) {
                    f.next = stack.stands.len() - f.stands;
                }
                f.opened = Some(o);
                f.arms.get_or_insert(m);
                return Ok(());
            }
        }
        if let Left::One(Slot::Expr(i)) = &left
            && f.head.literal
            && made_apart(stack.parts[*i].expr(), &self.m.tys)
        {
            r.own |= std::mem::take(&mut r.eff) | built;
        }
        let counted = eval != Eval::Observed;
        self.take(&mut stack.parts, &mut f.pending, m, &r, counted)?;
        f.pending.push(left, (role, counted), r, &self.seen);
        Ok(())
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
    pub(crate) fn before(&self, pending: &mut Pending, m: Mark, r: &Rest, counted: bool) -> Vec<(usize, Term, bool)> {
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
    fn take(&mut self, parts: &mut [Part], pending: &mut Pending, m: Mark, r: &Rest, counted: bool) -> R<()> {
        if self.observed > 0 || pending.list.is_empty() {
            return Ok(());
        }
        let taken = self.before(pending, m, r, counted);
        self.settle(parts, pending, &taken, m)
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
