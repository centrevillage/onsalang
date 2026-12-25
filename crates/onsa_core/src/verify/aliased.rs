//! V-21, its second part: an alias `a` is not used (read, or the root of a
//! write through it) at a place that may overlap ([`paths::disjoint`]) one
//! written not through `a` (by an assignment, an `inout` argument, a `Move`
//! or a `Drop`, which ends the value of its place) since
//! its `Alias` on a path that reaches the use, as `a` names the place it
//! evaluated before that write (of a call, at the places the table of its
//! callee says, R-538). The place of a use is the outermost place it is the
//! root of (`a[i].c` of `alias a = g[j]` is at `g[j][i].c`), as sema sees
//! it (E0702): a write apart by a field (`g[0][0].d`) is no use of `a[i].c`.
//!
//! The state is of each alias, the places it remembers written (those that
//! may overlap its place, each once), on the one walk of `scope.rs`, which
//! says what it meets of the flow of control ([`Event`], R-554), and
//! whether a path reaches the node (`Reach`): where none does, no use is
//! checked and no write remembered. A path from a mark has a [`Diff`]: the
//! places it added to what an alias remembers and those it removed (of
//! the names of V-38, below). The paths that meet are merged: a place
//! added on one is added, one removed on all is removed (a path no path
//! reaches is merged with none). The
//! arms of a node begin with the state before them, and past them that
//! state has the merge of the arms that end (the right operand of a
//! `Logic` may be taken by none: an empty diff); the arms of an `Exits`
//! are walked in order, as one is run when the ones before it do not
//! leave, and past them the state before it has the merge of the paths
//! that leave or fall through. A jump merges the diff of its path into
//! what it leaves: the loop `scope.rs` finds (V-07; one in a
//! condition is of a loop around it), or `Exits`. A loop is
//! walked once: past it, the state before it has the merge of its
//! condition, of each `break`, and of a turn that goes on (at the end of
//! its body or by a `continue`, its back edge); of a `while true`, its
//! condition leaves none. A place its back edge adds that may overlap the
//! place of a use in the loop, of an alias of before it, is a use lost in
//! the next turn. As what a write adds or removes is of the place it
//! writes alone, not of the state, each point of a loop in a later turn
//! remembers no more than those of its first turn and those the back edge
//! added that the turn did not remove before it: so the one comparison of
//! the back edge with the uses is that of every later turn, with no fixed
//! point. A jump out of a loop it is in (out of its condition, or past its
//! body), and its condition, in a later turn, have the places its back edge
//! added too. An unknown view of a function with homes is a use of each name of V-38.
//! A write looks at the aliases of its root alone (`Aliased::roots`), as
//! others are of places apart, and of those the live ones: an alias leaves
//! `roots` at its last use (counted by `alias::Table::uses`), or, of one in
//! a loop its `Alias` is not in, when the walk leaves the outermost such
//! loop, as a write later in it is a write before the use of its next turn.
//! Forgotten, it is used nowhere after, so no error is lost. So
//! O(nodes × the live aliases of a root × the places remembered or used in
//! the loop, each once), and of each jump and arm a copy of the writes of
//! its path; of a function with no alias, the state is empty and no path
//! is made.
//! Of V-38 (`homes.rs`), a local with a home and the root of its place are
//! aliases too, its names: a root is lost by a write through a home alone,
//! and a name is never forgotten; a name written through, or copied to from the
//! same storage (`same_storage`), no longer remembers the places under
//! that place (none, of a place with an index), and the root of a write
//! through a name is no use of it. The roots of the `inout` parameters and
//! of the result are used whole at a `Return` and at the end of the body.

use std::collections::HashMap;

use onsa_diag::Span;

use super::scope::{Event, Jump};
use super::{R, Rule, V};
use crate::ir::*;
use crate::paths::{Path, Step, disjoint};
use crate::walk::expr_written;

/// Places written not through an alias: each with the alias, and the
/// position of the write.
type Writes = Vec<(usize, Path, Option<Span>)>;

/// What the paths from a mark did to the places remembered: those added
/// (not remembered at the mark) and those removed (remembered at it).
#[derive(Clone, Default, Debug, PartialEq)]
struct Diff {
    add: Writes,
    rm: Writes,
}

/// A change in `lost`: alias `k` remembers place `p`, written at `at`;
/// of `rm`, no longer does, `p` having been at that position.
struct Change {
    k: usize,
    p: Path,
    at: Option<Span>,
    rm: Option<usize>,
}

/// The state of the aliases of a function.
#[derive(Default)]
pub(super) struct Aliased {
    /// By `LocalId`: the number of its alias, if it is one; by number, the local.
    slot: Vec<Option<usize>>,
    locals: Vec<LocalId>,
    /// By alias, of a name of V-38: of the root of the place of a home
    /// (`true`), or of a local with a home.
    name: Vec<Option<bool>>,
    /// The roots of the `inout` parameters and of the result (`true`).
    kept: Vec<(usize, bool)>,
    named: Vec<Named>,
    /// By alias: its uses not walked yet.
    left: Vec<u32>,
    /// By root of the path of their places, the aliases named, in order.
    roots: HashMap<LocalId, Vec<usize>>,
    /// By alias: the places that may overlap its place written not through
    /// it since its `Alias`.
    lost: Vec<Vec<Path>>,
    /// The changes of `lost`, in order: undone to a mark, the last first (no
    /// copy of the state at an arm).
    log: Vec<Change>,
    /// The place of the use the next local is the root of, made at the
    /// outermost `Field` or `Index` ([`V::alias_chain`]): the paths of its
    /// alts, of a `Pick`.
    chain: Option<Vec<Path>>,
    /// The places the `inout` arguments and the `Move`s of the `move`
    /// arguments of the calls being walked write, each with the root it is
    /// written through.
    pending: Vec<(LocalId, Path)>,
    /// The `Move`s that are `move` arguments of the calls being walked, by
    /// address: the call writes their places, not the `Move` (§7).
    by_call: Vec<*const Expr>,
    /// The arms around the node, the innermost last.
    arms: Vec<Arms>,
    /// The loops around the node, the innermost last.
    loops: Vec<Loop>,
    /// The `Exits` around the node: the mark of the state before it, and the
    /// merged diff of the paths that reach a `Leave` of it, if any does.
    exits: Vec<(usize, Option<Diff>)>,
}

/// An alias, once its `Alias` is walked: the paths of its place (of a
/// `Pick`, one by alt: the union; none before), the alias at the root of
/// that place, and the number of the loops around its `Alias`.
#[derive(Clone, Default)]
struct Named {
    path: Vec<Path>,
    via: Option<usize>,
    depth: usize,
}

/// The arms of a node: the mark of the state before them in `log`, and the
/// merged diff of the arms that end reached.
struct Arms {
    mark: usize,
    all: Option<Diff>,
}

/// A loop: the mark of the state before it; of a condition that leaves
/// (`Reach::leaves`), the end of its writes in
/// `log`; the merged diffs of the paths of its `break`s and `continue`s,
/// if any is reached; the places of the uses in it of the aliases of before it;
/// the aliases used last in it, forgotten when it is left; and the loops
/// around it a jump in it leaves.
#[derive(Default)]
struct Loop {
    mark: usize,
    cond: Option<usize>,
    brk: Option<Diff>,
    cont: Option<Diff>,
    uses: Vec<(usize, Path)>,
    last: Vec<usize>,
    outs: Vec<(usize, Jump)>,
}

/// The `Move`s that are the values of the arguments of call `e` taken
/// `move`: an argument, or the value at the end of its blocks (`move {
/// drop w.1; move w.0 }`, whose statements write where they are), as the
/// normal form puts those statements before the call.
fn moved_args(e: &Expr) -> impl Iterator<Item = &Expr> {
    let args = match &e.kind {
        ExprKind::Call { args, .. } | ExprKind::Prim { args, .. } => &args[..],
        _ => &[],
    };
    args.iter().filter(|a| a.mode == Mode::Move).filter_map(|a| {
        let mut v = &a.expr;
        while let ExprKind::Block(Block { value: Some(x), .. }) = &v.kind {
            v = x;
        }
        matches!(v.kind, ExprKind::Move(_)).then_some(v)
    })
}

/// `more` added to `sum`, each `(alias, place)` once.
fn add(sum: &mut Writes, more: &[(usize, Path, Option<Span>)]) {
    for w in more {
        if !sum.iter().any(|(k, p, _)| *k == w.0 && *p == w.1) {
            sum.push(w.clone());
        }
    }
}

/// The diff `d` of one more path merged into `sum`, of the paths before
/// (`None`: no path): a place added on one is added, one removed on all
/// is removed.
fn merge(sum: &mut Option<Diff>, d: Diff) {
    match sum {
        None => *sum = Some(d),
        Some(s) => {
            add(&mut s.add, &d.add);
            s.rm.retain(|(k, p, _)| d.rm.iter().any(|(j, q, _)| j == k && q == p));
        }
    }
}

/// Of the paths out of a loop, `sum`, those of a later turn too: with the
/// places its back edge added (not removed: the back edge leaves not), each
/// out of those removed, as `apply` removes after it adds.
fn grow(sum: &mut Option<Diff>, back: &[(usize, Path, Option<Span>)]) {
    if let Some(s) = sum {
        add(&mut s.add, back);
        s.rm.retain(|(k, p, _)| !back.iter().any(|(j, q, _)| j == k && q == p));
    }
}

impl Aliased {
    /// The state of `f`, of its uses in `t`: empty when it has no local of
    /// `LocalKind::Alias`.
    pub(super) fn of(f: &FnDef, t: &crate::alias::Table) -> Aliased {
        let mut a = Aliased::default();
        if !f.homes.is_empty() || f.locals.iter().any(|l| !l.kind.holds_value()) {
            let roots: std::collections::HashSet<_> = f.homes.iter().map(|h| h.at.root()).collect();
            for (i, l) in f.locals.iter().enumerate() {
                let id = LocalId(i as u32);
                let name = if roots.contains(&id) { Some(true) } else { (!f.homes_of(id).is_empty()).then_some(false) };
                let alias = !l.kind.holds_value()
                    || name.is_some()
                    || !f.homes.is_empty()
                        && t.views(id).is_some_and(|ps| ps.iter().flatten().any(|p| !f.homes_of(p.root).is_empty()));
                a.slot.push(alias.then_some(a.locals.len()));
                if alias {
                    a.locals.push(id);
                    a.name.push(name);
                }
            }
            let n = a.locals.len();
            (a.named, a.lost) = (vec![Named::default(); n], vec![Vec::new(); n]);
            // A name is never forgotten: a write after its last use is lost at an exit or an unknown view.
            let uses = |(&l, n): (&LocalId, &Option<bool>)| if n.is_some() { u32::MAX } else { t.uses(l) };
            a.left = a.locals.iter().zip(&a.name).map(uses).collect();
            let inout = f.params.iter().filter(|p| p.mode == Mode::Inout).map(|p| (p.local, false));
            let kept = inout.chain(f.result_local().map(|r| (r, true)));
            a.kept = kept.filter_map(|(l, r)| a.slot(l).filter(|&k| a.name[k] == Some(true)).map(|k| (k, r))).collect();
        }
        a
    }

    fn slot(&self, l: LocalId) -> Option<usize> {
        self.slot.get(l.0 as usize).copied().flatten()
    }

    /// Whether `l` is the root of the place of a home (V-38).
    pub(super) fn root_name(&self, l: LocalId) -> bool {
        self.slot(l).is_some_and(|k| self.name[k] == Some(true))
    }

    /// The state as it was at `mark` of `log`.
    fn undo(&mut self, mark: usize) {
        for c in self.log.drain(mark..).rev() {
            match c.rm {
                Some(i) => self.lost[c.k].insert(i, c.p),
                None => _ = self.lost[c.k].pop(),
            }
        }
    }

    /// `p` among the places alias `k` remembers, once, written at `at`.
    fn remember(&mut self, k: usize, p: &Path, at: Option<Span>) {
        if !self.lost[k].contains(p) {
            self.log.push(Change { k, p: p.clone(), at, rm: None });
            self.lost[k].push(p.clone());
        }
    }

    /// `p` no longer among the places alias `k` remembers.
    fn restore(&mut self, k: usize, p: &Path) {
        if let Some(i) = self.lost[k].iter().position(|q| q == p) {
            let p = self.lost[k].remove(i);
            self.log.push(Change { k, p, at: None, rm: Some(i) });
        }
    }

    /// Of name `k`, the places it lost under `w` no longer: none of a `w`
    /// with an index, whose path is of any element.
    fn restore_under(&mut self, k: usize, w: &Path) {
        if w.steps.contains(&Step::Index) {
            return;
        }
        let under = |q: &&Path| q.root == w.root && q.steps.starts_with(&w.steps);
        let under: Vec<Path> = self.lost[k].iter().filter(under).cloned().collect();
        under.iter().for_each(|q| self.restore(k, q));
    }

    fn apply(&mut self, d: &Diff) {
        d.add.iter().for_each(|(k, p, at)| self.remember(*k, p, *at));
        d.rm.iter().for_each(|(k, p, _)| self.restore(*k, p));
    }

    /// The diff of the changes since `mark` of `log`, to `end`: a place
    /// is added if its first change and its last add it, removed if both
    /// remove it. Each is added once until one is removed, so only then is a
    /// place looked for among those before.
    fn between(&self, mark: usize, end: usize) -> Diff {
        let (mut seen, mut removed) = (Vec::<(bool, &Change)>::new(), false);
        for c in &self.log[mark..end] {
            removed |= c.rm.is_some();
            let last = if removed { seen.iter_mut().find(|(_, s)| s.k == c.k && s.p == c.p) } else { None };
            match last {
                Some(s) => s.1 = c,
                None => seen.push((c.rm.is_some(), c)),
            }
        }
        let mut d = Diff::default();
        for (removed, c) in seen.into_iter().filter(|(first, c)| *first == c.rm.is_some()) {
            if removed { &mut d.rm } else { &mut d.add }.push((c.k, c.p.clone(), c.at));
        }
        d
    }

    fn since(&self, mark: usize) -> Diff {
        self.between(mark, self.log.len())
    }

    /// Where the places of the call being walked begin in `pending`.
    pub(super) fn mark(&self) -> usize {
        self.pending.len()
    }

    /// A jump `j`, of a path reached: its diff is merged into what it leaves.
    /// The frames are pushed at the events of `scope.rs`, which found the
    /// one it leaves (V-07): of none, `None`.
    fn jump(&mut self, j: Jump) -> Option<()> {
        match j {
            Jump::Leave => {
                let d = self.since(self.exits.last()?.0);
                merge(&mut self.exits.last_mut()?.1, d);
            }
            Jump::Break(t) | Jump::Continue(t) => {
                let d = self.since(self.loops.get(t)?.mark);
                merge(self.loops[t].sum(j), d);
                // Out of a loop in it: in a later turn, with the writes of its back edge.
                self.loops[t + 1..].iter_mut().for_each(|l| l.outs.push((t, j)));
            }
        }
        Some(())
    }

    /// Alias `k` out of `roots`: no write looks at it again.
    fn forget(&mut self, k: usize) {
        for p in &self.named[k].path {
            if let Some(ks) = self.roots.get_mut(&p.root)
                && let Ok(i) = ks.binary_search(&k)
            {
                ks.remove(i);
            }
        }
    }

    /// Whether a write through the root `through` is through alias `k`: the
    /// alias it is, or one at the root of the place of that (`s` of
    /// `alias s = r[1]` is through `r`). An alias is at the root of the
    /// place of one defined after it (V-04), so the chain ends.
    fn through(&self, through: LocalId, k: usize) -> bool {
        let mut on = self.slot(through);
        while let Some(j) = on {
            if j == k {
                return true;
            }
            on = self.named[j].via;
        }
        false
    }
}

impl Loop {
    /// The merged diff of the jumps `j` out of it.
    fn sum(&mut self, j: Jump) -> &mut Option<Diff> {
        if matches!(j, Jump::Break(_)) { &mut self.brk } else { &mut self.cont }
    }
}

impl V<'_> {
    /// What the walk meets of the flow of control ([`Event`]).
    pub(super) fn alias_event(&mut self, e: Event) -> R<()> {
        let (a, r) = (&mut self.aliased, &self.reach);
        if a.lost.is_empty() {
            return Ok(());
        }
        match e {
            Event::Arms { skip } => a.arms.push(Arms { mark: a.log.len(), all: skip.then(Diff::default) }),
            Event::Arm => {
                if let Some(&Arms { mark, .. }) = a.arms.last() {
                    a.undo(mark);
                }
            }
            Event::Armed => {
                let d = a.arms.last().filter(|_| !r.was).map(|g| a.since(g.mark));
                if let (Some(d), Some(g)) = (d, a.arms.last_mut()) {
                    merge(&mut g.all, d);
                }
            }
            Event::Joined => {
                if let Some(g) = a.arms.pop() {
                    a.undo(g.mark);
                    g.all.iter().for_each(|d| a.apply(d));
                }
            }
            Event::Loop { .. } => a.loops.push(Loop { mark: a.log.len(), ..Loop::default() }),
            Event::Body => {
                let end = r.leaves().then_some(a.log.len());
                if let Some(l) = a.loops.last_mut() {
                    l.cond = end;
                }
            }
            Event::Looped => {
                return self.looped().map_err(|mut err| {
                    if self.homes.on() {
                        err.rule = Rule::V38;
                        err.message.insert_str(0, "home read: ");
                    }
                    err
                });
            }
            Event::Exits => a.exits.push((a.log.len(), None)),
            Event::Exited => {
                // The path that falls through the last arm first, then those that leave.
                if let Some((mark, left)) = a.exits.pop() {
                    let mut d = (!r.was).then(|| a.since(mark));
                    left.into_iter().for_each(|l| merge(&mut d, l));
                    a.undo(mark);
                    d.iter().for_each(|d| a.apply(d));
                }
            }
            Event::Stop => {}
            Event::Jump(j) => {
                if !r.was && a.jump(j).is_none() {
                    return Err(self.err(Rule::V21, "a jump out of no loop or `Exits` walked"));
                }
            }
        }
        Ok(())
    }

    /// A loop left: its back edge checked against the uses in it, and past
    /// it the merged diff of the paths that leave it.
    fn looped(&mut self) -> R<()> {
        let (a, r) = (&mut self.aliased, &self.reach);
        let Some(mut l) = a.loops.pop() else { return Err(self.err(Rule::V21, "a loop left, none walked")) };
        let mut back = (!r.was).then(|| a.since(l.mark));
        if let Some(c) = l.cont.take() {
            merge(&mut back, c);
        }
        let mut out = l.cond.map(|end| a.between(l.mark, end));
        let reached = !r.dead;
        if let Some(b) = l.brk.take() {
            merge(&mut out, b);
        }
        if let Some(back) = back {
            for (k, p, at) in &back.add {
                if l.uses.iter().any(|(j, u)| j == k && !disjoint(u, p)) {
                    let l = a.locals[*k].0;
                    let msg = format!("the alias {l} used in a loop that then writes a place it names not through it");
                    let e = self.err(Rule::V21, msg);
                    return Err(super::VerifyError { span: at.or(e.span), ..e });
                }
            }
            for &(t, j) in &l.outs {
                grow(a.loops[t].sum(j), &back.add);
            }
            grow(&mut out, &back.add);
        }
        a.undo(l.mark);
        if reached {
            out.iter().for_each(|d| a.apply(d));
        }
        // A use of an alias of before the loop around is one in that loop too.
        let outer = a.loops.len();
        if let Some(o) = outer.checked_sub(1) {
            for (k, u) in std::mem::take(&mut l.uses) {
                let uses = &mut a.loops[o].uses;
                if a.named[k].depth <= o && !uses.contains(&(k, u.clone())) {
                    uses.push((k, u));
                }
            }
        }
        l.last.iter().for_each(|&k| a.forget(k));
        Ok(())
    }

    /// The `Alias` of `l`, of place `p`.
    pub(super) fn alias_named(&mut self, l: LocalId, p: &Place) {
        let a = &mut self.aliased;
        let Some(k) = a.slot(l) else { return };
        let mut path = match self.aliases.views(l) {
            Some(ps) => ps.iter().flatten().cloned().collect(),
            None if l == p.root() && !self.f.unwrap().homes_of(l).is_empty() => self.homes.named(self.f.unwrap(), l),
            None => Path::of_place(self.aliases, p),
        };
        if self.homes.on() {
            for q in &mut path {
                self.homes.resolve(q);
            }
        }
        // A split tuple may name more than one root.
        if a.left[k] > 0 {
            for q in &path {
                let ks = a.roots.entry(q.root).or_default();
                if let Err(i) = ks.binary_search(&k) {
                    ks.insert(i, k);
                }
            }
        }
        let via = a.slot(p.root()).filter(|&j| j != k);
        // A root named again (a `let` in an arm) keeps the loops of its first name.
        let (old, depth) = (&a.named[k], a.loops.len());
        let depth = if a.name[k] == Some(true) && !old.path.is_empty() { old.depth.min(depth) } else { depth };
        a.named[k] = Named { path, via, depth };
    }

    /// Before the parts of a `Field` or an `Index` of place `path`: of the
    /// outermost, the place of the use its root is.
    pub(super) fn alias_chain(&mut self, path: impl FnOnce(&crate::alias::Table) -> Option<Vec<Path>>) {
        let a = &mut self.aliased;
        if !a.lost.is_empty() && a.chain.is_none() {
            a.chain = path(self.aliases);
        }
    }

    /// A use of `l`, at the place of its chain or else its whole place: of
    /// an alias, reached, at no place remembered; in a loop its `Alias` is
    /// not in, a use of that loop. Its last use forgets it, there or when
    /// the outermost loop its `Alias` is not in is left.
    /// A target is checked at evaluation and again at the write, where
    /// alone the use ends (`finish`); of a name of V-38, the root of a write
    /// (`write`) is no use of what it lost. A use of a root not through a
    /// home (through a view of it) is one of the root too.
    /// `saved` marks the base of the one element read checked at the reuse call.
    pub(super) fn alias_used(&mut self, l: LocalId, finish: bool, saved: bool, write: bool) -> R<()> {
        let mut chain = self.aliased.chain.take();
        if let Some(b) = self.homes.reused {
            let paths = chain.get_or_insert_with(|| Path::of_place(self.aliases, &Place::Local(l)));
            for p in paths.iter() {
                let overlaps = |mut q: Path| {
                    self.homes.resolve(&mut q);
                    q.root == b
                };
                let hit = match self.aliases.views(p.root) {
                    Some(ps) => ps.iter().any(|q| q.clone().is_none_or(overlaps)),
                    None => overlaps(p.clone()),
                };
                if hit {
                    return Err(self.err(Rule::V40, "use of reused parameter after result let"));
                }
            }
        }
        let mut raw = Vec::new();
        if self.homes.on() {
            if let Some(ps) = self.aliases.views(l) {
                let lost =
                    || self.aliased.lost.iter().zip(&self.aliased.name).any(|(w, n)| n.is_some() && !w.is_empty());
                if ps.contains(&None) {
                    if !self.homes.stale.is_empty() || lost() {
                        return Err(self.err(Rule::V38, "unknown view while a home is lost"));
                    }
                    // A use of each name: in a loop, of its later turns.
                    for k in 0..self.aliased.name.len() {
                        if self.aliased.name[k].is_some() {
                            let at = self.aliased.named[k].path.clone();
                            self.alias_lost(k, &at)?;
                        }
                    }
                }
                chain = Some(ps.iter().flatten().cloned().collect());
            }
            let paths = chain.get_or_insert_with(|| Path::of_place(self.aliases, &Place::Local(l)));
            for p in paths {
                if !saved && self.homes.stale.contains(&p.root) {
                    return Err(self.err(Rule::V38, "extra use after saved reuse"));
                }
                let home = if finish { self.home_use(p, false)? } else { self.homes.resolve(p).is_some() };
                let a = &self.aliased;
                if !home && a.root_name(p.root) && a.slot(p.root) != a.slot(l) {
                    raw.push((a.slot(p.root).unwrap(), p.clone()));
                }
            }
        }
        // The whole argument at the call already checked the saved read.
        for (k, p) in raw.into_iter().filter(|_| !saved && !write) {
            self.alias_lost(k, &[p])?;
        }
        let Some(k) = self.aliased.slot(l) else { return Ok(()) };
        let at = chain.unwrap_or_else(|| self.aliased.named[k].path.clone());
        if !(saved || write && self.aliased.name[k].is_some()) {
            self.alias_lost(k, &at)?;
        }
        if !finish {
            return Ok(());
        }
        let depth = self.aliased.named[k].depth;
        let a = &mut self.aliased;
        let Some(left) = a.left[k].checked_sub(1) else {
            return Err(self.err(Rule::V21, format!("the alias {} used more often than counted", l.0)));
        };
        a.left[k] = left;
        if left == 0 {
            match a.loops.get_mut(depth) {
                Some(outer) => outer.last.push(k),
                None => a.forget(k),
            }
        }
        Ok(())
    }

    /// A use of alias `k` at `at`, reached: at no place it lost (an error
    /// of V-38 of a function with homes); in a loop its `Alias` is not in, a
    /// use of that loop.
    fn alias_lost(&mut self, k: usize, at: &[Path]) -> R<()> {
        let a = &mut self.aliased;
        if self.reach.dead {
            return Ok(());
        }
        if a.lost[k].iter().any(|w| at.iter().any(|at| !disjoint(w, at))) {
            if self.homes.on() {
                return Err(self.err(Rule::V38, "home read after write"));
            }
            let msg = format!("the alias {} used after a place it names was written not through it", a.locals[k].0);
            return Err(self.err(Rule::V21, msg));
        }
        let (n, depth) = (a.loops.len(), a.named[k].depth);
        if let Some(inner) = a.loops.last_mut().filter(|_| depth < n) {
            for at in at {
                if !inner.uses.contains(&(k, at.clone())) {
                    inner.uses.push((k, at.clone()));
                }
            }
        }
        Ok(())
    }

    /// V-38, at a `Return` (`value`: of a value) or the end of the body,
    /// reached: the names kept lost no place, and in a loop are used there
    /// (but the result of a value, which the value writes).
    pub(super) fn alias_exit(&mut self, value: bool) -> R<()> {
        for (k, result) in self.aliased.kept.clone() {
            let at = self.aliased.named[k].path.clone();
            if !(result && value) && self.alias_lost(k, &at).is_err() {
                return Err(self.err(Rule::V38, "home lost at exit"));
            }
        }
        Ok(())
    }

    /// The write of place `p` of an assignment.
    pub(super) fn alias_assigned(&mut self, p: &Place) -> R<()> {
        if self.aliased.lost.is_empty() {
            return Ok(());
        }
        for mut path in Path::of_place(self.aliases, p) {
            let home = self.home_use(&mut path, true)?;
            self.alias_write(p.root(), &path, home);
        }
        Ok(())
    }

    /// A copy to place `p` of the value its storage holds (`same_storage`),
    /// reached: the name of V-38 `p` is lost no place under it.
    pub(super) fn alias_copied(&mut self, p: &Place) {
        if self.aliased.lost.is_empty() || self.reach.dead {
            return;
        }
        for mut path in Path::of_place(self.aliases, p) {
            let l = self.homes.resolve(&mut path).map_or(path.root, |key| key.0);
            if let Some(k) = self.aliased.slot(l).filter(|&k| self.aliased.name[k].is_some()) {
                self.aliased.restore_under(k, &path);
            }
        }
    }

    /// The places the `inout` arguments of call `e` write, by the table the
    /// normalization read ([`crate::writes::Writes::call`]), and those of
    /// the `Move`s that are its `move` arguments, written once it has
    /// evaluated all its arguments ([`V::alias_written`]): a binding derived
    /// from such a place is lost after the call (§7), its root at its `Move` (V-11).
    pub(super) fn alias_call(&mut self, e: &Expr) {
        if self.aliased.lost.is_empty() {
            return;
        }
        let pending = &mut self.aliased.pending;
        self.m.writes.call(e, self.aliases, &mut |p, path| pending.extend(p.place_root().map(|root| (root, path))));
        for p in moved_args(e).filter_map(|a| expr_written(a)) {
            pending.extend(Path::of_place(self.aliases, p).into_iter().map(|path| (p.root(), path)));
        }
    }

    /// Before the children of `e`: of a call, its `move` arguments that are
    /// `Move`s, written by the call ([`V::alias_call`]), not where they are.
    /// Where `by_call` was, to be given to [`V::alias_uncalled`].
    pub(super) fn alias_calling(&mut self, e: &Expr) -> usize {
        let a = &mut self.aliased;
        let mark = a.by_call.len();
        if !a.lost.is_empty() {
            a.by_call.extend(moved_args(e).map(|x| x as *const Expr));
        }
        mark
    }

    /// After the children of a call: its `move` arguments out of `by_call`.
    pub(super) fn alias_uncalled(&mut self, mark: usize) {
        self.aliased.by_call.truncate(mark);
    }

    /// The write of the place `p` a `Move` `e` takes: at the call it is a
    /// `move` argument of ([`V::alias_call`]), else here.
    pub(super) fn alias_moved(&mut self, e: &Expr, p: &Place) -> R<()> {
        if self.aliased.by_call.contains(&(e as *const Expr)) {
            return Ok(());
        }
        self.alias_assigned(p)
    }

    /// Of the call being walked, the places its `inout` arguments write,
    /// those after `mark`.
    pub(super) fn alias_written(&mut self, mark: usize) -> R<()> {
        for (root, mut path) in self.aliased.pending.split_off(mark) {
            let home = self.home_use(&mut path, true)?;
            self.alias_write(root, &path, home);
        }
        Ok(())
    }

    /// A write of `path` through the root `root`, reached: an alias it is
    /// not through, of a place that may overlap (of the same root), is lost.
    /// Of V-38, a root is lost by a write through a home alone (`home`); a
    /// name written through is lost no place under `path`.
    fn alias_write(&mut self, root: LocalId, path: &Path, home: bool) {
        let (a, at) = (&mut self.aliased, self.at);
        if self.reach.dead {
            return;
        }
        for i in 0..a.roots.get(&path.root).map_or(0, Vec::len) {
            let k = a.roots[&path.root][i];
            if !a.named[k].path.iter().any(|named| !disjoint(named, path)) {
                continue;
            }
            let lost = if a.name[k] == Some(true) { home } else { !a.through(root, k) };
            if lost {
                a.remember(k, path, at);
            } else if a.name[k].is_some() {
                a.restore_under(k, path);
            }
        }
    }
}

#[test]
fn forget_all_split_roots() {
    let mut a = Aliased::default();
    a.named.push(Named::default());
    for root in [LocalId(0), LocalId(1)] {
        a.named[0].path.push(Path { root, steps: vec![] });
        a.roots.insert(root, vec![0, 1]);
    }
    a.forget(0);
    assert!(a.roots.values().all(|ks| ks == &[1]));
}

#[cfg(test)]
fn place(root: u32) -> Path {
    Path { root: LocalId(root), steps: vec![] }
}

#[test]
fn merge_removes_what_every_path_removes() {
    let w = |r| (0, place(r), None);
    let mut sum = None;
    merge(&mut sum, Diff { add: vec![w(0)], rm: vec![w(1), w(2)] });
    merge(&mut sum, Diff { add: vec![w(3)], rm: vec![w(2)] });
    assert_eq!(sum, Some(Diff { add: vec![w(0), w(3)], rm: vec![w(2)] }));
    // A path that removes nothing (the right operand of a `Logic` not taken).
    merge(&mut sum, Diff::default());
    assert_eq!(sum.map(|d| d.rm), Some(vec![]));
}

#[test]
fn unreached_paths_change_nothing() {
    let mut a = Aliased::default();
    a.lost.push(Vec::new());
    a.remember(0, &place(0), None);
    let mark = a.log.len();
    // An arm no path ends: undone, merged with none.
    a.restore(0, &place(0));
    a.remember(0, &place(1), None);
    let mut all = None;
    a.undo(mark);
    // No path: an empty diff, the state as at the mark.
    all.iter().for_each(|d| a.apply(d));
    assert_eq!(a.lost[0], [place(0)]);
    // One that ends: removes and adds again, then adds.
    a.restore(0, &place(0));
    a.remember(0, &place(1), None);
    a.remember(0, &place(0), None);
    a.remember(0, &place(2), None);
    a.restore(0, &place(2));
    merge(&mut all, a.since(mark));
    assert_eq!(all, Some(Diff { add: vec![(0, place(1), None)], rm: vec![] }));
    a.undo(mark);
    a.restore(0, &place(0));
    merge(&mut all, a.since(mark));
    a.undo(mark);
    assert_eq!(a.lost[0], [place(0)]);
    all.iter().for_each(|d| a.apply(d));
    assert_eq!(a.lost[0], [place(0), place(1)]);
}
