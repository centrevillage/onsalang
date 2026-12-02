//! V-21, its second part: an alias `a` is not used (read, or the root of a
//! write through it) at a place that may overlap ([`paths::disjoint`]) one
//! written not through `a` (by an assignment or an `inout` argument) since
//! its `Alias` on a path that reaches the use, as `a` names the place it
//! evaluated before that write (of a call, at the places the table of its
//! callee says, R-538). The place of a use is the outermost place it is the
//! root of (`a[i].c` of `alias a = g[j]` is at `g[j][i].c`), as sema sees
//! it (E0702): a write apart by a field (`g[0][0].d`) is no use of `a[i].c`.
//!
//! The state is of each alias, the places it remembers written (those that
//! may overlap its place, each once), on the one walk of `scope.rs`, which
//! says what it meets of the flow of control ([`Event`], R-554). No path
//! reaches past a `Return`, a `Panic`, a `Break`, a `Continue` or a
//! `Leave` (`dead`): there no use is checked and no write remembered. The
//! arms of a node begin with the state before them, and past them an alias
//! remembers what an arm that ends reached (the right operand of a `Logic`
//! may be taken by none); the arms of an `Exits` are walked in order, as
//! one is run when the ones before it do not leave, and past them an alias
//! remembers what the paths that leave reached. A jump adds the writes of
//! its path to what it leaves: the loop `scope.rs` finds (V-07; one in a
//! condition is of a loop around it), or `Exits`. A loop is
//! walked once: past it, an alias remembers the writes of its condition,
//! of each `break`, and of a turn that goes on (at the end of its body or
//! by a `continue`, its back edge); of a `while true`, its condition leaves
//! none. A write of its back edge that may overlap the place of a use in
//! the loop, of an alias of before it, is a use lost in the next turn. As
//! the places remembered only grow, each point of a loop in a later turn
//! remembers those of its first and of the back edge, which a later turn
//! does not change: so the one comparison of the back edge with the uses
//! is that of every later turn. A jump out of a loop it is in (out of its
//! condition, or past its body), in a later turn, has the writes of its
//! back edge too.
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

use std::collections::HashMap;

use onsa_diag::Span;

use super::scope::{Event, Jump};
use super::{R, Rule, V};
use crate::ir::*;
use crate::paths::{Path, disjoint};

/// Places written not through an alias: each with the alias, and the
/// position of the write.
type Writes = Vec<(usize, Path, Option<Span>)>;

/// The state of the aliases of a function.
#[derive(Default)]
pub(super) struct Aliased {
    /// By `LocalId`: the number of its alias, if it is one; by number, the local.
    slot: Vec<Option<usize>>,
    locals: Vec<LocalId>,
    named: Vec<Named>,
    /// By alias: its uses not walked yet.
    left: Vec<u32>,
    /// By root of the path of their places, the aliases named, in order.
    roots: HashMap<LocalId, Vec<usize>>,
    /// By alias: the places that may overlap its place written not through
    /// it since its `Alias`.
    lost: Vec<Vec<Path>>,
    /// Each place remembered in `lost`, in order, by alias and position, with
    /// the position of its write: undone to a mark (no copy of the state at
    /// an arm).
    log: Vec<(usize, usize, Option<Span>)>,
    /// The place of the use the next local is the root of, made at the
    /// outermost `Field` or `Index` ([`V::alias_chain`]).
    chain: Option<Path>,
    /// The places the `inout` arguments of the calls being walked write,
    /// each with the root it is written through.
    pending: Vec<(LocalId, Path)>,
    /// No path reaches the node being walked.
    dead: bool,
    /// The arms around the node, the innermost last.
    arms: Vec<Arms>,
    /// The loops around the node, the innermost last.
    loops: Vec<Loop>,
    /// The `Exits` around the node: the mark of the state before it, and the
    /// writes of the paths that reach a `Leave` of it, if any does.
    exits: Vec<(usize, Option<Writes>)>,
}

/// An alias, once its `Alias` is walked: the path of its place, the alias
/// at the root of that place, and the number of the loops around its `Alias`.
#[derive(Clone, Default)]
struct Named {
    path: Option<Path>,
    via: Option<usize>,
    depth: usize,
}

/// The arms of a node: the mark of the state before them in `log`, whether
/// a path reached them, whether a path may take none (`skip`), whether one
/// that ends is reached, and the writes of those.
struct Arms {
    mark: usize,
    dead: bool,
    skip: bool,
    live: bool,
    all: Writes,
}

/// A loop: the mark of the state before it, whether its condition is the
/// literal `true`; of a condition that may leave, the end of its writes in
/// `log`; the writes of the paths of its `break`s and `continue`s, if any
/// is reached; the places of the uses in it of the aliases of before it;
/// the aliases used last in it, forgotten when it is left; and the loops
/// around it a jump in it leaves.
#[derive(Default)]
struct Loop {
    mark: usize,
    literal: bool,
    cond: Option<usize>,
    brk: Option<Writes>,
    cont: Option<Writes>,
    uses: Vec<(usize, Path)>,
    last: Vec<usize>,
    outs: Vec<(usize, Jump)>,
}

/// `more` added to `sum`, each `(alias, place)` once.
fn add(sum: &mut Writes, more: &[(usize, Path, Option<Span>)]) {
    for w in more {
        if !sum.iter().any(|(k, p, _)| *k == w.0 && *p == w.1) {
            sum.push(w.clone());
        }
    }
}

impl Aliased {
    /// The state of `f`, of its uses in `t`: empty when it has no local of
    /// `LocalKind::Alias`.
    pub(super) fn of(f: &FnDef, t: &crate::alias::Table) -> Aliased {
        let mut a = Aliased::default();
        if f.locals.iter().any(|l| !l.kind.holds_value()) {
            for (i, l) in f.locals.iter().enumerate() {
                let alias = !l.kind.holds_value();
                a.slot.push(alias.then_some(a.locals.len()));
                if alias {
                    a.locals.push(LocalId(i as u32));
                }
            }
            let n = a.locals.len();
            (a.named, a.lost) = (vec![Named::default(); n], vec![Vec::new(); n]);
            a.left = a.locals.iter().map(|&l| t.uses(l)).collect();
        }
        a
    }

    fn slot(&self, l: LocalId) -> Option<usize> {
        self.slot.get(l.0 as usize).copied().flatten()
    }

    /// The state as it was at `mark` of `log`.
    fn undo(&mut self, mark: usize) {
        for (k, ..) in self.log.drain(mark..) {
            self.lost[k].pop();
        }
    }

    /// `p` among the places alias `k` remembers, once, written at `at`.
    fn remember(&mut self, k: usize, p: &Path, at: Option<Span>) {
        if !self.lost[k].contains(p) {
            self.log.push((k, self.lost[k].len(), at));
            self.lost[k].push(p.clone());
        }
    }

    fn join(&mut self, ws: &Writes) {
        ws.iter().for_each(|(k, p, at)| self.remember(*k, p, *at));
    }

    /// The writes remembered since `mark` of `log`, to `end`.
    fn between(&self, mark: usize, end: usize) -> Writes {
        self.log[mark..end].iter().map(|&(k, i, at)| (k, self.lost[k][i].clone(), at)).collect()
    }

    fn since(&self, mark: usize) -> Writes {
        self.between(mark, self.log.len())
    }

    /// Where the places of the call being walked begin in `pending`.
    pub(super) fn mark(&self) -> usize {
        self.pending.len()
    }

    /// A jump `j`, of a path reached: its writes are of what it leaves.
    /// The frames are pushed at the events of `scope.rs`, which found the
    /// one it leaves (V-07): of none, `None`.
    fn jump(&mut self, j: Jump) -> Option<()> {
        match j {
            Jump::Leave => {
                let ws = self.since(self.exits.last()?.0);
                add(self.exits.last_mut()?.1.get_or_insert_default(), &ws);
            }
            Jump::Break(t) | Jump::Continue(t) => {
                let ws = self.since(self.loops.get(t)?.mark);
                add(self.loops[t].sum(j).get_or_insert_default(), &ws);
                // Out of a loop in it: in a later turn, with the writes of its back edge.
                self.loops[t + 1..].iter_mut().for_each(|l| l.outs.push((t, j)));
            }
        }
        Some(())
    }

    /// Alias `k` out of `roots`: no write looks at it again.
    fn forget(&mut self, k: usize) {
        let Some(root) = self.named[k].path.as_ref().map(|p| p.root) else { return };
        if let Some(ks) = self.roots.get_mut(&root)
            && let Ok(i) = ks.binary_search(&k)
        {
            ks.remove(i);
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
    /// The writes of the jumps `j` out of it.
    fn sum(&mut self, j: Jump) -> &mut Option<Writes> {
        if matches!(j, Jump::Break(_)) { &mut self.brk } else { &mut self.cont }
    }
}

impl V<'_> {
    /// What the walk meets of the flow of control ([`Event`]).
    pub(super) fn alias_event(&mut self, e: Event) -> R<()> {
        let a = &mut self.aliased;
        if a.lost.is_empty() {
            return Ok(());
        }
        match e {
            Event::Arms { skip } => {
                let arms = Arms { mark: a.log.len(), dead: a.dead, skip, live: false, all: Vec::new() };
                a.arms.push(arms);
            }
            Event::Arm => {
                if let Some(&Arms { mark, dead, .. }) = a.arms.last() {
                    a.undo(mark);
                    a.dead = dead;
                }
            }
            Event::Armed => {
                let ws = a.arms.last().filter(|_| !a.dead).map(|g| a.since(g.mark));
                if let (Some(ws), Some(g)) = (ws, a.arms.last_mut()) {
                    g.live = true;
                    add(&mut g.all, &ws);
                }
            }
            Event::Joined => {
                if let Some(g) = a.arms.pop() {
                    a.undo(g.mark);
                    a.join(&g.all);
                    a.dead = g.dead || !g.live && !g.skip;
                }
            }
            Event::Loop { literal } => a.loops.push(Loop { mark: a.log.len(), literal, ..Loop::default() }),
            Event::Body => {
                let end = (!a.dead).then_some(a.log.len());
                if let Some(l) = a.loops.last_mut() {
                    l.cond = end.filter(|_| !l.literal);
                }
            }
            Event::Looped => return self.looped(),
            Event::Exits => a.exits.push((a.log.len(), None)),
            Event::Exited => {
                if let Some((mark, left)) = a.exits.pop() {
                    if a.dead {
                        a.undo(mark);
                        a.dead = left.is_none();
                    }
                    a.join(&left.unwrap_or_default());
                }
            }
            Event::Stop => a.dead = true,
            Event::Jump(j) => {
                if !a.dead && a.jump(j).is_none() {
                    return Err(self.err(Rule::V21, "a jump out of no loop or `Exits` walked"));
                }
                a.dead = true;
            }
        }
        Ok(())
    }

    /// A loop left: its back edge checked against the uses in it, and past
    /// it the writes of the paths that leave it.
    fn looped(&mut self) -> R<()> {
        let a = &mut self.aliased;
        let Some(mut l) = a.loops.pop() else { return Err(self.err(Rule::V21, "a loop left, none walked")) };
        let mut back = (!a.dead).then(|| a.since(l.mark));
        if let Some(c) = &l.cont {
            add(back.get_or_insert_default(), c);
        }
        let mut out = l.cond.map_or_else(Vec::new, |end| a.between(l.mark, end));
        let reached = l.cond.is_some() || l.brk.is_some();
        add(&mut out, &l.brk.take().unwrap_or_default());
        if let Some(back) = &back {
            for (k, p, at) in back {
                if l.uses.iter().any(|(j, u)| j == k && !disjoint(u, p)) {
                    let l = a.locals[*k].0;
                    let msg = format!("the alias {l} used in a loop that then writes a place it names not through it");
                    let e = self.err(Rule::V21, msg);
                    return Err(super::VerifyError { span: at.or(e.span), ..e });
                }
            }
            for &(t, j) in &l.outs {
                add(a.loops[t].sum(j).get_or_insert_default(), back);
            }
            add(&mut out, back);
        }
        a.undo(l.mark);
        if reached {
            a.join(&out);
        }
        a.dead = !reached;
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
        let path = Path::of_place(&self.aliases, p);
        // Named once: a second `Alias` is rejected first (`V::stmt`), a loop walked once.
        // One with no use is no alias any write looks at.
        if a.left[k] > 0 {
            let ks = a.roots.entry(path.root).or_default();
            ks.insert(ks.partition_point(|&j| j < k), k);
        }
        // Of none remembered yet: only one named is.
        a.named[k] = Named { path: Some(path), via: a.slot(p.root()), depth: a.loops.len() };
    }

    /// Before the parts of a `Field` or an `Index` of place `path`: of the
    /// outermost, the place of the use its root is.
    pub(super) fn alias_chain(&mut self, path: impl FnOnce(&crate::alias::Table) -> Option<Path>) {
        let a = &mut self.aliased;
        if !a.lost.is_empty() && a.chain.is_none() {
            a.chain = path(&self.aliases);
        }
    }

    /// A use of `l`, at the place of its chain or else its whole place: of
    /// an alias, reached, at no place remembered; in a loop its `Alias` is
    /// not in, a use of that loop. Its last use forgets it, there or when
    /// the outermost loop its `Alias` is not in is left.
    pub(super) fn alias_used(&mut self, l: LocalId) -> R<()> {
        let chain = self.aliased.chain.take();
        let Some(k) = self.aliased.slot(l) else { return Ok(()) };
        let a = &mut self.aliased;
        let (depth, dead) = (a.named[k].depth, a.dead);
        if let (false, Some(at)) = (dead, chain.or_else(|| a.named[k].path.clone())) {
            if a.lost[k].iter().any(|w| !disjoint(w, &at)) {
                let msg = format!("the alias {} used after a place it names was written not through it", l.0);
                return Err(self.err(Rule::V21, msg));
            }
            let n = a.loops.len();
            if let Some(inner) = a.loops.last_mut().filter(|_| depth < n)
                && !inner.uses.contains(&(k, at.clone()))
            {
                inner.uses.push((k, at));
            }
        }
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

    /// The write of place `p` of an assignment.
    pub(super) fn alias_assigned(&mut self, p: &Place) -> R<()> {
        if self.aliased.lost.is_empty() {
            return Ok(());
        }
        self.alias_write(p.root(), &Path::of_place(&self.aliases, p));
        Ok(())
    }

    /// The places the `inout` arguments of call `e` write, by the table the
    /// normalization read ([`crate::writes::Writes::call`]), written once it
    /// has evaluated all its arguments ([`V::alias_written`]).
    pub(super) fn alias_call(&mut self, e: &Expr) {
        if self.aliased.lost.is_empty() {
            return;
        }
        let pending = &mut self.aliased.pending;
        self.m.writes.call(e, &self.aliases, &mut |p, path| pending.extend(p.place_root().map(|root| (root, path))));
    }

    /// Of the call being walked, the places its `inout` arguments write,
    /// those after `mark`.
    pub(super) fn alias_written(&mut self, mark: usize) -> R<()> {
        for (root, path) in self.aliased.pending.split_off(mark) {
            self.alias_write(root, &path);
        }
        Ok(())
    }

    /// A write of `path` through the root `root`, reached: an alias it is
    /// not through, of a place that may overlap (of the same root), is lost.
    fn alias_write(&mut self, root: LocalId, path: &Path) {
        let (a, at) = (&mut self.aliased, self.at);
        if a.dead {
            return;
        }
        for i in 0..a.roots.get(&path.root).map_or(0, Vec::len) {
            let k = a.roots[&path.root][i];
            let Some(named) = a.named[k].path.as_ref() else { continue };
            if !disjoint(named, path) && !a.through(root, k) {
                a.remember(k, path, at);
            }
        }
    }
}
