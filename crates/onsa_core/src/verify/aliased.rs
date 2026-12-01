//! V-21, its second part: an alias `a` is not used (read, or the root of a
//! write through it) at a place that may overlap ([`paths::disjoint`]) one
//! written not through `a` (by an assignment or an `inout` argument) since
//! its `Alias`, as `a` names the place it evaluated before that write (of
//! a call, at the places the table of its callee says, R-538). The
//! place of a use is the outermost place it is the root of (`a[i].c` of
//! `alias a = g[j]` is at `g[j][i].c`), as sema sees it (E0702): a write
//! apart by a field (`g[0][0].d`) is no use of `a[i].c`.
//!
//! The state is of each alias, the places it remembers written (those that
//! may overlap its place, each once), on the one walk of `scope.rs`: the
//! arms of a node begin with the state before them, and past them an alias
//! remembers what any arm did. A loop is walked once: an alias of before it,
//! used in it and then written in it at a place overlapping the place of a
//! use in it, would be used lost in its next turn (as sema sees it, the
//! places of the uses in the loop, not the whole place). The walk does not
//! tell the code no path reaches (after a `Return` or a `Break`) from the
//! rest.
//! A write looks at the aliases of its root alone (`Aliased::roots`), as
//! others are of places apart, and of those the live ones: an alias leaves
//! `roots` at its last use (counted by `alias::Table::uses`), or, of one in
//! a loop its `Alias` is not in, when the walk leaves the outermost such
//! loop, as a write later in it is a write before the use of its next turn.
//! Forgotten, it is used nowhere after, so no error is lost. The arms undo
//! `lost` alone: an alias forgotten in one has no use in the next. So
//! O(nodes × the live aliases of a root × the places remembered or used in
//! the loop, each once); of a function with no alias, the state is empty
//! and no path is made.

use std::collections::HashMap;

use super::{R, Rule, V};
use crate::ir::*;
use crate::paths::{Path, disjoint};
use crate::walk::Eval;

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
    /// Each place remembered in `lost`, in order, by alias and position:
    /// undone to the mark of the arms (no copy of the state at an arm).
    log: Vec<(usize, usize)>,
    /// The place of the use the next local is the root of, made at the
    /// outermost `Field` or `Index` ([`V::alias_chain`]).
    chain: Option<Path>,
    /// The loops around the node, by number, and how many were opened.
    loops: Vec<u32>,
    opened: u32,
    /// By loop of `loops`: the aliases used last in it, forgotten when it is left.
    last: Vec<Vec<usize>>,
    /// The places the `inout` arguments of the calls being walked write,
    /// each with the root it is written through.
    pending: Vec<(LocalId, Path)>,
}

/// An alias, once its `Alias` is walked: the path of its place, the alias
/// at the root of that place, the depth of the loops at its `Alias`, the
/// loop of that depth it was used in last, and the places of its uses in
/// that loop (each once).
#[derive(Clone, Default)]
struct Named {
    path: Option<Path>,
    via: Option<usize>,
    depth: usize,
    used_in: Option<u32>,
    used_at: Vec<Path>,
}

/// The arms of a node walked so far: the mark of the state before them in
/// `log`, and what any wrote, by alias.
pub(super) type Arms = Option<(usize, Vec<(usize, Path)>)>;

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

    /// Before a child evaluated `eval`: the next arm begins from the state
    /// before the first; another child is past the arms, of their losses.
    pub(super) fn arm(&mut self, eval: Eval, arms: &mut Arms) {
        match (eval, &mut *arms) {
            (Eval::Conditional, Some((mark, _))) => self.undo(*mark),
            (Eval::Conditional, None) => *arms = Some((self.log.len(), Vec::new())),
            (Eval::Always | Eval::Loop | Eval::Observed, _) => {
                if let Some((mark, all)) = arms.take() {
                    self.undo(mark);
                    all.iter().for_each(|(k, p)| self.remember(*k, p));
                }
            }
        }
    }

    /// After a child evaluated `eval`: an arm adds what it wrote.
    pub(super) fn armed(&mut self, eval: Eval, arms: &mut Arms) {
        if let (Eval::Conditional, Some((mark, all))) = (eval, arms) {
            all.extend(self.log[*mark..].iter().map(|&(k, i)| (k, self.lost[k][i].clone())));
        }
    }

    /// The state as it was at `mark` of `log`.
    fn undo(&mut self, mark: usize) {
        for (k, _) in self.log.drain(mark..) {
            self.lost[k].pop();
        }
    }

    /// `p` among the places alias `k` remembers, once.
    fn remember(&mut self, k: usize, p: &Path) {
        if !self.lost[k].contains(p) {
            self.log.push((k, self.lost[k].len()));
            self.lost[k].push(p.clone());
        }
    }

    /// Where the places of the call being walked begin in `pending`.
    pub(super) fn mark(&self) -> usize {
        self.pending.len()
    }

    pub(super) fn enter(&mut self) {
        self.opened += 1;
        self.loops.push(self.opened);
        self.last.push(Vec::new());
    }

    pub(super) fn leave(&mut self) {
        self.loops.pop();
        for k in self.last.pop().unwrap_or_default() {
            self.forget(k);
        }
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

impl V<'_> {
    /// The `Alias` of `l`, of place `p`: not lost, and in the loops it is in.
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
        a.named[k] = Named { path: Some(path), via: a.slot(p.root()), depth: a.loops.len(), ..Named::default() };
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
    /// an alias, at no place remembered; in a loop its `Alias` is not in,
    /// that loop is the one it was used in last, and the place one of its
    /// uses there. Its last use forgets it, there or when that loop is left.
    pub(super) fn alias_used(&mut self, l: LocalId) -> R<()> {
        let chain = self.aliased.chain.take();
        let Some(k) = self.aliased.slot(l) else { return Ok(()) };
        let at = chain.as_ref().or(self.aliased.named[k].path.as_ref());
        if at.is_some_and(|at| self.aliased.lost[k].iter().any(|w| !disjoint(w, at))) {
            let msg = format!("the alias {} used after a place it names was written not through it", l.0);
            return Err(self.err(Rule::V21, msg));
        }
        let a = &mut self.aliased;
        let depth = a.named[k].depth;
        if let Some(&n) = a.loops.get(depth) {
            let named = &mut a.named[k];
            if named.used_in != Some(n) {
                (named.used_in, named.used_at) = (Some(n), Vec::new());
            }
            if let Some(at) = chain.or_else(|| named.path.clone())
                && !named.used_at.contains(&at)
            {
                named.used_at.push(at);
            }
        }
        let Some(left) = a.left[k].checked_sub(1) else {
            return Err(self.err(Rule::V21, format!("the alias {} used more often than counted", l.0)));
        };
        a.left[k] = left;
        if left == 0 {
            match a.last.get_mut(depth) {
                Some(last) => last.push(k),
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
        self.alias_write(p.root(), &Path::of_place(&self.aliases, p))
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
            self.alias_write(root, &path)?;
        }
        Ok(())
    }

    /// A write of `path` through the root `root`: an alias it is not
    /// through, of a place that may overlap (of the same root), is lost,
    /// and one used before in a loop the write is in, at a place that may
    /// overlap, would be used lost in the next turn.
    fn alias_write(&mut self, root: LocalId, path: &Path) -> R<()> {
        let a = &mut self.aliased;
        for i in 0..a.roots.get(&path.root).map_or(0, Vec::len) {
            let k = a.roots[&path.root][i];
            let Some(at) = a.named[k].path.as_ref() else { continue };
            if disjoint(at, path) || a.through(root, k) {
                continue;
            }
            a.remember(k, path);
            let Named { depth, used_in, ref used_at, .. } = a.named[k];
            if used_in.is_some() && used_in == a.loops.get(depth).copied() && used_at.iter().any(|u| !disjoint(u, path))
            {
                let l = a.locals[k].0;
                let msg = format!("the alias {l} used in a loop that then writes a place it names not through it");
                return Err(self.err(Rule::V21, msg));
            }
        }
        Ok(())
    }
}
