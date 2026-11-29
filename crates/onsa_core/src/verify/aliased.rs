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
//! used in it and then written in it at a place overlapping its place,
//! would be used lost in its next turn. The walk does not tell the code no
//! path reaches (after a `Return` or a `Break`) from the rest.
//! O(nodes × aliases × the places remembered); of a function with no alias,
//! the state is empty and no path is made.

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
    /// By alias: the places that may overlap its place written not through
    /// it since its `Alias`.
    lost: Vec<Vec<Path>>,
    /// The place of the use the next local is the root of, made at the
    /// outermost `Field` or `Index` ([`V::alias_chain`]).
    chain: Option<Path>,
    /// The loops around the node, by number, and how many were opened.
    loops: Vec<u32>,
    opened: u32,
    /// The places the `inout` arguments of the calls being walked write,
    /// each with the root it is written through.
    pending: Vec<(LocalId, Path)>,
}

/// An alias, once its `Alias` is walked: the path of its place, the alias
/// at the root of that place, the depth of the loops at its `Alias`, and
/// the loop of that depth it was used in last.
#[derive(Clone, Default)]
struct Named {
    path: Option<Path>,
    via: Option<usize>,
    depth: usize,
    used_in: Option<u32>,
}

/// The arms of a node walked so far: the state before them, and what any
/// wrote.
pub(super) type Arms = Option<(Vec<Vec<Path>>, Vec<Vec<Path>>)>;

impl Aliased {
    /// The state of `f`: empty when it has no local of `LocalKind::Alias`.
    pub(super) fn of(f: &FnDef) -> Aliased {
        let mut a = Aliased::default();
        if f.locals.iter().any(|l| l.kind != LocalKind::Value) {
            for (i, l) in f.locals.iter().enumerate() {
                let alias = l.kind != LocalKind::Value;
                a.slot.push(alias.then_some(a.locals.len()));
                if alias {
                    a.locals.push(LocalId(i as u32));
                }
            }
            let n = a.locals.len();
            (a.named, a.lost) = (vec![Named::default(); n], vec![Vec::new(); n]);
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
            (Eval::Conditional, Some((start, _))) => self.lost.clone_from(start),
            (Eval::Conditional, None) => *arms = Some((self.lost.clone(), self.lost.clone())),
            (Eval::Always | Eval::Loop | Eval::Observed, _) => {
                if let Some((_, all)) = arms.take() {
                    self.lost = all;
                }
            }
        }
    }

    /// After a child evaluated `eval`: an arm adds what it wrote.
    pub(super) fn armed(&mut self, eval: Eval, arms: &mut Arms) {
        if let (Eval::Conditional, Some((_, all))) = (eval, arms) {
            all.iter_mut().zip(&self.lost).for_each(|(a, l)| l.iter().for_each(|p| remember(a, p)));
        }
    }

    /// Where the places of the call being walked begin in `pending`.
    pub(super) fn mark(&self) -> usize {
        self.pending.len()
    }

    pub(super) fn enter(&mut self) {
        self.opened += 1;
        self.loops.push(self.opened);
    }

    pub(super) fn leave(&mut self) {
        self.loops.pop();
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
        let path = Some(Path::of_place(&self.aliases, p));
        a.named[k] = Named { path, via: a.slot(p.root()), depth: a.loops.len(), used_in: None };
        a.lost[k].clear();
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
    /// that loop is the one it was used in last.
    pub(super) fn alias_used(&mut self, l: LocalId) -> R<()> {
        let chain = self.aliased.chain.take();
        let Some(k) = self.aliased.slot(l) else { return Ok(()) };
        let at = chain.as_ref().or(self.aliased.named[k].path.as_ref());
        if at.is_some_and(|at| self.aliased.lost[k].iter().any(|w| !disjoint(w, at))) {
            let msg = format!("the alias {} used after a place it names was written not through it", l.0);
            return Err(self.err(Rule::V21, msg));
        }
        let a = &mut self.aliased;
        if let Some(&n) = a.loops.get(a.named[k].depth) {
            a.named[k].used_in = Some(n);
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
    /// through, of a place that may overlap, is lost, and one used before
    /// in a loop the write is in would be used lost in the next turn.
    fn alias_write(&mut self, root: LocalId, path: &Path) -> R<()> {
        let a = &mut self.aliased;
        for k in 0..a.named.len() {
            let Some(at) = a.named[k].path.as_ref() else { continue };
            if disjoint(at, path) || a.through(root, k) {
                continue;
            }
            remember(&mut a.lost[k], path);
            let Named { depth, used_in, .. } = a.named[k];
            if used_in.is_some() && used_in == a.loops.get(depth).copied() {
                let l = a.locals[k].0;
                let msg = format!("the alias {l} used in a loop that then writes a place it names not through it");
                return Err(self.err(Rule::V21, msg));
            }
        }
        Ok(())
    }
}

/// `p` among the places `list` remembers, once.
fn remember(list: &mut Vec<Path>, p: &Path) {
    if !list.contains(p) {
        list.push(p.clone());
    }
}
