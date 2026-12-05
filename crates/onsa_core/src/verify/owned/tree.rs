//! V-11, the parts of an owned local a path of which is moved or dropped
//! (W8-04 U6-3, decision 1): its tree ([`Tree`]), apart from the planes of
//! the states, joined part by part; the facts of its tags are written to it
//! ([`V::tree_of`], [`V::exclude`]), and whether a leaf to drop of it is
//! live is read on its type ([`V::live`]); a use of it sees it so
//! ([`V::path_seen`], [`V::dead_seen`]), and a `Move` or a `Drop` of a
//! path makes it ([`V::owned_parted`]).

use super::super::{R, V};
use super::{DEAD, EACH, Fact, GONE, LIVE, OPAQUE, PART, PLANES, St, THRU};
use crate::ir::*;
use crate::paths::Step;

/// A leaf of a tree is live, gone (moved or dropped).
const L: u8 = 1;
const G: u8 = 2;

/// The parts of the owned local `n`: by path (no `Index`), the states of
/// the leaves under it (`L`, `G`, none: of a variant a fact leaves out),
/// of the longest path written of a part; the path of the root is written.
#[derive(Clone, PartialEq)]
pub(super) struct Tree {
    pub(super) n: usize,
    at: Vec<(Vec<Step>, u8)>,
}

impl Tree {
    /// Of the local `n`, each part of the states `s`.
    pub(super) fn whole(n: usize, s: u8) -> Tree {
        Tree { n, at: vec![(Vec::new(), s)] }
    }

    /// The states of the part `q`: of the longest path written of it.
    pub(super) fn of(&self, q: &[Step]) -> u8 {
        self.at.iter().filter(|(p, _)| q.starts_with(p)).max_by_key(|(p, _)| p.len()).map_or(0, |x| x.1)
    }

    /// The states of the part `q` and of those under it.
    pub(super) fn under(&self, q: &[Step]) -> u8 {
        self.at.iter().filter(|(p, _)| p.starts_with(q)).fold(self.of(q), |s, x| s | x.1)
    }

    /// The part `q` and those under it of the states `s`.
    pub(super) fn set(&mut self, q: &[Step], s: u8) {
        self.at.retain(|(p, _)| !p.starts_with(q));
        self.at.push((q.to_vec(), s));
    }

    /// Joined to `o`, part by part (O(E²) of E paths written, a few).
    pub(super) fn or(&mut self, o: &Tree) {
        if *self == *o {
            return;
        }
        let more: Vec<(Vec<Step>, u8)> = (o.at.iter().filter(|(p, _)| !self.at.iter().any(|x| x.0 == *p)))
            .map(|(p, _)| (p.clone(), self.of(p) | o.of(p)))
            .collect();
        self.at.iter_mut().for_each(|(p, s)| *s |= o.of(p));
        self.at.extend(more);
    }
}

impl V<'_> {
    fn kept_ty(&self, n: usize) -> CTy {
        self.f.map_or(Types::UNIT, |f| f.locals[self.owned.kept[n].local.0 as usize].ty)
    }

    /// Whether a leaf to drop of `t` is live: down its type, past the parts
    /// that hold none ([`super::leaves`]), to the paths written; on a stack.
    pub(super) fn live(&self, t: &Tree) -> bool {
        let mut stack = vec![(self.kept_ty(t.n), Vec::new(), t.of(&[]))];
        while let Some((ty, path, s)) = stack.pop() {
            if !self.owned.leaves[ty.index()] {
                continue;
            }
            if !t.at.iter().any(|(p, _)| p.len() > path.len() && p.starts_with(&path)) {
                if s & L != 0 {
                    return true;
                }
                continue;
            }
            self.parts().each(ty, &mut |step, p| {
                let q = [&path[..], &[step]].concat();
                let s = t.at.iter().find(|x| x.0 == q).map_or(s, |x| x.1);
                stack.push((p, q, s));
            });
        }
        false
    }

    /// The tree of the owned local `n` live whole, of its facts ([`V::exclude`]).
    pub(super) fn tree_of(&self, n: usize) -> Tree {
        let mut t = Tree::whole(n, L);
        let facts = &self.owned.now.facts;
        let from = facts.partition_point(|f| f.n < n);
        facts[from..].iter().take_while(|f| f.n == n).for_each(|f| self.exclude(&mut t, f));
        t
    }

    /// Of the fact `f`, the parts of each variant it leaves out of no state, in `t`.
    pub(super) fn exclude(&self, t: &mut Tree, f: &Fact) {
        let mut ty = self.kept_ty(f.n);
        for &step in &f.steps {
            let Ok(next) = self.parts().step(ty, step) else { return };
            ty = next;
        }
        let TyKind::Enum(id) = self.m.tys.kind(ty) else { return };
        let TypeDefKind::Enum { variants } = &self.m.ty(*id).kind else { return };
        for (k, (_, fields)) in (0..).zip(variants).filter(|(k, _)| f.tags.binary_search(k).is_err()) {
            for i in 0..fields.len() as u32 {
                t.set(&[&f.steps[..], &[Step::Payload(k, i)]].concat(), 0);
            }
        }
    }

    /// Decision 2: the owned local `n` `what` (defined by a `let`, assigned
    /// whole) is not live, nor of a tree of a leaf to drop live; of the
    /// head of a loop, sent, its tree read there ([`V::owned_looped`]).
    pub(super) fn require_dead(&mut self, n: usize, what: &'static str) -> R<()> {
        self.require_as(n, self.dead_seen(&self.owned.now, n), DEAD | PART, what)
    }

    /// The states of `n` in `st`, its tree read as a leak is: live if a leaf
    /// to drop of it is, else gone.
    pub(super) fn dead_seen(&self, st: &St, n: usize) -> u8 {
        let s = st.get(n);
        match st.tree(n) {
            Some(t) if s & PART != 0 => s & !PART | if self.live(t) { LIVE } else { GONE },
            _ => s,
        }
    }

    /// The states of `n` as a use of its path `q` sees them, its tree read:
    /// gone where a part of `q`, it or one above or under it, is gone.
    pub(super) fn path_seen(&self, n: usize, q: &[Step]) -> u8 {
        let (s, now) = (self.owned.now.get(n), &self.owned.now);
        match now.tree(n) {
            Some(t) if s & PART != 0 => s & !PART | if t.under(q) & G != 0 { GONE } else { LIVE },
            _ => s,
        }
    }

    /// Of the locals of `mask` (a bit by local), the first live in `st`, or
    /// of a tree of a leaf to drop live ([`V::dead_seen`]).
    pub(super) fn leaked(&self, st: &St, mask: &[u64]) -> Option<usize> {
        let w = st.p.len() / PLANES;
        let part = PART.trailing_zeros() as usize * w;
        for (j, &m) in mask.iter().enumerate() {
            let mut bits = (st.p[j] | st.p[part + j]) & m;
            while bits != 0 {
                let n = j * 64 + bits.trailing_zeros() as usize;
                if self.dead_seen(st, n) & LIVE != 0 {
                    return Some(n);
                }
                bits &= bits - 1;
            }
        }
        None
    }

    /// Of a `Move` or a `Drop` (not of an overwrite) of the path `q` of the
    /// owned local `n`, `what`, the state past it: of an element of the
    /// variable of the `for` `each` around, `EACH`, the loop marked; of
    /// another index, refused (decision 1: none is lowered, U8); opaque or of
    /// the head of a loop, opaque (decision 1 and 6, U6-4); else `PART`, its
    /// tree made of its facts where it is live, joined to the one there, `q`
    /// and under it gone.
    pub(super) fn owned_parted(&mut self, n: usize, each: Option<usize>, q: &[Step], what: &str) -> R<u8> {
        if let Some(t) = each {
            let marked = &mut self.owned.loops[t].each;
            if !marked.contains(&n) {
                marked.push(n);
            }
            return Ok(EACH);
        }
        if q.contains(&Step::Index) {
            return self.owned_err(n, what, "on an index not of the variable of a `for`").map(|_| 0);
        }
        let s = self.owned.now.get(n);
        if s & (OPAQUE | THRU) != 0 {
            return Ok(OPAQUE);
        }
        let mut t = match (s & LIVE != 0, self.owned.now.tree(n)) {
            (true, Some(h)) => {
                let mut t = self.tree_of(n);
                t.or(h);
                t
            }
            (true, None) => self.tree_of(n),
            (false, h) => h.cloned().unwrap_or_else(|| Tree::whole(n, 0)),
        };
        t.set(q, G);
        self.owned.now.put_tree(t);
        Ok(PART)
    }
}
