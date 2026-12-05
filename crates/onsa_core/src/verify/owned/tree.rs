//! V-11, the parts of an owned local a path of which is moved or dropped
//! (W8-04 U6-3, decision 1): its tree ([`Tree`]), apart from the planes of
//! the states, joined part by part; the facts of its tags are written to it
//! ([`V::tree_of`], [`V::exclude`]), and whether a leaf to drop of it is
//! live is read on its type ([`V::live`]); a use of it sees it so
//! ([`V::owned_path`], [`V::dead_seen`]), and a `Move` or a `Drop` of a
//! path makes it ([`V::owned_parted`]). Of a root that keeps the head of a
//! loop, a path is read on its base (U6-4, decision 6: [`V::based`]).

use super::super::{R, V};
use super::{DEAD, EACH, Fact, GONE, LIVE, OPAQUE, PART, PLANES, Sent, St, THRU, why};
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

/// The states of an owned local as a use of a path of it sees them
/// ([`V::based`]): `s` (no `THRU`), the tree of those `PART`; of a root that
/// keeps the head of a loop, the loop of its base and whether that holds a
/// tree (`from`).
pub(super) struct Based {
    s: u8,
    tree: Option<Tree>,
    from: Option<(usize, bool)>,
}

impl V<'_> {
    /// The type of the owned local `n`.
    pub(super) fn kept_ty(&self, n: usize) -> CTy {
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

    /// The tree of the owned local `n` live whole, of its facts ([`V::written`]).
    pub(super) fn tree_of(&self, n: usize) -> Tree {
        let mut t = Tree::whole(n, L);
        self.written(&mut t);
        t
    }

    /// The facts of its local where the walk is written to `t` ([`V::exclude`]).
    fn written(&self, t: &mut Tree) {
        let facts = &self.owned.now.facts;
        let (n, from) = (t.n, facts.partition_point(|f| f.n < t.n));
        facts[from..].iter().take_while(|f| f.n == n).for_each(|f| self.exclude(t, f));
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
        self.require_as(n, self.dead_seen(&self.owned.now, n), DEAD, what)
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

    /// The states of `n` in the head of a loop `st` as the requirement
    /// `allowed` sent to it sees them, its tree read: of one not live, as a
    /// leak is ([`V::dead_seen`]); of a `drop if_live` (`allowed` of `GONE`
    /// and `LIVE`, decision 6), gone where no leaf to drop is live, else a
    /// part it leaves live; of another, a part.
    pub(super) fn head_seen(&self, st: &St, n: usize, allowed: u8) -> u8 {
        let s = st.get(n);
        match st.tree(n) {
            Some(t) if s & PART != 0 && allowed & GONE != 0 => {
                s & !PART
                    | match (self.live(t), allowed & LIVE != 0) {
                        (false, _) => GONE,
                        (true, false) => LIVE,
                        (true, true) => PART,
                    }
            }
            _ => s,
        }
    }

    /// Decision 6: the owned local `n` as a use of a path of it sees it, of
    /// the states the paths left (not `THRU`) and of a root that keeps the
    /// head of a loop, of its base: the entries of the loops around, from
    /// the innermost to the first that keeps no head, their states (not
    /// `THRU`) and trees joined, the facts here written to those.
    pub(super) fn based(&self, n: usize) -> Based {
        let now = &self.owned.now;
        let s = now.get(n);
        let mut b = Based { s: s & !THRU, tree: now.tree(n).filter(|_| s & PART != 0).cloned(), from: None };
        let mut parted = false;
        for (i, f) in self.owned.loops.iter().enumerate().rev().filter(|_| s & THRU != 0) {
            let e = f.entry.get(n);
            if let Some(mut t) = f.entry.tree(n).filter(|_| e & PART != 0).cloned() {
                self.written(&mut t);
                match &mut b.tree {
                    Some(h) => h.or(&t),
                    None => b.tree = Some(t),
                }
            }
            (b.s, parted) = (b.s | e & !THRU, parted || e & PART != 0);
            if e & THRU == 0 {
                b.from = Some((i, parted));
                break;
            }
        }
        b
    }

    /// R2, decision 6: a use `what` of the path `q` of the owned local `n`,
    /// of a root whole in a state of `allowed`, as it sees it ([`V::based`],
    /// of a tree gone where a part of `q`, it or one above or under it, is
    /// gone), here; of a base gone or undefined, refused here. Of a base
    /// whole, the head of the loop is required in `allowed` (of no tree);
    /// of a base of a tree, each loop to it leaves the root as it was
    /// ([`super::Frame::fix`]).
    pub(super) fn owned_path(&mut self, n: usize, q: &[Step], allowed: u8, what: &'static str) -> R<()> {
        let b = self.based(n);
        let seen = match &b.tree {
            Some(t) if b.s & PART != 0 => b.s & !PART | if t.under(q) & G != 0 { GONE } else { LIVE },
            _ => b.s,
        };
        if let Some(why) = why(seen, allowed) {
            return self.owned_err(n, what, why);
        }
        let (at, loops) = (self.at, &mut self.owned.loops);
        match b.from {
            Some((i, true)) => loops[i..].iter_mut().for_each(|l| l.fix(n, at, what)),
            Some(_) => loops.last_mut().into_iter().for_each(|l| l.send(Sent { n, allowed, what, at, here: seen })),
            None => {}
        }
        Ok(())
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
    /// another index, refused (decision 1: none is lowered, U8); as the use
    /// sees it ([`V::based`]), opaque, opaque (decision 1); else `PART`, its
    /// tree made of its facts where it is live, joined to the one there (of
    /// the base too, decision 6), `q` and under it gone.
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
        let b = self.based(n);
        if b.s & OPAQUE != 0 {
            return Ok(OPAQUE);
        }
        let mut t = match (b.s & LIVE != 0, b.tree) {
            (true, Some(h)) => {
                let mut t = self.tree_of(n);
                t.or(&h);
                t
            }
            (true, None) => self.tree_of(n),
            (false, h) => h.unwrap_or_else(|| Tree::whole(n, 0)),
        };
        t.set(q, G);
        self.owned.now.put_tree(t);
        Ok(PART)
    }
}
