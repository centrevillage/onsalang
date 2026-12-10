//! V-11, the facts of the tags (W8-04 U6-1, decision 3): an arm of a
//! `Switch`, of an `If` of a test of a tag, a payload read, each says what
//! tags a place of an owned local may hold ([`Fact`]); of no leaf to drop
//! on them ([`V::held`]), the local is opaque.

use std::rc::Rc;

use super::super::V;
use crate::ir::*;
use crate::paths::{Path, Step};
use crate::walk::Of;

/// A fact of the tags (W8-04 U6-1, decision 3): the place of the owned
/// local `n` of the steps `steps` (no `Index`) holds one of the tags `tags`
/// (sorted), of the `all` its enum has. A path that tests a tag or reads a
/// payload adds one; a write of the root clears those of it, and the head
/// of a loop those of a root written in it (`written.rs`); a join keeps
/// one of every path, of their tags.
#[derive(Clone)]
pub(super) struct Fact {
    pub(super) n: usize,
    pub(super) steps: Vec<Step>,
    pub(super) tags: Vec<u32>,
    pub(super) all: usize,
}

/// An atom of a tag, `tag(q) == k`: `q` and `k`.
fn tag_atom(e: &Expr) -> Option<(&Expr, u32)> {
    let ExprKind::Cmp { op: CmpOp::Eq, lhs, rhs } = &e.kind else { return None };
    match (&lhs.kind, &rhs.kind) {
        (ExprKind::Tag(q), ExprKind::Lit(Lit::Int(k))) | (ExprKind::Lit(Lit::Int(k)), ExprKind::Tag(q)) => {
            u32::try_from(*k).ok().map(|k| (&**q, k))
        }
        _ => None,
    }
}

/// The facts `facts` of each place once: of a place twice, the tags of both.
fn meet(facts: Vec<(Path, CTy, Vec<u32>)>) -> Vec<(Path, CTy, Vec<u32>)> {
    let mut out: Vec<(Path, CTy, Vec<u32>)> = Vec::with_capacity(facts.len());
    for (path, ty, tags) in facts {
        match out.iter_mut().find(|o| o.0 == path) {
            Some(o) => o.2.retain(|t| tags.contains(t)),
            None => out.push((path, ty, tags)),
        }
    }
    out
}

/// Whether the facts `side` (of a side of a `||`, each place once) leave the
/// place `path` out: a payload on it `Payload(k, _)` of a place above it
/// whose fact holds no `k` (W8-06 R-588).
fn out_of(side: &[(Path, CTy, Vec<u32>)], path: &Path) -> bool {
    let above = |j: usize, k: u32| {
        side.iter().any(|s| s.0.root == path.root && s.0.steps == path.steps[..j] && !s.2.contains(&k))
    };
    path.steps.iter().enumerate().any(|(j, s)| matches!(*s, Step::Payload(k, _) if above(j, k)))
}

impl V<'_> {
    /// Of an arm of `of` (the `k`-th;
    /// [`Event::Arm`](super::super::scope::Event::Arm)), the facts: of a
    /// `Switch`, its tag, of its `default` those of no arm; of an `If` or
    /// an `IfExpr`, of its condition ([`V::owned_cond`]).
    pub(in crate::verify) fn owned_arm(&mut self, of: Of<'_>, k: usize) {
        if self.owned.kept.is_empty() {
            return;
        }
        match of {
            Of::Stmt(Stmt { kind: StmtKind::If(c, ..), .. }) => self.owned_cond(c, k == 0),
            Of::Expr(Expr { kind: ExprKind::IfExpr { cond, .. }, .. }) => self.owned_cond(cond, k == 0),
            Of::Expr(Expr { kind: ExprKind::Switch { scrutinee: x, arms, .. }, .. }) => {
                let mut taken: Vec<u32> = arms.iter().map(|a| a.0).collect();
                taken.sort_unstable();
                let keep = |t: u32| match arms.get(k) {
                    Some(a) => a.0 == t,
                    None => taken.binary_search(&t).is_err(),
                };
                // Of a `Pick` (its alias), the paths of its alts: no fact.
                if let Some(path) = Path::of_expr(&self.aliases, x).and_then(Path::one) {
                    self.owned_fact(&path, x.ty, &keep);
                }
            }
            _ => {}
        }
    }

    /// The facts of the condition `c` on its arm `then` or else: then,
    /// those it holds ([`V::held_tags`]); else, of a condition of one atom
    /// `tag(q) == k`, `q` holds another tag, and of one of more, each root
    /// of an atom of a tag in it is opaque (not known; the negation of a
    /// chain is left to later, decision 3).
    fn owned_cond(&mut self, c: &Expr, then: bool) {
        if then {
            for (path, ty, tags) in self.held_tags(c) {
                self.owned_fact(&path, ty, &|t| tags.contains(&t));
            }
            return;
        }
        let (mut stack, mut atoms) = (vec![c], Vec::new());
        while let Some(e) = stack.pop() {
            match &e.kind {
                ExprKind::Logic { lhs, rhs, .. } => stack.extend([&**rhs, &**lhs]),
                _ => atoms.extend(tag_atom(e)),
            }
        }
        let one = tag_atom(c).is_some();
        for (q, k) in atoms {
            let Some(paths) = Path::of_expr(&self.aliases, q) else { continue };
            let root = paths.first().map(|p| p.root);
            // Of a `Pick` (its alias), the paths of its alts: no fact, a root still made opaque.
            match (one, Path::one(paths)) {
                (true, Some(path)) => self.owned_fact(&path, q.ty, &|t| t != k),
                (false, _) => {
                    if let Some(n) = root.and_then(|r| self.owned_here(r)) {
                        self.owned_opaque(n);
                    }
                }
                (true, None) => {}
            }
        }
    }

    /// Where the condition `c` holds, the tags each place of an atom in it
    /// may hold, of its type (V-11): of an atom `tag(q) == k`, `k`; of
    /// `&&`, those of both sides (of a place twice, each, [`V::owned_fact`]
    /// keeping the tags of both); of `||`, their join: the places of both
    /// sides of the tags of either (as at a join of paths), and a place of
    /// one side the other leaves out ([`out_of`]: where it holds, the place
    /// is not there) of its tags; of another expression, none. Of a `Pick`
    /// (its alias), the paths of its alts, and of an `Index`: none. O(a²) of
    /// the `a` atoms of `c`.
    fn held_tags(&self, c: &Expr) -> Vec<(Path, CTy, Vec<u32>)> {
        match &c.kind {
            ExprKind::Logic { op: LogicOp::And, lhs, rhs } => [self.held_tags(lhs), self.held_tags(rhs)].concat(),
            ExprKind::Logic { op: LogicOp::Or, lhs, rhs } => {
                let (left, right) = (meet(self.held_tags(lhs)), meet(self.held_tags(rhs)));
                let mut join = Vec::with_capacity(left.len() + right.len());
                for (path, ty, mut tags) in left.iter().cloned() {
                    match right.iter().find(|r| r.0 == path) {
                        Some((.., more)) => tags.extend(more),
                        None if !out_of(&right, &path) => continue,
                        None => {}
                    }
                    join.push((path, ty, tags));
                }
                let alone = |r: &(Path, CTy, Vec<u32>)| !left.iter().any(|l| l.0 == r.0) && out_of(&left, &r.0);
                join.extend(right.iter().filter(|r| alone(r)).cloned());
                join
            }
            _ => {
                let Some((q, k)) = tag_atom(c) else { return Vec::new() };
                let path = Path::of_expr(&self.aliases, q).and_then(Path::one);
                path.filter(|p| !p.steps.contains(&Step::Index)).map(|p| (p, q.ty, vec![k])).into_iter().collect()
            }
        }
    }

    /// Of `path`, each payload on it a fact of its tag (`payload(q, k, _)`: `q` holds `k`).
    pub(in crate::verify) fn owned_implied(&mut self, path: &Path) {
        let Some(n) = self.owned_here(path.root).filter(|_| path.steps.iter().any(|s| matches!(s, Step::Payload(..))))
        else {
            return;
        };
        let mut ty = self.kept_ty(n);
        for (j, &step) in path.steps.iter().enumerate() {
            if let Step::Payload(k, _) = step {
                self.owned_fact(&Path { root: path.root, steps: path.steps[..j].to_vec() }, ty, &|t| t == k);
            }
            let Ok(next) = self.parts().step(ty, step) else { return };
            ty = next;
        }
    }

    /// The fact that the place `path` (of the enum `ty`) holds a tag of
    /// `keep`, joined to the one there; where it is of the root of an owned
    /// local and of no `Index`. Of no leaf to drop past it ([`V::held`]), the
    /// local is opaque; of a tree, it is written to it ([`V::exclude`]).
    pub(super) fn owned_fact(&mut self, path: &Path, ty: CTy, keep: &dyn Fn(u32) -> bool) {
        let Some(n) = self.owned_here(path.root).filter(|_| !path.steps.contains(&Step::Index)) else { return };
        let TyKind::Enum(id) = self.m.tys.kind(ty) else { return };
        let TypeDefKind::Enum { variants } = &self.m.ty(*id).kind else { return };
        let facts = Rc::make_mut(&mut self.owned.now.facts);
        let from = facts.partition_point(|f| f.n < n);
        let at = facts[from..].iter().take_while(|f| f.n == n).position(|f| f.steps == path.steps);
        let fact = match at {
            Some(i) => {
                Rc::make_mut(&mut facts[from + i]).tags.retain(|&t| keep(t));
                facts[from + i].clone()
            }
            None => {
                let tags: Vec<u32> = (0..variants.len() as u32).filter(|&t| keep(t)).collect();
                if tags.len() == variants.len() {
                    return;
                }
                let fact = Rc::new(Fact { n, steps: path.steps.clone(), tags, all: variants.len() });
                facts.insert(facts.partition_point(|f| f.n <= n), fact.clone());
                fact
            }
        };
        if let Some(mut t) = self.owned.now.tree(n).cloned() {
            self.exclude(&mut t, &fact);
            self.owned.now.put_tree(t);
        }
        if !self.held(n) {
            self.owned_opaque(n);
        }
    }

    /// Whether the owned local `n` holds a leaf to drop on its facts: of
    /// its type, a part under a variant a fact leaves out holds none.
    pub(super) fn held(&self, n: usize) -> bool {
        self.live(&self.tree_of(n))
    }
}
