//! The height of the storage of a local (§5.2, R-481, R-484, S-1118 (2)).
//!
//! The scopes are the blocks a backend opens ([`Scope::Opens`]); a block
//! expression does not end the life of the locals it declares
//! ([`Scope::Inline`]). The C backend opens two more, the right operand of
//! `&&`/`||` and the condition of a `while`; their value is a `Bool` and holds
//! no view.

use std::collections::BTreeSet;

use crate::ir::*;
use crate::walk::{Child, Part, Role, Scope, block_children, expr_children, place_children, stmt_children};

/// The locals of `f` stored at the function's level, ascending: those a
/// view out of a scope reads, those dropped out of the scope of their
/// `let` (a temporary named in an arm, W8-04 U4-2), and those declared in a
/// scope that a closure captures by address (H4, whether it leaves the
/// scope or not: V-32 checks it of each capture alone). A value leaves a scope as
/// the value of an arm, or assigned to a place whose root the scope does
/// not declare (a root with no `let`, a parameter or `__result`, is at the
/// function's level). Of the locals the value views ([`Storage::roots`]),
/// the ones the scope declares, at any depth. Linear in the body, times the
/// depth of the scopes. Not the local of the result, stored by the caller
/// (`FnDef::ret_local`, V-14).
pub(crate) fn hoisted(m: &Module, f: &FnDef) -> Vec<LocalId> {
    let Some(body) = &f.body else { return Vec::new() };
    let n = f.locals.len();
    let mut s = Storage {
        m,
        f,
        defs: vec![Vec::new(); n],
        memo: vec![None; n],
        depth: 0,
        declared: vec![0; n],
        exits: Vec::new(),
        aliases: crate::alias::table(f, &m.tys),
        open: Vec::new(),
        next: 0,
        scope: vec![0; n],
        out: BTreeSet::new(),
    };
    s.block(body, false);
    let mut out = std::mem::take(&mut s.out);
    for (v, inside) in std::mem::take(&mut s.exits) {
        let mut roots = BTreeSet::new();
        s.roots(v, &mut roots);
        out.extend(roots.into_iter().filter(|r| s.declared[r.0 as usize] >= inside));
    }
    out.into_iter().filter(|&l| Some(l) != f.result_local()).collect()
}

struct Storage<'a> {
    m: &'a Module,
    f: &'a FnDef,
    /// The values each local is given (its `let`, an assignment to it or a part of it).
    defs: Vec<Vec<&'a Expr>>,
    memo: Vec<Option<BTreeSet<LocalId>>>,
    depth: u32,
    /// The depth of the scope of each local's `let` (0: the function's level).
    declared: Vec<u32>,
    /// A value leaving a scope, and the least depth of a local inside it.
    exits: Vec<(&'a Expr, u32)>,
    /// An alias has no storage: of its uses, the root of its place is read.
    aliases: crate::alias::Table,
    /// The numbers of the scopes open (one more each scope), and of each
    /// local's `let`, the number of its scope (0: the function's level).
    open: Vec<u32>,
    next: u32,
    scope: Vec<u32>,
    /// The locals dropped out of the scope of their `let`, and those of a
    /// scope a closure captures by address.
    out: BTreeSet<LocalId>,
}

impl<'a> Storage<'a> {
    fn block(&mut self, b: &'a Block, scope: bool) {
        self.depth += u32::from(scope);
        if scope {
            self.next += 1;
            self.open.push(self.next);
        }
        block_children(b, Role::Read, &mut |p| match p {
            Part::Stmt(s) => self.stmt(s),
            Part::Value(v, _) => {
                self.expr(v);
                if scope {
                    self.exits.push((v, self.depth));
                }
            }
        });
        self.depth -= u32::from(scope);
        if scope {
            self.open.pop();
        }
    }

    /// The parts of `s`, then what it gives a local.
    fn stmt(&mut self, s: &'a Stmt) {
        stmt_children(s, &mut |c| self.child(c));
        match &s.kind {
            StmtKind::Let(l, e) => {
                self.declared[l.0 as usize] = self.depth;
                self.scope[l.0 as usize] = self.open.last().copied().unwrap_or_default();
                self.defs[l.0 as usize].push(e);
            }
            StmtKind::Drop { place, .. } => {
                let root = self.root(place.root());
                let n = self.scope[root.0 as usize];
                if n != 0 && !self.open.contains(&n) {
                    self.out.insert(root);
                }
            }
            StmtKind::Assign(p, e) => {
                let root = self.root(p.root()).0 as usize;
                self.defs[root].push(e);
                self.exits.push((e, self.declared[root] + 1));
            }
            StmtKind::Alias(..)
            | StmtKind::Expr(_)
            | StmtKind::If(..)
            | StmtKind::While(..)
            | StmtKind::ForRange { .. }
            | StmtKind::Break(_)
            | StmtKind::Continue(_)
            | StmtKind::Return(_)
            | StmtKind::Leave(_) => {}
        }
    }

    fn child(&mut self, c: Child<'a>) {
        match c {
            Child::Expr(x, ..) => self.expr(x),
            Child::Block(b, scope, _) => self.block(b, scope == Scope::Opens),
            Child::Place(p, role) => place_children(p, role, &mut |c| self.child(c)),
        }
    }

    fn expr(&mut self, e: &'a Expr) {
        expr_children(e, &mut |c| self.child(c));
        if let ExprKind::Closure { caps, .. } = &e.kind {
            for c in caps.iter().filter(|c| Mode::Borrow.by_address(&self.m.tys, c.ty)) {
                let root = c.place_root().map(|l| self.root(l));
                self.out.extend(root.filter(|r| self.declared[r.0 as usize] > 0));
            }
        }
    }

    /// The locals whose storage the value of `e` may view: none when its type
    /// holds no view; of `span(p)`, the root `r` of `p` and the roots of `r`
    /// (`s[0]` of a `Span` local `s` views what `s` views); of a local, the
    /// roots of the values it is given; of an `if`, a `match` or a block, the
    /// roots of their values; of anything else, of its parts.
    fn roots(&mut self, e: &'a Expr, out: &mut BTreeSet<LocalId>) {
        if !self.views(e.ty) {
            return;
        }
        match &e.kind {
            ExprKind::SpanOf(p) => {
                if let Some(r) = p.as_place().map(|p| self.root(p.root())) {
                    out.insert(r);
                    self.local(r, out);
                }
            }
            ExprKind::Local(l) => self.local(self.root(*l), out),
            ExprKind::Move(p) | ExprKind::Dup(p) => self.local(self.root(p.root()), out),
            _ => {
                if let ExprKind::Exits { arms } = &e.kind {
                    return crate::walk::leaving(arms, &mut |b| {
                        crate::walk::left(b).into_iter().for_each(|v| self.roots(v, out))
                    });
                }
                let values_only = matches!(e.kind, ExprKind::IfExpr { .. } | ExprKind::Switch { .. });
                expr_children(e, &mut |c| match c {
                    Child::Expr(x, ..) if !values_only => self.roots(x, out),
                    Child::Expr(..) | Child::Place(..) => {}
                    Child::Block(b, ..) => b.value.iter().for_each(|v| self.roots(v, out)),
                });
            }
        }
    }

    /// The roots of the values of local `l`, once; none while they are being
    /// found. A local that holds a view is given one value, by its `let`
    /// (§5.3): the chain has no cycle, and no partial result is kept.
    fn local(&mut self, l: LocalId, out: &mut BTreeSet<LocalId>) {
        let (i, f) = (l.0 as usize, self.f);
        if !self.views(f.locals[i].ty) {
            return;
        }
        if let Some(set) = &self.memo[i] {
            return out.extend(set.iter().copied());
        }
        self.memo[i] = Some(BTreeSet::new());
        let mut set = BTreeSet::new();
        for v in self.defs[i].clone() {
            self.roots(v, &mut set);
        }
        out.extend(set.iter().copied());
        self.memo[i] = Some(set);
    }

    /// The root of the place `l` names, `l` itself but of an alias.
    fn root(&self, l: LocalId) -> LocalId {
        crate::alias::resolve(&self.aliases, &Place::Local(l)).root()
    }

    /// Whether a value of `t` holds a view ([`crate::layout::TyFacts::views`]).
    fn views(&self, t: CTy) -> bool {
        self.m.facts(t).views
    }
}

#[cfg(test)]
mod tests;
