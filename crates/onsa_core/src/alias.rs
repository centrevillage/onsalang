//! The places the locals of `LocalKind::Alias` name (`StmtKind::Alias`):
//! a use of one is a use of its place, so where roots and projections are
//! compared it is replaced by that place first ([`resolve`]). The lowering,
//! the normalization and the verifier read the one table of a function
//! ([`table`], D-15). The verifier's has the views too: what an `inout`
//! argument writes through a `Let` of a view (the normalization takes
//! `inout xs.slice(0, n)` to one) is the places it views ([`written`]).

use std::collections::HashMap;

use crate::ir::{CTy, Expr, ExprKind, FnDef, LocalId, Place, Stmt, StmtKind};
use crate::paths::Path;
use crate::prim::Prim;
use crate::walk::{
    Child, Eval, Part, Role, Scope, block_children, expr_children, place_children, stmt_children, written_places,
};

/// By local of `LocalKind::Alias`: the place its `Alias` statement names,
/// itself resolved, so the root of each is no alias. By local of a `Let` of
/// a view (of a type that holds one, a value of the forms of
/// [`written_places`] but no place): its value; and of one that is a span
/// of one place ([`written`]), the path of that place ([`Table::viewed`]).
/// By local: the number of its uses ([`Table::uses`]). The parameters
/// ([`Table::param`]).
#[derive(Debug, Default)]
pub struct Table(HashMap<LocalId, Place>, HashMap<LocalId, Expr>, HashMap<LocalId, Path>, Vec<u32>, Vec<LocalId>);

impl Table {
    /// Of local `l`, a span of one place, the path of that place (C4b3,
    /// memo 2.5): what a step of it is a step of.
    pub fn viewed(&self, l: LocalId) -> Option<&Path> {
        self.2.get(&l)
    }

    /// The uses of local `l` in its function, each a node of `ExprKind::Local`
    /// or `Place::Local`, as the verifier walks them (V-21 forgets an alias
    /// once it has none left); of a function not walked, none.
    pub fn uses(&self, l: LocalId) -> u32 {
        self.3.get(l.0 as usize).copied().unwrap_or(0)
    }

    fn used(&mut self, l: LocalId) {
        if let Some(n) = self.3.get_mut(l.0 as usize) {
            *n += 1;
        }
    }

    /// Of local `l`, a `Let` of a view of the forms of [`written_places`] but
    /// no place, its value: the places it views ([`written`]).
    pub fn places(&self, l: LocalId) -> Option<&Expr> {
        self.1.get(&l)
    }

    /// Whether local `l` is a parameter of the function: a view of one is
    /// of its own place, which no other parameter views (`writes::Known`).
    pub fn param(&self, l: LocalId) -> bool {
        self.4.contains(&l)
    }

    /// The `Alias` of `l` to `p`, defined: the walk of the table, and the
    /// normalization of an `__r` it makes, read it ([`resolve`]).
    pub fn name(&mut self, l: LocalId, p: &Place) {
        self.0.insert(l, resolve(self, p));
    }

    /// The `Let` of `l`, of a type that holds a view, to `e`, defined: the
    /// walk of the table, and the normalization of a `__t` it makes.
    pub fn define(&mut self, l: LocalId, e: &Expr) {
        let mut places = Vec::new();
        let form = e.as_place().is_none() && written_places(e, &mut |p| places.push(p));
        // A view of a view is of its place already, one defined before its uses (V-04):
        // its path is taken, not walked again (no square of a chain of views).
        let one = match places[..] {
            [p] if form && span(e) => match &p.kind {
                ExprKind::Local(v) if self.1.contains_key(v) => self.2.get(v).cloned(),
                _ => Path::of_expr(self, p),
            },
            _ => None,
        };
        // A `Let` again of `l` makes it anew.
        match one {
            Some(p) => _ = self.2.insert(l, p),
            None => _ = self.2.remove(&l),
        }
        match form {
            true => _ = self.1.insert(l, e.clone()),
            false => _ = self.1.remove(&l),
        }
    }
}

/// The table of `f`, of its `Alias` statements in the order of the walk
/// (one defines an alias before its uses, V-04): a function with no local
/// of `LocalKind::Alias` is not walked.
pub fn table(f: &FnDef) -> Table {
    with_views(f, &|_| false)
}

/// The table of `f` and its views, of the locals of a type `views` says
/// holds a view; a function with neither is not walked.
pub fn with_views(f: &FnDef, views: &dyn Fn(CTy) -> bool) -> Table {
    fn child(t: &mut Table, c: Child<'_>, view: &dyn Fn(LocalId) -> bool) {
        match c {
            Child::Expr(x, ..) => expr(t, x, view),
            Child::Block(b, ..) => block_children(b, Role::Read, &mut |p| match p {
                Part::Stmt(s) => stmt(t, s, view),
                Part::Value(v, _) => expr(t, v, view),
            }),
            Child::Place(p, role) => {
                if let Place::Local(l) = p {
                    t.used(*l);
                }
                place_children(p, role, &mut |c| child(t, c, view))
            }
        }
    }
    fn expr(t: &mut Table, x: &Expr, view: &dyn Fn(LocalId) -> bool) {
        if let ExprKind::Local(l) = x.kind {
            t.used(l);
        }
        expr_children(x, &mut |c| child(t, c, view))
    }
    fn stmt(t: &mut Table, s: &Stmt, view: &dyn Fn(LocalId) -> bool) {
        stmt_children(s, &mut |c| child(t, c, view));
        match &s.kind {
            StmtKind::Alias(l, p) => t.name(*l, p),
            StmtKind::Let(l, e) if view(*l) => t.define(*l, e),
            _ => {}
        }
    }
    let mut t = Table { 4: f.params.iter().map(|p| p.local).collect(), ..Table::default() };
    let view = |l: LocalId| views(f.locals[l.0 as usize].ty);
    let any = f.locals.iter().any(|l| !l.kind.holds_value() || views(l.ty));
    if let Some(b) = f.body.as_ref().filter(|_| any) {
        t.3 = vec![0; f.locals.len()];
        child(&mut t, Child::Block(b, Scope::Opens, Eval::Always), &view);
    }
    t
}

/// Whether view `e` is a span, of type `Span` (of a span or a slice, as the
/// value of blocks), not a literal of views: a step of a local of it is a
/// step of the one place it views ([`Table::viewed`]). Of an `if` or a
/// `match` it is not, though each arm may be a span: the verifier (V-21)
/// does not see a write through a local of it, which the reads of the
/// normalization (`paths::outermost`, every arm) and the cases keep right.
fn span(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Block(b) => b.value.as_deref().is_some_and(span),
        ExprKind::SpanOf(_) | ExprKind::Prim { prim: Prim::Slice, .. } => true,
        _ => false,
    }
}

/// The places the `inout` argument `e` writes ([`written_places`]), given to
/// `f`, a local of a view of `t` as the places it views; whether `e` is of
/// the forms that write places.
pub fn written<'a>(t: &'a Table, e: &'a Expr, f: &mut dyn FnMut(&'a Expr)) -> bool {
    written_places(e, &mut |p| match &p.kind {
        ExprKind::Local(l) if t.1.contains_key(l) => _ = written(t, &t.1[l], f),
        _ => f(p),
    })
}

/// `p` with its root replaced by the place it names, when it is an alias
/// of `t` (`r[0]` of `Alias(r, g[i])` is `g[i][0]`).
pub fn resolve(t: &Table, p: &Place) -> Place {
    match p {
        Place::Local(l) => t.0.get(l).cloned().unwrap_or(Place::Local(*l)),
        Place::Field(b, i) => Place::Field(Box::new(resolve(t, b)), *i),
        Place::Index(b, i, at, bounds) => Place::Index(Box::new(resolve(t, b)), i.clone(), *at, *bounds),
        Place::Payload(b, tag, i) => Place::Payload(Box::new(resolve(t, b)), *tag, *i),
    }
}
