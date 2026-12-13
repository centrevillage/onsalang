//! The places the locals of `LocalKind::Alias` name (`StmtKind::Alias`):
//! a use of one is a use of its place, so where roots and projections are
//! compared it is replaced by that place first ([`resolve`]). The lowering,
//! the normalization and the verifier read the one table of a function
//! ([`table`], D-15). The verifier's has the views too: what an `inout`
//! argument writes through a `Let` of a view (the normalization takes
//! `inout xs.slice(0, n)` to one) is the places it views ([`written`]).

use std::collections::HashMap;

use crate::ir::{CTy, Expr, ExprKind, FnDef, LocalId, Place, Stmt, StmtKind, Types};
use crate::paths::{self, Path};
use crate::prim::Prim;
use crate::walk::{
    Child, Eval, Of, Part, PlaceRole, Role, Scope, block_children, expr_children, place_children, stmt_children,
    written_places,
};

/// By local of `LocalKind::Alias`: the place its `Alias` statement names,
/// itself resolved, so the root of each is no alias. By local of a `Let` of
/// a view (of a type that holds one): its value, of the forms of
/// [`written_places`] but no place ([`written`]); what it views
/// ([`Table::views`]). By local: the number of its uses ([`Table::uses`]).
#[derive(Debug, Default, Clone)]
pub struct Table(HashMap<LocalId, Place>, HashMap<LocalId, Expr>, HashMap<LocalId, Viewed>, Vec<u32>);

/// What a local of a view views: the places, each once, at most [`MOST`],
/// or `[None]` (of no known place). No root is a local of a view the table
/// defines: its places are taken instead, so no local is walked again.
/// Whether its value is a span ([`span`]).
#[derive(Debug, Clone)]
struct Viewed(Vec<Option<Path>>, bool);

/// More places than this a local of a view views are of no known place (as
/// `writes::MOST`).
const MOST: usize = 8;

impl Table {
    /// Of local `l`, a span of one place, the path of that place (C4b3,
    /// memo 2.5): what a step of it is a step of.
    pub fn viewed(&self, l: LocalId) -> Option<&Path> {
        match self.2.get(&l) {
            Some(Viewed(places, true)) => places.first().filter(|_| places.len() == 1)?.as_ref(),
            _ => None,
        }
    }

    /// Of local `l`, a view the table defines (no parameter), the places it
    /// views: what a path whose root it is reads (`paths::resolved`).
    pub fn views(&self, l: LocalId) -> Option<&[Option<Path>]> {
        self.2.get(&l).map(|v| &v.0[..])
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

    /// Statement `s` defined, of `views`: an `Alias`, and a `Let` of a type
    /// that holds a view, its value walked once (`paths::tails`, a `Let`
    /// again makes it anew). The walk of the table and the normalization, of
    /// each statement it puts out, record so (D-15).
    pub fn record(&mut self, s: &Stmt, tys: &Types, views: &dyn Fn(CTy) -> bool) {
        match &s.kind {
            StmtKind::Alias(l, p) => _ = self.0.insert(*l, resolve(self, p)),
            StmtKind::Let(l, e) if views(e.ty) => {
                let mut places = Vec::new();
                paths::tails(self, e, &mut Vec::new(), tys, views, &mut |p| {
                    if places.len() <= MOST && !places.contains(&p) {
                        places.push(p)
                    }
                });
                if places.len() > MOST || places.contains(&None) {
                    places = vec![None];
                }
                self.2.insert(*l, Viewed(places, span(e)));
                match e.as_place().is_none() && written_places(e, &mut |_| {}) {
                    true => _ = self.1.insert(*l, e.clone()),
                    false => _ = self.1.remove(l),
                }
            }
            _ => {}
        }
    }
}

/// The table of `f`, of its `Alias` statements in the order of the walk
/// (one defines an alias before its uses, V-04): a function with no local
/// of `LocalKind::Alias` is not walked.
pub fn table(f: &FnDef, tys: &Types) -> Table {
    with_views(f, tys, &|_| false)
}

/// The table of `f` and its views, of the locals of a type `views` says
/// holds a view; a function with neither is not walked.
pub fn with_views(f: &FnDef, tys: &Types, views: &dyn Fn(CTy) -> bool) -> Table {
    type View<'a> = (&'a Types, &'a dyn Fn(CTy) -> bool);
    fn child(t: &mut Table, c: Child<'_>, view: View<'_>) {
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
    fn expr(t: &mut Table, x: &Expr, view: View<'_>) {
        if let ExprKind::Local(l) = x.kind {
            t.used(l);
        }
        expr_children(x, &mut |c| child(t, c, view))
    }
    fn stmt(t: &mut Table, s: &Stmt, view: View<'_>) {
        stmt_children(s, &mut |c| child(t, c, view));
        t.record(s, view.0, view.1);
    }
    let mut t = Table::default();
    let any = f.locals.iter().any(|l| !l.kind.holds_value() || views(l.ty));
    if let Some(b) = f.body.as_ref().filter(|_| any) {
        t.3 = vec![0; f.locals.len()];
        child(&mut t, Child::Block(b, Scope::Opens, Eval::Always), (tys, views));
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

/// What a node writes ([`wrote`]), each place as written (not resolved).
#[derive(Debug, Clone, Copy)]
pub enum Wrote<'a> {
    /// The local of a `Let`, whole.
    Let(LocalId),
    /// A place assigned.
    Place(&'a Place),
    /// A place an `inout` argument writes ([`written`]), an expression that is one.
    Arg(&'a Expr),
    /// An `inout` argument of no form that writes places: of no place known.
    Opaque,
}

/// What `of` writes, each given to `each`, the one reading of V-11 and of
/// the facts of the intervals (D-15): of its child `c` ([`child_wrote`]);
/// past its children (`None`), the local of a `Let`. Of a place, none: its
/// parent writes it whole.
pub fn wrote<'a>(t: &'a Table, of: Of<'a>, c: Option<&Child<'a>>, each: &mut dyn FnMut(Wrote<'a>)) {
    match (of, c) {
        (Of::Stmt(Stmt { kind: StmtKind::Let(l, _), .. }), None) => each(Wrote::Let(*l)),
        // W9-09 probe (2): the place of an assignment is written at the end of the statement, past its value.
        (Of::Stmt(Stmt { kind: StmtKind::Assign(p, _), .. }), None) => each(Wrote::Place(p)),
        (Of::Place, _) | (_, None) => {}
        (_, Some(c)) => child_wrote(t, c, each),
    }
}

/// What the child `c` of a node not a place writes ([`wrote`]): a place
/// assigned, the places an `inout` argument writes ([`written`], through the
/// views of `t`). A `Move` and a `Drop` end a value of a type not Copy, which
/// an assignment or a `Let` makes again: none.
pub fn child_wrote<'a>(t: &'a Table, c: &Child<'a>, each: &mut dyn FnMut(Wrote<'a>)) {
    match *c {
        // W9-09 probe (2): written past the value, at the end of its statement ([`wrote`]).
        Child::Place(_, PlaceRole::Write) => {}
        Child::Expr(x, _, Role::Inout) => {
            if !written(t, x, &mut |p| each(Wrote::Arg(p))) {
                each(Wrote::Opaque)
            }
        }
        _ => {}
    }
}

/// `p` with its root replaced by the place it names, when it is an alias
/// of `t` (`r[0]` of `Alias(r, g[i])` is `g[i][0]`).
/// A `Pick` the root names is put at the top, a step under it taken to each
/// alt (`r.0` of `Alias(r, pick(c; a, b))` is `pick(c; a.0, b.0)`): the
/// place is the union of the alts (V-21, V-35).
pub fn resolve(t: &Table, p: &Place) -> Place {
    match p {
        Place::Local(l) => t.0.get(l).cloned().unwrap_or(Place::Local(*l)),
        Place::Field(b, i) => under(resolve(t, b), &|b| Place::Field(Box::new(b), *i)),
        Place::Index(b, i, at, bounds) => under(resolve(t, b), &|b| Place::Index(Box::new(b), i.clone(), *at, *bounds)),
        Place::Payload(b, tag, i) => under(resolve(t, b), &|b| Place::Payload(Box::new(b), *tag, *i)),
        Place::Pick { choice, alts } => {
            Place::Pick { choice: choice.clone(), alts: alts.iter().map(|a| resolve(t, a)).collect() }
        }
    }
}

/// The step `step` of `b`, under each alt of a `Pick`.
fn under(b: Place, step: &dyn Fn(Place) -> Place) -> Place {
    match b {
        Place::Pick { choice, alts } => {
            Place::Pick { choice, alts: alts.into_iter().map(|a| under(a, step)).collect() }
        }
        b => step(b),
    }
}
