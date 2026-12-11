//! The walk of the stage on a function ([`module`]): the locals nothing
//! writes ([`fixed`]), and the indexes it proves below their length marked.

use super::Env;
use super::tables::tables;
use crate::effects::pure;
use crate::ir::*;
use crate::walk::{
    Child, ChildMut, Eval, Of, Part, PartMut, PlaceRole, Role, Scope, block_children, block_children_mut,
    expr_children, expr_children_mut, place_children, place_children_mut, stmt_children, stmt_children_mut,
    written_places,
};

/// By `LocalId` of `locals`: whether nothing in the body `b` writes the
/// local, at a root as written: no second `let`, assignment, `inout`
/// argument, `for` or alias written through (`LocalKind::Alias { write:
/// true }`, of the root of its place). Of a local of a `let`, its value
/// there is its value; the normalization keeps such a local an end of a
/// `for` (V-24), and this stage reads it at its `let` ([`Env::define`]).
pub(crate) fn fixed(b: &Block, locals: &[Local]) -> Vec<bool> {
    struct Scan<'l> {
        locals: &'l [Local],
        lets: Vec<u8>,
        written: Vec<bool>,
    }
    impl Scan<'_> {
        fn write(&mut self, l: LocalId) {
            if let Some(w) = self.written.get_mut(l.0 as usize) {
                *w = true;
            }
        }
        fn stmt(&mut self, s: &Stmt) {
            match &s.kind {
                StmtKind::Let(l, _) => {
                    if let Some(k) = self.lets.get_mut(l.0 as usize) {
                        *k = k.saturating_add(1);
                    }
                }
                StmtKind::Assign(p, _) => self.write(p.root()),
                StmtKind::ForRange { local, .. } => self.write(*local),
                StmtKind::Alias(l, p) => {
                    if self.locals.get(l.0 as usize).is_some_and(|l| l.kind == LocalKind::Alias { write: true }) {
                        self.write(p.root());
                    }
                }
                StmtKind::Expr(_)
                | StmtKind::If(..)
                | StmtKind::While(..)
                | StmtKind::Break(_)
                | StmtKind::Continue(_)
                | StmtKind::Return(_)
                | StmtKind::Leave(_)
                // Of a type not Copy: of no interval.
                | StmtKind::Drop { .. } => {}
            }
            stmt_children(s, &mut |c| self.child(c));
        }
        fn child(&mut self, c: Child<'_>) {
            match c {
                Child::Expr(x, _, role) => {
                    if role == Role::Inout {
                        written_places(x, &mut |p| p.place_root().into_iter().for_each(|l| self.write(l)));
                    }
                    expr_children(x, &mut |c| self.child(c));
                }
                Child::Block(b, ..) => block_children(b, Role::Read, &mut |p| match p {
                    Part::Stmt(s) => self.stmt(s),
                    Part::Value(v, role) => self.child(Child::Expr(v, Eval::Always, role)),
                }),
                Child::Place(p, role) => place_children(p, role, &mut |c| self.child(c)),
            }
        }
    }
    let n = locals.len();
    let mut scan = Scan { locals, lets: vec![0; n], written: vec![false; n] };
    scan.child(Child::Block(b, Scope::Opens, Eval::Always));
    scan.lets.iter().zip(&scan.written).map(|(&k, &w)| k <= 1 && !w).collect()
}

/// The checked indexes of an array that each function of `m` proves below
/// its length become `Known`; a statement of an expression that is pure
/// then, and was not before, is dropped (R-533: it was kept for the checks).
/// By function, the locals nothing writes ([`fixed`]), which the
/// normalization reads (what is dropped writes nothing).
pub fn module(m: &mut Module) -> Vec<Vec<bool>> {
    let tables = tables(m);
    let Module { tys, types, fns, .. } = m;
    let mut fixed = Vec::with_capacity(fns.len());
    for (i, f) in fns.iter_mut().enumerate() {
        let env = Env::new(Parts { tys, types }, &tables, Some((FnId(i as u32), f)), None);
        let mut mark = Mark { env, locals: &f.locals, marked: false };
        if let Some(b) = &mut f.body {
            mark.block(b);
        }
        fixed.push(mark.env.fixed);
    }
    fixed
}

/// The walk of [`module`] on a function, on the `&mut` lists of `walk.rs`:
/// it tells its [`Env`] what the verifier's walk tells its own, and marks an
/// index after its children.
struct Mark<'m> {
    env: Env<'m>,
    locals: &'m [Local],
    /// An index was marked since the statement began.
    marked: bool,
}

impl Mark<'_> {
    fn block(&mut self, b: &mut Block) {
        let mut dropped = Vec::new();
        block_children_mut(b, Role::Read, &mut |p| match p {
            PartMut::Stmt(s) => dropped.push(self.stmt(s)),
            PartMut::Value(v, _) => self.expr(v),
        });
        let mut drop = dropped.into_iter();
        b.stmts.retain(|_| !drop.next().unwrap_or(false));
    }

    /// The body of a `for` has its variable; a `let` or an `Alias` names past it.
    /// Whether `s` is to be dropped: an expression an index marked made pure
    /// (a checked index is not pure, so it was not).
    fn stmt(&mut self, s: &mut Stmt) -> bool {
        self.marked = false;
        let var = self.env.variable(Of::Stmt(s));
        stmt_children_mut(s, &mut |c| match c {
            ChildMut::Block(b, ..) => {
                let saved = var.and_then(|v| self.env.enter(v));
                self.block(b);
                self.env.leave(saved);
            }
            c @ (ChildMut::Expr(..) | ChildMut::Place(..)) => self.child(c),
        });
        self.env.define(s);
        // A statement inside clears the mark: an expression of a block is not pure.
        self.marked && matches!(&s.kind, StmtKind::Expr(e) if pure(e, self.env.parts.tys))
    }

    fn child(&mut self, c: ChildMut<'_>) {
        match c {
            ChildMut::Expr(x, ..) => self.expr(x),
            ChildMut::Block(b, ..) => self.block(b),
            ChildMut::Place(p, role) => self.place(p, role),
        }
    }

    /// The body of a `Build`, its only child, has its variable.
    fn expr(&mut self, e: &mut Expr) {
        let saved = self.env.variable(Of::Expr(e)).and_then(|v| self.env.enter(v));
        expr_children_mut(e, &mut |c| self.child(c));
        self.env.leave(saved);
        if let ExprKind::Index { base, index, bounds } = &mut e.kind {
            self.mark(bounds, index, base.ty);
        }
    }

    /// The indexes of the place `p` used as `role`, after its parts (of a
    /// Core the verifier rejects, none).
    fn place(&mut self, p: &mut Place, role: PlaceRole) {
        place_children_mut(p, role, &mut |c| self.child(c));
        if let Place::Index(b, i, _, bounds) = p
            && let Ok(t) = self.env.parts.place(self.locals, b)
        {
            self.mark(bounds, i, t);
        }
    }

    fn mark(&mut self, bounds: &mut Bounds, index: &Expr, base: CTy) {
        if *bounds == Bounds::Checked && self.env.runs() && self.env.proved(index, base) {
            *bounds = Bounds::Known;
            self.marked = true;
        }
    }
}
