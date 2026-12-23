//! The walk of the stage on a function ([`module`]): the locals nothing
//! writes ([`fixed`]), and the indexes it proves below their length marked.

use std::cell::RefCell;

use super::guess::guess;
use super::states::{Field, Unbounded, Written};
use super::tables::{Tables, tables};
use super::{Base, Env, Frame, Val, Var};
use crate::effects::pure;
use crate::ir::*;
use crate::walk::{
    Child, ChildMut, Eval, Of, Part, PlaceRole, Role, Scope, Shape, block_children, expr_children, expr_children_mut,
    place_children, place_children_mut, shape, stmt_children, stmt_children_mut, written_places,
};

/// By `LocalId` of `locals`: whether nothing in the body `b` writes the
/// local, at a root as written: no second `let`, assignment, `inout`
/// argument, `for` or alias written through (`LocalKind::Alias { write:
/// true }`, of the root of its place). Of a local of a `let`, its value
/// there is its value; the normalization keeps such a local an end of a
/// `for` (V-24), and this stage reads it at its `let` ([`Env::define`]).
/// And its `let`s, of 2 at least of one written whole or named whole by an
/// alias written through (a span of 1 at most is of one length).
pub(crate) fn fixed(b: &Block, locals: &[Local]) -> (Vec<bool>, Vec<u8>) {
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
        fn whole(&mut self, p: &Place) {
            if let Place::Local(l) = p
                && let Some(k) = self.lets.get_mut(l.0 as usize)
            {
                *k = k.saturating_add(2);
            }
        }
        fn stmt(&mut self, s: &Stmt) {
            match &s.kind {
                StmtKind::Let(l, _) => {
                    if let Some(k) = self.lets.get_mut(l.0 as usize) {
                        *k = k.saturating_add(1);
                    }
                }
                StmtKind::Assign(p, _) => {
                    self.write(p.root());
                    self.whole(p);
                }
                StmtKind::ForRange { local, .. } => self.write(*local),
                StmtKind::Alias(l, p) => {
                    if self.locals.get(l.0 as usize).is_some_and(|l| l.kind == LocalKind::Alias { write: true }) {
                        self.write(p.root());
                        self.whole(p);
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
    (scan.lets.iter().zip(&scan.written).map(|(&k, &w)| k <= 1 && !w).collect(), scan.lets)
}

/// The checked indexes of an array that each function of `m` proves below
/// its length become `Known`; a statement of an expression that is pure
/// then, and was not before, is dropped (R-533: it was kept for the checks).
/// By function, the locals nothing writes ([`fixed`]), which the
/// normalization reads (what is dropped writes nothing). Of a Core not in
/// the normal form (the first pass), the lengths of the fields of the
/// states inferred of the writes it walks are recorded ([`Written`]): the
/// later pass and the verifier read them, the first one does not: so
/// `Written::of` clears them before `tables` reads the `below`s. The later
/// pass guesses more of them and proves them ([`guess`]) before it marks,
/// and past a read of a field of a state below a length, the checked sums of a
/// key and a literal it proves not to overflow become `Known` too (V-41): the
/// C compiler, which does not know the length, keeps their checks.
pub fn module(m: &mut Module) -> Vec<Vec<bool>> {
    let mut written = (m.form != crate::verify::Form::Normal).then(|| Written::of(m));
    let mut tables = tables(m);
    if written.is_none() {
        guess(m, &mut tables);
    }
    let Module { tys, types, fns, .. } = m;
    let mut fixed = Vec::with_capacity(fns.len());
    for (i, f) in fns.iter_mut().enumerate() {
        let env = Env::new(Parts { tys, types }, &tables, Some((FnId(i as u32), f)), None);
        let marks = if written.is_some() { Marks::Indexes } else { Marks::Sums { read: false } };
        let mut mark = Mark { env, locals: &f.locals, marks, marked: false, written: written.as_mut() };
        if let Some(b) = &mut f.body {
            mark.block(b);
        }
        fixed.push(mark.env.fixed);
    }
    if let Some(w) = written {
        w.record(m);
    }
    fixed
}

/// The writes of the function `id` of `m` counted in `written`, of what
/// `tables` says: the walk of [`module`], which marks nothing. Returns the fields read or written.
pub(super) fn count(m: &mut Module, tables: &Tables, id: FnId, written: &mut Written) -> Vec<Field> {
    let Module { tys, types, fns, .. } = m;
    let f = &mut fns[id.0 as usize];
    let touched = RefCell::new(Vec::new());
    let mut env = Env::new(Parts { tys, types }, tables, Some((id, f)), None);
    env.touched = Some(&touched);
    if let Some(b) = &mut f.body {
        Mark { env, locals: &f.locals, marks: Marks::None, marked: false, written: Some(written) }.block(b);
    }
    touched.into_inner()
}

/// What a walk marks of what it proves.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Marks {
    None,
    /// The indexes below the length of an array or a span.
    Indexes,
    /// Those, and the sums that do not overflow ([`Env::fits`]) once a field of
    /// a state below a length was `read` above.
    Sums {
        read: bool,
    },
}

/// The walk of [`module`] on a function, on the `&mut` lists of `walk.rs`:
/// it tells its [`Env`] what the verifier's walk tells its own, and marks an
/// index after its children.
struct Mark<'m, 'w> {
    env: Env<'m>,
    locals: &'m [Local],
    marks: Marks,
    /// An index or a sum was marked since the statement began.
    marked: bool,
    /// Of the first pass and of [`count`], the writes of the fields of the states counted.
    written: Option<&'w mut Written>,
}

/// A block suspended at a statement or its final value. Moving a Block
/// moves neither the statements nor the boxed value (loop_at uses their
/// addresses). Compact the statements only at the end, as before.
#[derive(Default)]
struct Cursor {
    block: Block,
    dropped: Vec<bool>,
    stmt: Option<(Frame, Option<Var>)>,
    next: usize,
}

/// The blocks of one statement child or of the final value. A form
/// ends with its blocks (possibly many arms). Take them together and
/// put them back together, so a wide match takes two linear scans.
struct Branches {
    expr: Option<Frame>,
    var: Option<Var>,
    arms: Vec<(Block, Scope, Eval)>,
    index: usize,
}

impl Branches {
    fn frame<'a>(&'a mut self, cur: &'a mut Cursor) -> &'a mut Frame {
        match &mut self.expr {
            Some(fr) => fr,
            None => &mut cur.stmt.as_mut().expect("block of a statement").0,
        }
    }

    fn restore(self, c: &mut ChildMut<'_>, mark: &mut Mark<'_, '_>) {
        let mut arms = self.arms.into_iter();
        match (c, self.expr) {
            (ChildMut::Block(b, ..), None) => **b = arms.next().unwrap().0,
            (ChildMut::Expr(x, ..), Some(fr)) => {
                expr_children_mut(x, &mut |child| {
                    if let ChildMut::Block(b, ..) = child {
                        *b = arms.next().unwrap().0;
                    }
                });
                mark.finish_expr(x, fr);
            }
            _ => unreachable!("the child whose blocks were taken"),
        }
    }
}

impl Mark<'_, '_> {
    /// Follow the blocks of statements and their direct forms on a
    /// stack. In particular each match adds an Exits and Ifs (also for
    /// its guards). Ordinary operands still use the expression walk.
    fn block(&mut self, b: &mut Block) {
        let mut stack: Vec<(Cursor, Branches, Option<super::Saved>)> = Vec::new();
        let mut cur = Cursor { block: std::mem::take(b), ..Cursor::default() };
        loop {
            let mut branches = match self.advance(&mut cur) {
                Some(branches) => branches,
                None => {
                    let mut dropped = cur.dropped.into_iter();
                    cur.block.stmts.retain(|_| !dropped.next().unwrap());
                    let Some((mut parent, mut branches, saved)) = stack.pop() else {
                        *b = cur.block;
                        return;
                    };
                    self.env.leave(saved);
                    let (_, scope, eval) = branches.arms[branches.index];
                    self.env.child_done(branches.frame(&mut parent), &Child::Block(&cur.block, scope, eval));
                    branches.arms[branches.index].0 = cur.block;
                    branches.index += 1;
                    cur = parent;
                    branches
                }
            };
            if let Some((b, scope, eval)) = branches.arms.get_mut(branches.index) {
                let (block, scope, eval) = (std::mem::take(b), *scope, *eval);
                self.env.child(branches.frame(&mut cur), &Child::Block(&block, scope, eval));
                let saved = branches.var.and_then(|v| self.env.enter(v));
                stack.push((cur, branches, saved));
                cur = Cursor { block, ..Cursor::default() };
            } else {
                self.resume(&mut cur, branches);
            }
        }
    }

    /// Run to the next block or form. A statement has at most three
    /// children, so resuming it by child number takes constant time.
    fn advance(&mut self, cur: &mut Cursor) -> Option<Branches> {
        while let Some(s) = cur.block.stmts.get_mut(cur.dropped.len()) {
            let (mut fr, var) = cur.stmt.take().unwrap_or_else(|| {
                self.marked = false;
                (self.env.open(Of::Stmt(s)), self.env.variable(Of::Stmt(s)))
            });
            let mut pending = None;
            let mut i = 0;
            stmt_children_mut(s, &mut |c| {
                i += 1;
                if i <= cur.next || pending.is_some() {
                    return;
                }
                pending = match c {
                    ChildMut::Block(b, scope, eval) => {
                        let arms = vec![(std::mem::take(b), scope, eval)];
                        Some(Branches { expr: None, var, arms, index: 0 })
                    }
                    ChildMut::Expr(x, eval, role) if shape(x) == Shape::Form => {
                        self.env.child(&mut fr, &Child::Expr(x, eval, role));
                        if role == Role::Inout {
                            self.unbounded(Unbounded::Arg(x));
                        }
                        Some(self.form(x))
                    }
                    _ => {
                        self.child(&mut fr, var, c);
                        None
                    }
                };
                cur.next = i;
            });
            if pending.is_some() {
                cur.stmt = Some((fr, var));
                return pending;
            }
            cur.dropped.push(self.finish_stmt(s, fr));
            cur.next = 0;
        }
        if cur.next == 0
            && let Some(x) = &mut cur.block.value
        {
            cur.next = 1;
            if shape(x) == Shape::Form {
                return Some(self.form(x));
            }
            self.expr(x);
        }
        None
    }

    fn form(&mut self, x: &mut Expr) -> Branches {
        let var = self.env.variable(Of::Expr(x));
        let mut fr = self.env.open(Of::Expr(x));
        let mut arms = Vec::new();
        expr_children_mut(x, &mut |child| match child {
            ChildMut::Block(b, scope, eval) => arms.push((std::mem::take(b), scope, eval)),
            other => self.child(&mut fr, var, other),
        });
        Branches { expr: Some(fr), var, arms, index: 0 }
    }

    fn resume(&mut self, cur: &mut Cursor, branches: Branches) {
        if let Some((fr, _)) = &mut cur.stmt {
            let mut child = None;
            let mut i = 0;
            stmt_children_mut(&mut cur.block.stmts[cur.dropped.len()], &mut |c| {
                i += 1;
                if i == cur.next {
                    child = Some(c);
                }
            });
            let mut c = child.unwrap();
            branches.restore(&mut c, self);
            if matches!(c, ChildMut::Expr(..)) {
                self.env.child_done(fr, &c.shared());
            }
        } else {
            let x = cur.block.value.as_mut().unwrap();
            branches.restore(&mut ChildMut::Expr(x, Eval::Always, Role::Read), self);
        }
    }

    /// A statement made pure by a mark is dropped.
    fn finish_stmt(&mut self, s: &Stmt, fr: Frame) -> bool {
        self.env.close(fr, Of::Stmt(s));
        match &s.kind {
            StmtKind::Assign(Place::Field(b, i), e) => self.write(self.env.parts.place(self.locals, b), *i, e),
            StmtKind::Alias(l, p) => self.unbounded(Unbounded::Alias(*l, p)),
            _ => {}
        }
        self.env.define(s);
        // A statement inside clears the mark: an expression of a block is not pure.
        self.marked && matches!(&s.kind, StmtKind::Expr(e) if pure(e, self.env.parts.tys))
    }

    /// A child of the node of `fr` ([`Env::open`]): the body of a `for` or
    /// of a `Build`, its only block, has the variable `var`.
    fn child(&mut self, fr: &mut Frame, var: Option<Var>, mut c: ChildMut<'_>) {
        self.env.child(fr, &c.shared());
        match &mut c {
            ChildMut::Expr(x, _, role) => {
                if *role == Role::Inout {
                    self.unbounded(Unbounded::Arg(x));
                }
                self.expr(x);
            }
            ChildMut::Block(b, ..) => {
                let saved = var.and_then(|v| self.env.enter(v));
                self.block(b);
                self.env.leave(saved);
            }
            ChildMut::Place(p, role) => self.place(p, *role),
        }
        self.env.child_done(fr, &c.shared());
    }

    fn expr(&mut self, e: &mut Expr) {
        let (var, mut fr) = (self.env.variable(Of::Expr(e)), self.env.open(Of::Expr(e)));
        expr_children_mut(e, &mut |c| self.child(&mut fr, var, c));
        self.finish_expr(e, fr);
    }

    fn finish_expr(&mut self, e: &mut Expr, fr: Frame) {
        self.env.close(fr, Of::Expr(e));
        let ty = e.ty;
        if self.marks == (Marks::Sums { read: true })
            && matches!(e.kind, ExprKind::Binary { overflow: Overflow::Checked, .. })
            && self.env.runs()
            && self.env.fits(e)
            && let ExprKind::Binary { overflow, .. } = &mut e.kind
        {
            (*overflow, self.marked) = (Overflow::Known, true);
        }
        match &mut e.kind {
            ExprKind::Field { base, index } if self.marks == (Marks::Sums { read: false }) => {
                self.marks = Marks::Sums { read: self.env.below(base.ty, *index).is_some() };
            }
            ExprKind::Index { base, index, bounds } => {
                self.mark(bounds, index, base.ty, Base::Expr(base));
            }
            ExprKind::Struct { fields, .. } => fields.iter().for_each(|(k, v)| self.write(Ok(ty), *k, v)),
            _ => {}
        }
    }

    /// Of a pass that counts, a write of `v` to the field `i` of a value of `base`.
    fn write(&mut self, base: Result<CTy, NoPart>, i: u32, v: &Expr) {
        let Mark { env, written: Some(w), .. } = self else { return };
        w.write(env, base, i, env.interval(v));
    }

    /// Of a pass that counts, the writes of no value counted of `w`.
    fn unbounded(&mut self, w: Unbounded<'_>) {
        let Mark { env, locals, written: Some(written), .. } = self else { return };
        env.unbounded(locals, w, &mut |base, i| written.write(env, base, i, None));
    }

    /// The indexes of the place `p` used as `role`, after its parts (of a
    /// Core the verifier rejects, none).
    fn place(&mut self, p: &mut Place, role: PlaceRole) {
        let mut fr = self.env.open(Of::Place);
        place_children_mut(p, role, &mut |c| self.child(&mut fr, None, c));
        self.env.close(fr, Of::Place);
        if let Place::Index(b, i, _, bounds) = p
            && let Ok(t) = self.env.parts.place(self.locals, b)
        {
            self.mark(bounds, i, t, Base::Place(b));
        }
    }

    /// Of the index `index` of `base`, of the type `ty`, `Known` if proved.
    fn mark(&mut self, bounds: &mut Bounds, index: &Expr, ty: CTy, base: Base<'_>) {
        if self.marks != Marks::None
            && *bounds == Bounds::Checked
            && let Some(Val::Of(x)) = self.env.interval(index)
            && self.env.in_range(index, x, ty, base)
        {
            *bounds = Bounds::Known;
            self.marked = true;
        }
    }
}
