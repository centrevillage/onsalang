//! The normal form of the evaluation order (W8-03, R1 to R4): a stage of
//! [`crate::lower`] after the bounds and before the storage of the locals,
//! on each function. It reads the types and makes none (`&Types`).
//!
//! It puts out of the tree what it may not hold (R1): a `Block`, an
//! `IfExpr`, a `Switch` or a node that writes ([`Own::Writes`]) at an
//! operand, an argument, an index, a base or a condition goes to the
//! statements before, its value to a temporary `__t`; a block is flattened
//! (it is `Scope::Inline`: it closes neither names nor lives, N5). A tree
//! keeps one node of effects (R2, V-10: one that may panic, has an effect
//! or writes): a node of effects takes a child whose effects remain once
//! it is walked (E1), and before a child with effects or writes the earlier
//! children whose effects remain are taken, in order (E2, N2); before a
//! child that writes, those that read a place it writes ([`disjoint`],
//! R3). What remains is what the walk left in the tree (a temporary has no
//! effect). An aggregate element of a literal at a destination (of a `Let`,
//! a `return`, a value, and the literals in those) is taken only before a
//! child that puts statements out or a later child taken, so that it can be
//! made where it goes ([`Left::remaining`]).
//! A taken child is an `Alias` when it is a place to keep (`__r`), else a
//! `Let` (W8-03's (C)): the base of a projection is read where the
//! projection is (N1), so it is named and never copied.
//! Not yet normalized, and left as they are (U7a2b, U7a3): the inside of
//! the right operand of `Logic` (its effects are counted; one whose right
//! operand writes goes out whole, like an `IfExpr`), the condition of a
//! `While`, the place assigned, and the checks of the steps of a place an
//! `Alias` names (its indices are walked as the children of one node).

use std::collections::HashMap;
use std::ops::Range;

use crate::alias::{self, Table};
use crate::effects::{self, Own, own};
use crate::ir::{
    Block, Bounds, Expr, ExprKind, FnDef, Lit, Local, LocalId, LocalKind, Mode, Place, Stmt, StmtKind, Types,
};
use crate::paths::{Path, disjoint};
use crate::walk::{
    Child, ChildMut, Eval, Part, PlaceRole, Role, Scope, block_children, expr_children, expr_children_mut,
    place_children, place_children_mut, stmt_children, stmt_children_mut, written_places,
};

/// Put the body of `f` in the normal form.
pub fn normalize(tys: &Types, f: &mut FnDef) {
    let alias = alias::table(f);
    let mut sums = Sums { tys, alias, sums: Vec::new(), reads: Vec::new(), writes: Vec::new(), decls: Vec::new() };
    let Some(mut body) = f.body.take() else { return };
    sums.child(Child::Block(&body, Scope::Opens, Eval::Always), &mut Sum::default(), false);
    let mut n = Norm { tys, t: sums, at: 0, locals: &mut f.locals, dead: false };
    n.block(&mut body, Role::Dest);
    debug_assert_eq!(n.at, n.t.sums.len(), "the walk and the table of {} differ", f.name);
    f.body = Some(body);
}

/// What the subtree of an expression does (N4), by its number in preorder.
#[derive(Debug, Clone, Copy, Default)]
struct Sum {
    /// The expressions of the subtree, itself too.
    size: u32,
    /// It is itself a form of statements (`Block`, `IfExpr`, `Switch`, a
    /// `Logic` whose right operand writes) or writes
    /// ([`Own::Writes`]): at a position of the tree, it goes to the
    /// statements before (R1).
    out: bool,
    /// At a position of the tree, it puts statements before: it is `out`,
    /// or a child evaluated always does.
    emits: bool,
    /// A node of it may panic, has an effect or writes, or a statement of
    /// it leaves, loops or checks an index of a place.
    effects: bool,
    /// It is itself a node of effects (R2): it may panic, has an effect or
    /// writes, and is no form of statements.
    node: bool,
    /// Its nodes of effects up to 2, those of the right operand of a
    /// `Logic` too (R2 counts the whole tree).
    count: u8,
    /// The places it reads and writes, a range of [`Sums::reads`] and
    /// [`Sums::writes`].
    reads: (u32, u32),
    writes: (u32, u32),
    /// The locals its statements declare (`Let`, `Alias`), a range of
    /// [`Sums::decls`]: a write to one is not seen out of it.
    decls: (u32, u32),
    /// The first of its reads is its own place (a place not a base).
    own_path: bool,
    /// It is the base of a place, or an `inout` argument: its own read is
    /// where the place or the call is (N1), not among the reads before.
    in_place: bool,
}

impl Sum {
    /// At a position of the tree, it may put statements before: by R1, or
    /// by R2 when it has two nodes of effects. When not, it is passed.
    fn puts_out(&self) -> bool {
        self.emits || self.count >= 2
    }
}

/// The table of a body, made once before it is walked.
struct Sums<'t> {
    tys: &'t Types,
    alias: Table,
    sums: Vec<Sum>,
    reads: Vec<Path>,
    writes: Vec<Path>,
    decls: Vec<LocalId>,
}

impl Sums<'_> {
    /// The summary of `e`, numbered with its subtree (`in_place`: `e` is the
    /// base of a place).
    fn expr(&mut self, e: &Expr, in_place: bool) -> Sum {
        let (i, r0, w0, d0) = (self.sums.len(), self.reads.len(), self.writes.len(), self.decls.len());
        self.sums.push(Sum::default());
        let form = effects::form(e);
        let own = own(e, self.tys);
        let out = form || own == Own::Writes;
        let node = !form && own != Own::Pure;
        let mut s = Sum { out, emits: out, effects: node, node, count: node as u8, in_place, ..Sum::default() };
        let place = matches!(e.kind, ExprKind::Local(_) | ExprKind::Field { .. } | ExprKind::Index { .. });
        if place
            && !in_place
            && let Some(p) = Path::of_expr(&self.alias, e)
        {
            self.reads.push(p);
            s.own_path = true;
        }
        if let ExprKind::Call { args, .. } | ExprKind::Prim { args, .. } = &e.kind {
            let (alias, writes) = (&self.alias, &mut self.writes);
            for a in args.iter().filter(|a| a.mode == Mode::Inout) {
                written_places(&a.expr, &mut |p| writes.extend(Path::of_expr(alias, p)));
            }
        }
        let place = s.own_path || in_place;
        expr_children(e, &mut |c| self.child(c, &mut s, place));
        // The right operand stays in the `Logic` (U7a3), so a `Logic` whose
        // right operand writes may not stay in the tree: what is taken before
        // it would not see the write. One that does not write is not seen
        // where it is (its effects are taken by R3 (a)), and is left.
        if let ExprKind::Logic { .. } = e.kind {
            s.out |= self.seen(i + 1 + self.sums[i + 1].size as usize).next().is_some();
            s.emits |= s.out;
        }
        s.size = (self.sums.len() - i) as u32;
        s.reads = (r0 as u32, self.reads.len() as u32);
        s.writes = (w0 as u32, self.writes.len() as u32);
        s.decls = (d0 as u32, self.decls.len() as u32);
        self.sums[i] = s;
        s
    }

    /// The writes of the expression of number `i` seen out of it: those not
    /// to a local it declares (the flat ranges are shared with its parents).
    fn seen(&self, i: usize) -> impl Iterator<Item = &Path> {
        let s = self.sums[i];
        let decls = &self.decls[s.decls.0 as usize..s.decls.1 as usize];
        self.writes[s.writes.0 as usize..s.writes.1 as usize].iter().filter(move |p| !decls.contains(&p.root))
    }

    /// Child `c` of a node of summary `s`, a place when `place`.
    fn child(&mut self, c: Child<'_>, s: &mut Sum, place: bool) {
        match c {
            Child::Expr(x, eval, role) => {
                let k = self.expr(x, place && role == Role::Base || role == Role::Inout);
                if eval != Eval::Observed {
                    s.effects |= k.effects;
                    s.count = (s.count + k.count).min(2);
                }
                s.emits |= k.emits && eval == Eval::Always;
            }
            Child::Block(b, ..) => block_children(b, Role::Read, &mut |p| match p {
                Part::Stmt(st) => {
                    match &st.kind {
                        StmtKind::Assign(p, _) => self.writes.push(Path::of_place(&self.alias, p)),
                        StmtKind::While(..)
                        | StmtKind::ForRange { .. }
                        | StmtKind::Break
                        | StmtKind::Continue
                        | StmtKind::Return(_) => s.effects = true,
                        StmtKind::Let(l, _) | StmtKind::Alias(l, _) => self.decls.push(*l),
                        StmtKind::Expr(_) | StmtKind::If(..) => {}
                    }
                    stmt_children(st, &mut |c| self.child(c, s, false));
                }
                Part::Value(v, _) => s.effects |= self.expr(v, false).effects,
            }),
            Child::Place(p, role) => {
                s.effects |= matches!(p, Place::Index(.., Bounds::Checked));
                place_children(p, role, &mut |c| self.child(c, s, false));
            }
        }
    }
}

/// The earlier children of a node still in the tree that may be taken (E2,
/// R3): each with its number and role, those whose effects remain, and
/// (made when a child writes) by the root of each place they read. `end`:
/// the end of the writes of the node in [`Sums::writes`], none at a
/// statement; `node`: the node is one of effects (E1).
#[derive(Default)]
struct Left<'e> {
    end: Option<u32>,
    node: bool,
    kids: Vec<Option<(usize, &'e mut Expr, Role)>>,
    effects: Vec<usize>,
    roots: Option<HashMap<LocalId, Vec<usize>>>,
}

impl Left<'_> {
    /// To `pick` (those R3 takes), the children whose effects remain that a
    /// child with effects or writes takes before it (E2), in order: an
    /// aggregate element of a literal at a destination (of role `Dest`) only
    /// when the child put statements out (`put`) or a later child is taken
    /// (C1), so that it is made where it goes; every other always. The rest
    /// stay. One that only reads is taken by R3 alone: the children still in
    /// the tree write nothing (a node that writes goes out, R1).
    fn remaining(&mut self, tys: &Types, put: bool, pick: &mut Vec<usize>) {
        let kids = &self.kids;
        let held = |j: usize| matches!(&kids[j], Some((_, x, Role::Dest)) if tys.is_aggregate(x.ty));
        pick.extend(self.effects.iter().filter(|&&j| kids[j].is_some() && !held(j)));
        let last = pick.iter().max().copied();
        let (now, rest): (Vec<usize>, _) =
            self.effects.iter().filter(|&&j| held(j)).partition(|&&j| put || last.is_some_and(|l| j < l));
        pick.extend(now);
        self.effects = rest;
    }
}

/// The walk: `at` is the number of the next expression of the input.
struct Norm<'a> {
    tys: &'a Types,
    t: Sums<'a>,
    at: usize,
    locals: &'a mut Vec<Local>,
    /// A flattened block left (`return`, `break`, `continue`): what follows
    /// is not reached up to the end of the block that opens (W8-03's (D)).
    dead: bool,
}

impl<'a> Norm<'a> {
    /// A block that opens (`Scope::Opens`), of value `role`.
    fn block(&mut self, b: &mut Block, role: Role) {
        let mut out = Vec::with_capacity(b.stmts.len());
        self.stmts(std::mem::take(&mut b.stmts), &mut out);
        if let Some(v) = &mut b.value {
            if self.dead { self.skip() } else { _ = self.root(v, role, &mut out) }
        }
        if self.dead {
            b.value = None;
        }
        b.stmts = out;
        self.dead = false;
    }

    fn stmts(&mut self, list: Vec<Stmt>, out: &mut Vec<Stmt>) {
        for s in list {
            if self.dead {
                stmt_children(&s, &mut |c| self.pass(c));
            } else {
                self.stmt(s, out);
            }
        }
    }

    /// Statement `s`, after the statements it puts out. A block of `()`
    /// evaluated for its effects leaves nothing.
    fn stmt(&mut self, mut s: Stmt, out: &mut Vec<Stmt>) {
        let roots = match s.kind {
            StmtKind::Let(..)
            | StmtKind::Alias(..)
            | StmtKind::Assign(..)
            | StmtKind::Expr(_)
            | StmtKind::Return(_) => true,
            StmtKind::If(..)
            | StmtKind::While(..)
            | StmtKind::ForRange { .. }
            | StmtKind::Break
            | StmtKind::Continue => false,
        };
        let block = matches!(&s.kind, StmtKind::Expr(e) if matches!(e.kind, ExprKind::Block(_)));
        let mut kids = Vec::new();
        stmt_children_mut(&mut s, &mut |c| kids.push(c));
        self.kids(kids, Role::Read, false, roots, Left::default(), out);
        let unit = block && matches!(&s.kind, StmtKind::Expr(e) if matches!(e.kind, ExprKind::Lit(Lit::Unit)));
        if !self.dead && !unit {
            out.push(s);
        }
    }

    /// The children of a node used as `role` (a place when `place`, of
    /// `left` the earlier children): each expression evaluated always a root
    /// (`roots`) or at a position of the tree, an arm a block, the indices
    /// of a place an `Alias` names the children of one node; the others left
    /// as they are. Whether effects of the node remain in the tree.
    fn kids<'e>(
        &mut self,
        kids: Vec<ChildMut<'e>>,
        role: Role,
        place: bool,
        roots: bool,
        mut left: Left<'e>,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let mut rem = left.node;
        for c in kids {
            match c {
                ChildMut::Expr(x, Eval::Always, r) if !self.dead && roots => _ = self.root(x, r, out),
                ChildMut::Expr(x, Eval::Always, r) if !self.dead => {
                    // The base of the place of an `inout` argument is named
                    // to be written; another is read, never copied. An
                    // element is at a destination when its literal is.
                    let r = match r {
                        Role::Base if place && role == Role::Inout => role,
                        Role::Dest if role != Role::Dest => Role::Read,
                        r => r,
                    };
                    // The earlier children go before what `x` puts out.
                    let (k, mut put) = (self.at, Vec::new());
                    let kept = self.tree(x, r, &mut put);
                    let dead = std::mem::take(&mut self.dead);
                    self.take(&mut left, k, !put.is_empty(), out);
                    self.dead = dead;
                    out.append(&mut put);
                    match kept {
                        Some((i, true)) if left.node && !self.dead => {
                            let end = self.t.sums[i].writes.1;
                            self.grab(i, x, r, end..left.end.unwrap_or(end), out);
                        }
                        Some((i, kept)) => self.keep(&mut left, i, x, r, kept),
                        None => {}
                    }
                }
                // The right operand of a `Logic`, left as it is (U7a3).
                ChildMut::Expr(x, Eval::Conditional, r) if !self.dead => {
                    self.take(&mut left, self.at, false, out);
                    rem |= self.t.sums[self.at].effects;
                    self.pass(Child::Expr(x, Eval::Conditional, r));
                }
                ChildMut::Block(b, Scope::Opens, _) if !self.dead => self.block(b, role),
                ChildMut::Place(p, PlaceRole::Alias) if !self.dead => {
                    let mut xs = Vec::new();
                    indices(p, &mut xs);
                    self.kids(xs, Role::Read, false, false, Left::default(), out);
                }
                ChildMut::Expr(x, e, r) => self.pass(Child::Expr(x, e, r)),
                ChildMut::Block(b, s, e) => self.pass(Child::Block(b, s, e)),
                ChildMut::Place(p, r) => self.pass(Child::Place(p, r)),
            }
        }
        rem || left.effects.iter().any(|&j| left.kids[j].is_some())
    }

    /// `x` at a root (a statement position): a block flattened, another
    /// form kept with its children normalized. Whether effects of it remain
    /// in the tree; a subtree that puts no statements out and has one node
    /// of effects at most is left as it is.
    fn root(&mut self, x: &mut Expr, role: Role, out: &mut Vec<Stmt>) -> bool {
        let s = self.t.sums[self.at];
        if !s.puts_out() {
            self.skip();
            return s.effects;
        }
        if let ExprKind::Block(_) = x.kind {
            return self.flatten(x, out) && self.root(x, role, out);
        }
        self.at += 1;
        let mut kids = Vec::new();
        expr_children_mut(x, &mut |c| kids.push(c));
        let left = Left { end: Some(s.writes.1), node: s.node, ..Left::default() };
        self.kids(kids, role, s.own_path || s.in_place, false, left, out)
    }

    /// `x` at a position of the tree; the number of what stays of it and
    /// whether effects of it remain, or `None` when a temporary replaced it.
    fn tree(&mut self, x: &mut Expr, role: Role, out: &mut Vec<Stmt>) -> Option<(usize, bool)> {
        if let ExprKind::Block(_) = x.kind {
            return if self.flatten(x, out) { self.tree(x, role, out) } else { None };
        }
        let i = self.at;
        let rem = self.root(x, role, out);
        if !self.t.sums[i].out {
            return Some((i, rem));
        }
        self.extract(x, out);
        None
    }

    /// Block `x` flattened: its statements to `out`, and `x` its value, then
    /// true (the walk is at the value); false when it has none (`x` is `()`)
    /// or leaves.
    fn flatten(&mut self, x: &mut Expr, out: &mut Vec<Stmt>) -> bool {
        self.at += 1;
        let ExprKind::Block(b) = &mut x.kind else { return false };
        let leaves = b.diverges();
        let value = b.value.take();
        self.stmts(std::mem::take(&mut b.stmts), out);
        self.dead |= leaves;
        match value {
            Some(_) if self.dead => self.skip(),
            Some(v) => {
                *x = *v;
                return true;
            }
            None => x.kind = ExprKind::Lit(Lit::Unit),
        }
        false
    }

    /// Before child `k` and what it put out, the earlier children it must
    /// follow, in order: when `k` has effects or writes (none when `k` is
    /// pure, P4), (a) those whose effects remain ([`Left::remaining`]; `put`:
    /// `k` put statements out), and (b) those that read a place `k` writes
    /// ([`Sums::seen`], R3).
    /// One is copied when its place may be written from `k` to the last child
    /// of the node, which come before the node reads it. At a statement
    /// (`end` none: the condition of an `If`, the ends of a `ForRange`, the
    /// indices of a place) the children are scalars, never named; the
    /// `inout` places of a call, written after its arguments, are not among
    /// them (E0702).
    fn take(&mut self, left: &mut Left<'_>, k: usize, put: bool, out: &mut Vec<Stmt>) {
        let s = self.t.sums[k];
        let writes = self.t.seen(k).next().is_some();
        if !s.effects && !writes {
            return;
        }
        let mut pick = Vec::new();
        if writes {
            let kids = &left.kids;
            let m = left.roots.get_or_insert_with(|| {
                let mut m = HashMap::new();
                kids.iter().enumerate().for_each(|(j, c)| c.iter().for_each(|c| self.index(&mut m, c.0, j)));
                m
            });
            for p in self.t.seen(k) {
                let reads = |i: usize| self.reads(i).iter().any(|r| !disjoint(r, p));
                let hit = m.get(&p.root).into_iter().flatten();
                pick.extend(hit.filter(|&&j| kids[j].as_ref().is_some_and(|c| reads(c.0))));
            }
        }
        left.remaining(self.tys, put, &mut pick);
        pick.sort_unstable();
        pick.dedup();
        let later = s.writes.0..left.end.unwrap_or(s.writes.1);
        for j in pick {
            let Some((i, x, r)) = left.kids[j].take() else { continue };
            self.grab(i, x, r, later.clone(), out);
        }
    }

    /// Child `x` (of number `i`, role `r`) taken, copied when its place may
    /// be written in the range `later` of [`Sums::writes`], before the node
    /// reads it.
    fn grab(&mut self, i: usize, x: &mut Expr, r: Role, later: Range<u32>, out: &mut Vec<Stmt>) {
        let own = self.t.sums[i].own_path.then(|| &self.reads(i)[0]);
        let later = &self.t.writes[later.start as usize..later.end as usize];
        let copy = own.is_some_and(|o| later.iter().any(|p| !disjoint(o, p)));
        self.hold(x, r, copy, out);
    }

    /// Keeps `x` (of number `i`, role `r`) among `left` when its effects
    /// remain (`rem`) or it reads a place.
    fn keep<'e>(&self, left: &mut Left<'e>, i: usize, x: &'e mut Expr, r: Role, rem: bool) {
        let s = self.t.sums[i];
        if !rem && s.reads.0 == s.reads.1 {
            return;
        }
        let j = left.kids.len();
        if rem {
            left.effects.push(j);
        }
        if let Some(m) = &mut left.roots {
            self.index(m, i, j);
        }
        left.kids.push(Some((i, x, r)));
    }

    fn index(&self, m: &mut HashMap<LocalId, Vec<usize>>, i: usize, j: usize) {
        self.reads(i).iter().for_each(|p| m.entry(p.root).or_default().push(j));
    }

    fn reads(&self, i: usize) -> &[Path] {
        let (a, b) = self.t.sums[i].reads;
        &self.t.reads[a as usize..b as usize]
    }

    /// Earlier child `x` (of role `role`) taken: the place of an `inout`
    /// argument named `Alias { write: true }`, a base or a place of an
    /// aggregate named unless `copy` (its value is read before a write to
    /// it), else a `Let`.
    fn hold(&mut self, x: &mut Expr, role: Role, copy: bool, out: &mut Vec<Stmt>) {
        let write = role == Role::Inout;
        let base = role == Role::Base || role != Role::Consume && self.tys.is_aggregate(x.ty);
        let named = write || !copy && base;
        match x.as_place().filter(|_| named) {
            Some(p) => {
                let l = self.local("__r", x.ty, LocalKind::Alias { write });
                out.push(Stmt { span: x.span, kind: StmtKind::Alias(l, p) });
                x.kind = ExprKind::Local(l);
            }
            None => self.extract(x, out),
        }
    }

    /// `x` evaluated into a temporary `__t` before, and replaced by it.
    fn extract(&mut self, x: &mut Expr, out: &mut Vec<Stmt>) {
        if self.dead {
            return;
        }
        let l = self.local("__t", x.ty, LocalKind::Value);
        let e = std::mem::replace(x, Expr::new(x.ty, x.span, ExprKind::Local(l)));
        out.push(Stmt { span: e.span, kind: StmtKind::Let(l, e) });
    }

    fn local(&mut self, name: &str, ty: crate::ir::CTy, kind: LocalKind) -> LocalId {
        self.locals.push(Local { name: name.into(), ty, kind });
        LocalId(self.locals.len() as u32 - 1)
    }

    /// Passes the expression at `at` and its subtree.
    fn skip(&mut self) {
        self.at += self.t.sums[self.at].size as usize;
    }

    /// Passes child `c`, left as it is.
    fn pass(&mut self, c: Child<'_>) {
        match c {
            Child::Expr(..) => self.skip(),
            Child::Place(p, role) => place_children(p, role, &mut |c| self.pass(c)),
            Child::Block(b, ..) => block_children(b, Role::Read, &mut |p| match p {
                Part::Stmt(s) => stmt_children(s, &mut |c| self.pass(c)),
                Part::Value(..) => self.skip(),
            }),
        }
    }
}

/// The indices of place `p` named by an `Alias`, in evaluation order.
fn indices<'e>(p: &'e mut Place, out: &mut Vec<ChildMut<'e>>) {
    place_children_mut(p, PlaceRole::Alias, &mut |c| match c {
        ChildMut::Place(b, _) => indices(b, out),
        c => out.push(c),
    });
}
