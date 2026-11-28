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
//! An assignment (N3) walks its value first (§3.5), then its place from the
//! root, step by step: a step `Index` is a node whose children are its
//! prefix and its index and whose effect is its check, so E1, E2 and R3 (b)
//! name its prefix (an `Alias`, written through) and take its index to a
//! `Let`; the place of an `Alias` is walked the same way. Its value is taken
//! first by S-1264's P1 and §3.5 ([`Norm::assign`]).
//! Not yet normalized, and left as they are (U7a3): the inside of the right
//! operand of `Logic` (its effects are counted; one whose right operand
//! writes goes out whole, like an `IfExpr`) and the condition of a `While`.

use std::collections::HashMap;
use std::ops::Range;

use onsa_diag::Span;

use crate::alias::{self, Table};
use crate::effects::{self, Own, own};
use crate::ir::{
    Block, Bounds, Expr, ExprKind, FnDef, Lit, Local, LocalId, LocalKind, Mode, Parts, Place, Stmt, StmtKind, Types,
};
use crate::paths::{Path, disjoint};
use crate::walk::{
    Child, ChildMut, Eval, Part, PlaceRole, Role, Scope, block_children, expr_children, expr_children_mut,
    place_children, stmt_children, stmt_children_mut, written_kids, written_places,
};

/// Put the body of `f` in the normal form (`parts`: the types of its module).
pub fn normalize(parts: Parts<'_>, f: &mut FnDef) {
    let (tys, alias) = (parts.tys, alias::table(f));
    let mut sums = Sums { tys, alias, sums: Vec::new(), reads: Vec::new(), writes: Vec::new(), decls: Vec::new() };
    let Some(mut body) = f.body.take() else { return };
    sums.child(Child::Block(&body, Scope::Opens, Eval::Always), &mut Sum::default(), false, false);
    let mut n = Norm { tys, parts, t: sums, at: 0, locals: &mut f.locals, dead: false };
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
    /// The first of its reads is its own place (a place not a base, nor
    /// what an `inout` argument writes through: that is read where the place
    /// or the call is, N1, not among the reads before).
    own_path: bool,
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
    /// base of a place; `inout`: an `inout` argument writes through it).
    fn expr(&mut self, e: &Expr, in_place: bool, inout: bool) -> Sum {
        let (i, r0, w0, d0) = (self.sums.len(), self.reads.len(), self.writes.len(), self.decls.len());
        self.sums.push(Sum::default());
        let form = effects::form(e);
        let own = own(e, self.tys);
        let out = form || own == Own::Writes;
        let node = !form && own != Own::Pure;
        let mut s = Sum { out, emits: out, effects: node, node, count: node as u8, ..Sum::default() };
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
        let (place, thru, mut k) = (s.own_path || in_place, if inout { written_kids(e) } else { 0 }, 0);
        expr_children(e, &mut |c| {
            self.child(c, &mut s, place, k < thru);
            k += 1;
        });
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

    /// Child `c` of a node of summary `s`, a place when `place`, written
    /// through when `inout` ([`written_kids`]).
    fn child(&mut self, c: Child<'_>, s: &mut Sum, place: bool, inout: bool) {
        match c {
            Child::Expr(x, eval, role) => {
                let inout = inout || role == Role::Inout;
                let k = self.expr(x, place && role == Role::Base || inout, inout);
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
                    stmt_children(st, &mut |c| self.child(c, s, false, false));
                }
                Part::Value(v, _) => s.effects |= self.expr(v, inout, inout).effects,
            }),
            Child::Place(p, role) => {
                s.effects |= matches!(p, Place::Index(.., Bounds::Checked));
                place_children(p, role, &mut |c| self.child(c, s, false, false));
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
    parts: Parts<'a>,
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
        let block = matches!(&s.kind, StmtKind::Expr(e) if matches!(e.kind, ExprKind::Block(_)));
        let roots = match &mut s.kind {
            StmtKind::Assign(p, e) => {
                self.assign(p, e, out);
                None
            }
            StmtKind::Alias(l, p) => {
                let write = matches!(self.locals[l.0 as usize].kind, LocalKind::Alias { write: true });
                _ = self.place(p, write, &mut Vec::new(), out);
                None
            }
            StmtKind::Let(..) | StmtKind::Expr(_) | StmtKind::Return(_) => Some(true),
            StmtKind::If(..)
            | StmtKind::While(..)
            | StmtKind::ForRange { .. }
            | StmtKind::Break
            | StmtKind::Continue => Some(false),
        };
        if let Some(roots) = roots {
            let mut kids = Vec::new();
            stmt_children_mut(&mut s, &mut |c| kids.push(c));
            self.kids(kids, Role::Read, 0, roots, Left::default(), out);
        }
        let unit = block && matches!(&s.kind, StmtKind::Expr(e) if matches!(e.kind, ExprKind::Lit(Lit::Unit)));
        if !self.dead && !unit {
            out.push(s);
        }
    }

    /// The children of a node used as `role` (its first `thru` written
    /// through, [`written_kids`]; of `left` the earlier children): each
    /// expression evaluated always a root (`roots`) or at a position of the
    /// tree, an arm a block; the others left as they are. Whether effects of
    /// the node remain in the tree.
    fn kids<'e>(
        &mut self,
        kids: Vec<ChildMut<'e>>,
        role: Role,
        thru: usize,
        roots: bool,
        mut left: Left<'e>,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let mut rem = left.node;
        for (j, c) in kids.into_iter().enumerate() {
            match c {
                ChildMut::Expr(x, Eval::Always, r) if !self.dead && roots => _ = self.root(x, r, out),
                ChildMut::Expr(x, Eval::Always, r) if !self.dead => {
                    // What an `inout` argument writes through is named to be
                    // written (the base of its place, of its span, …); another
                    // base is read, never copied. An element is at a
                    // destination when its literal is.
                    let r = match r {
                        _ if j < thru => Role::Inout,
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
        let thru = if role == Role::Inout { written_kids(x) } else { 0 };
        let mut kids = Vec::new();
        expr_children_mut(x, &mut |c| kids.push(c));
        let left = Left { end: Some(s.writes.1), node: s.node, ..Left::default() };
        // The effects of the arms of a form stay in it.
        self.kids(kids, role, thru, false, left, out) || s.out && s.effects
    }

    /// `x` at a root, a block flattened first; the number of what stays of
    /// it and whether effects of it remain, or `None` when it has no value or
    /// leaves.
    fn value(&mut self, x: &mut Expr, role: Role, out: &mut Vec<Stmt>) -> Option<(usize, bool)> {
        if let ExprKind::Block(_) = x.kind {
            return if self.flatten(x, out) { self.value(x, role, out) } else { None };
        }
        let i = self.at;
        Some((i, self.root(x, role, out)))
    }

    /// `x` at a position of the tree: as [`Norm::value`], `None` too when a
    /// temporary replaced it.
    fn tree(&mut self, x: &mut Expr, role: Role, out: &mut Vec<Stmt>) -> Option<(usize, bool)> {
        let kept = self.value(x, role, out)?;
        if !self.t.sums[kept.0].out {
            return Some(kept);
        }
        self.extract(x, out);
        None
    }

    /// `p = e` (N3): `e` walked first (§3.5), then `p` ([`Norm::place`]).
    /// `e` is taken before when its effects or writes remain and `p` has a
    /// check or an index that acts ([`Norm::acts`], S-1264's P1); when it
    /// reads what an index of `p` writes or writes what one reads (§3.5, the
    /// supplement of S-1264); a
    /// literal, when it reads `p` (W8-03's (B): it is then made where it
    /// goes). A place taken is named, copied when an index writes it.
    fn assign(&mut self, p: &mut Place, e: &mut Expr, out: &mut Vec<Stmt>) {
        let kept = self.value(e, Role::Dest, out);
        if self.dead {
            return self.pass(Child::Place(p, PlaceRole::Write));
        }
        // The indices of `p`, read in the table before it is walked.
        let (mut checked, mut ks, mut at) = (false, Vec::new(), self.at);
        steps(&self.t.sums, p, &mut at, &mut |k, b| {
            checked |= b == Bounds::Checked;
            ks.push(k)
        });
        if let Some((i, rem)) = kept {
            let (s, t) = (self.t.sums[i], &self.t);
            let writes: Vec<&Path> = ks.iter().flat_map(|&k| t.seen(k)).collect();
            let read: Vec<&Path> = ks.iter().flat_map(|&k| self.reads(k)).collect();
            // The indices act ([`Norm::acts`]): of their writes, those found above.
            let effects = checked || !writes.is_empty() || ks.iter().any(|&k| t.sums[k].effects);
            let reads = self.reads(i);
            let lit = matches!(
                e.kind,
                ExprKind::Struct { .. }
                    | ExprKind::Variant { .. }
                    | ExprKind::Array(_)
                    | ExprKind::Repeat { .. }
                    | ExprKind::Tuple(_)
            ) && meets(reads, &[&Path::of_place(&t.alias, p)]);
            let copy = s.own_path && meets(&reads[..1], &writes);
            // What stays of `e` writes only when it is itself a node that writes
            // or a form: then it acts too, an arm that only assigns.
            let wrote = || s.out && t.seen(i).next().is_some();
            let read_written = || s.out && !read.is_empty() && meets(t.seen(i), &read);
            if effects && (rem || wrote()) || meets(reads, &writes) || read_written() || lit {
                self.hold(e, Role::Dest, copy, out);
            }
        }
        _ = self.place(p, true, &mut Vec::new(), out);
    }

    /// Place `p` walked from its root, written through when `write`: a step
    /// `Index` is a node whose children are its prefix and its index, and
    /// whose effect is its check. Its prefix is named ([`Norm::name`]) when
    /// its effects remain before a check or an index that acts (E1, E2),
    /// or when the index writes what an index of the prefix reads (R3 (b));
    /// the index is at a position of the tree, taken to a `Let` when its
    /// effects remain before the check (E1). `ks`: the numbers of the indices
    /// of the prefix still in it. Whether effects of `p` remain.
    fn place(&mut self, p: &mut Place, write: bool, ks: &mut Vec<usize>, out: &mut Vec<Stmt>) -> bool {
        let (b, i, span, checked) = match p {
            Place::Local(_) => return false,
            Place::Field(b, _) => return self.place(b, write, ks, out),
            Place::Index(b, i, span, bounds) => (b, i, *span, *bounds == Bounds::Checked),
        };
        let mut rem = self.place(b, write, ks, out);
        if self.dead {
            self.skip();
            return false;
        }
        let (k, t) = (self.at, &self.t);
        let reads = t.seen(k).any(|w| ks.iter().any(|&j| self.reads(j).iter().any(|r| !disjoint(r, w))));
        if rem && (checked || self.acts(k)) || reads {
            self.name(b, write, span, out);
            (rem, *ks) = (false, Vec::new());
        }
        match self.tree(i, Role::Read, out) {
            Some((_, true)) if checked => self.extract(i, out),
            Some((j, r)) => {
                rem |= r;
                ks.push(j);
            }
            None => {}
        }
        rem || checked
    }

    /// The prefix `b` of a step named `Alias(__r, b)`, written through when
    /// `write`, and replaced by `__r`: never copied. Its type is of its form
    /// ([`Parts::place`]); a place of none, which the verifier rejects
    /// (V-01), is left.
    fn name(&mut self, b: &mut Place, write: bool, span: Span, out: &mut Vec<Stmt>) {
        let Ok(ty) = self.parts.place(self.locals, b) else { return };
        let l = self.local("__r", ty, LocalKind::Alias { write });
        let p = std::mem::replace(b, Place::Local(l));
        out.push(Stmt { span, kind: StmtKind::Alias(l, p) });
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
        // [`Norm::acts`], of the writes found here.
        let (s, writes) = (self.t.sums[k], self.t.seen(k).next().is_some());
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

    /// Whether the subtree of number `k` has effects or writes a place seen
    /// out of it: what the earlier children and the value of an assignment
    /// must go before (E2, R3, S-1264's P1).
    fn acts(&self, k: usize) -> bool {
        self.t.sums[k].effects || self.t.seen(k).next().is_some()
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

/// The indices of `p` with their numbers in `sums` from `at`, in evaluation
/// order (from the root), and the bounds of their steps.
fn steps(sums: &[Sum], p: &Place, at: &mut usize, f: &mut dyn FnMut(usize, Bounds)) {
    match p {
        Place::Local(_) => {}
        Place::Field(b, _) => steps(sums, b, at, f),
        Place::Index(b, _, _, bounds) => {
            steps(sums, b, at, f);
            f(*at, *bounds);
            *at += sums[*at].size as usize;
        }
    }
}

/// Whether a place of `a` and one of `b` may share storage.
fn meets<'p>(a: impl IntoIterator<Item = &'p Path>, b: &[&Path]) -> bool {
    a.into_iter().any(|a| b.iter().any(|b| !disjoint(a, b)))
}
