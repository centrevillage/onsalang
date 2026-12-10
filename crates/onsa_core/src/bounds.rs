//! The intervals of the indexes of Core (§9.2, S-1264 P2): the checks of the
//! indexes of an array that a function's body proves in range are removed
//! ([`module`]: `Bounds::Checked` becomes `Known`), and the verifier proves
//! them again with the same functions (V-25, D-15). Lowering makes no
//! `Known` but those of the sample loop of `process` (S-196).
//!
//! An interval says the value of a node is at least its `lo` and at most its
//! `hi`. Only a node of `U8`, `U16` or `U32` has one, of the closed list of
//! rules of `Env::rule`: of a node it does not list, every value of its
//! type ([`Env::interval`]). What is
//! known where a node is ([`Env`]): the variable of a `for` in its body, from
//! the intervals of its ends, from 0 of a start of none, and that of a
//! `Build` of `n` elements, from 0 to `n - 1` (a body does not write it,
//! V-28); a local of one `let` that nothing writes, from its value where it
//! is defined, and a read alias, from the root of its place where it is
//! read ([`Env::define`]); a constant, from its initializer, and an element of a table
//! of constants, from those of the table; a call of a function of a
//! literal or a constant, from it; a field of a state below the length of a
//! ring, below it; a parameter of the stage of an event the body does not
//! write, from the record of the lowering (V-37; the [`Tables`]). The base
//! of an index of a `Span` or a `Buf` has its length at run time: no index
//! of one is proved. In the body of a `for` that does not run, all is
//! proved ([`Env::within`]), and the stage marks none ([`Env::runs`]). A
//! name has the facts of what it names and the rules are monotone, which
//! the verifier needs (`design/04-core.md`).
//!
//! O(n), but for the type of the base of an index of a place, found from
//! its root ([`Parts::place`]): one walk finds the locals written
//! ([`fixed`]), one marks. An interval stops at an `Index`, at a `Const`
//! and at a `Call`, and of a block, an `if` or a `match` reads the values
//! only, so each node is in the interval of one index, one `let` or one
//! end of a `for`. The walks recurse: they run after V-22, on a Core of at
//! most `CORE_DEPTH_LIMIT` levels, on the stack of a command.

use std::collections::HashMap;

use crate::effects::pure;
use crate::ir::*;
use crate::prim::Prim;
use crate::walk::{
    Child, ChildMut, Eval, Of, Part, PartMut, PlaceRole, Role, Scope, block_children, block_children_mut,
    expr_children, expr_children_mut, place_children, place_children_mut, stmt_children, stmt_children_mut, walk_expr,
    written_places,
};

/// The values a node can have: from `lo` to `hi`, `lo <= hi <=` the greatest
/// of its type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Iv {
    pub lo: u64,
    pub hi: u64,
}

impl Iv {
    fn point(n: u64) -> Iv {
        Iv { lo: n, hi: n }
    }

    /// The values below `n`, of none of `n` 0.
    pub fn below(n: u32) -> Option<Iv> {
        n.checked_sub(1).map(|hi| Iv { lo: 0, hi: u64::from(hi) })
    }

    /// The interval if its values are of a type of the greatest `max`.
    fn fits(self, max: u64) -> Option<Iv> {
        (self.hi <= max).then_some(self)
    }

    /// The one value of an interval of one value.
    fn value(self) -> Option<u64> {
        (self.lo == self.hi).then_some(self.lo)
    }

    /// The values of either.
    fn join(self, o: Iv) -> Iv {
        Iv { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) }
    }
}

/// The variable of a `for` or a `Build` and its interval in the body
/// ([`Env::variable`]); `never`: the body does not run.
#[derive(Debug, Clone, Copy)]
pub struct Var {
    pub local: LocalId,
    iv: Option<Iv>,
    never: bool,
}

/// What [`Env::enter`] changed, which [`Env::leave`] puts back.
pub struct Saved(Var, Option<Iv>, bool);

/// What is known of the locals of a function where a node is: the walk that
/// reads it tells it where a statement names a local ([`Env::define`]) and
/// where the body of a `for` begins and ends ([`Env::enter`], [`Env::leave`]).
pub struct Env<'m> {
    parts: Parts<'m>,
    tables: &'m Tables,
    /// By `LocalId`: the interval of the local, where it has one.
    vars: Vec<Option<Iv>>,
    /// By `LocalId`: the local whose interval a name has ([`Env::define`]):
    /// itself, or of a read alias, the root of its place of indexes (none
    /// before its `Alias`, and of a place of another step).
    roots: Vec<Option<LocalId>>,
    /// The bodies of a `for` that does not run around the node.
    never: u32,
    /// By `LocalId`: a local nothing writes, of one `let` at most ([`fixed`]).
    fixed: Vec<bool>,
    /// By `LocalId`: the variable of a `for` or a `Build` around the node (V-28).
    looped: Vec<bool>,
}

impl<'m> Env<'m> {
    /// The locals of the body of the function `f`; of none (a `const`), no
    /// local. A parameter the body does not write has the values of its
    /// record from its entry ([`Tables::params`], V-37).
    pub fn new(parts: Parts<'m>, tables: &'m Tables, f: Option<(FnId, &FnDef)>) -> Env<'m> {
        let n = f.map_or(0, |f| f.1.locals.len());
        let fixed =
            f.and_then(|(_, f)| Some((f.body.as_ref()?, &f.locals[..]))).map_or_else(Vec::new, |(b, ls)| fixed(b, ls));
        let read = |(i, l): (usize, &Local)| (l.kind != LocalKind::Alias { write: false }).then_some(LocalId(i as u32));
        let roots = f.map_or_else(Vec::new, |f| f.1.locals.iter().enumerate().map(read).collect());
        let mut env = Env { parts, tables, vars: vec![None; n], roots, never: 0, fixed, looped: vec![false; n] };
        for (id, p) in f.iter().flat_map(|(id, f)| f.params.iter().map(move |p| (*id, p.local))) {
            if env.fixed.get(p.0 as usize) == Some(&true) {
                env.vars[p.0 as usize] = tables.params.get(&(id, p)).copied();
            }
        }
        env
    }

    /// V-37: whether `arg`, given here to the parameter `p` of `f`, has the
    /// values of its record, of one that has a record.
    pub fn given(&self, f: FnId, p: LocalId, arg: &Expr) -> bool {
        let Some(r) = self.tables.params.get(&(f, p)) else { return true };
        self.within(arg, Some(*r))
    }

    /// The length the values of the field `i` of a value of `base` are below ([`below`]).
    pub fn below(&self, base: CTy, i: u32) -> Option<u32> {
        let Ok(&TyKind::Struct(t)) = self.parts.kind(base) else { return None };
        self.tables.below.get(&(t, i)).copied()
    }

    /// Past `s`, which may name a local, the one place of the stage and of
    /// the verifier (D-15): a name has the facts of what it names. A local
    /// of one `let l = e` that nothing writes has the interval of `e` here,
    /// a copy; of an array, the values of its elements when `e` is of a
    /// table of constants (the normal form names a row of one). A read
    /// alias of a local or of a chain of indexes of one reads the interval
    /// of its root where it is read. An alias written through has none: its
    /// root is written ([`fixed`]).
    pub fn define(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let(l, e) => {
                if self.fixed.get(l.0 as usize) == Some(&true) {
                    self.vars[l.0 as usize] = self.interval(e).or_else(|| self.leaves(e));
                }
            }
            StmtKind::Alias(l, p) => {
                let root = indexed(p).and_then(|r| *self.roots.get(r.0 as usize)?);
                if let Some(r @ None) = self.roots.get_mut(l.0 as usize) {
                    *r = root;
                }
            }
            StmtKind::Expr(_)
            | StmtKind::Assign(..)
            | StmtKind::If(..)
            | StmtKind::While(..)
            | StmtKind::ForRange { .. }
            | StmtKind::Break(_)
            | StmtKind::Continue(_)
            | StmtKind::Return(_)
            | StmtKind::Leave(_)
            | StmtKind::Drop { .. } => {}
        }
    }

    /// The interval the local `l` has here, of itself or of its root.
    fn local(&self, l: LocalId) -> Option<Iv> {
        let r = (*self.roots.get(l.0 as usize)?)?;
        self.vars.get(r.0 as usize).copied().flatten()
    }

    /// The variable of the loop `of` and its values in its body, the one
    /// choice of this stage and of the verifier (D-15): of `for l in
    /// lo..<hi` (`lo..=hi` when `inclusive`), from the least of `lo` (0 when
    /// not known: `hi` of an interval is unsigned) to the greatest of `hi`
    /// (one less of `..<`); of a `Build` of `n` elements, from 0 to `n - 1`.
    /// Of a `for` of no value of its interval, the body does not run
    /// (`never`): of narrower ends, it does not either (monotone).
    pub fn variable(&self, of: Of<'_>) -> Option<Var> {
        let (local, lo, hi, inclusive) = match of {
            Of::Stmt(Stmt { kind: StmtKind::ForRange { local, lo, hi, inclusive, .. }, .. }) => {
                (local, lo, hi, inclusive)
            }
            // Of `n` 0, none: `fold` made an array literal of it before.
            Of::Expr(Expr { kind: ExprKind::Build { var, n, .. }, .. }) => {
                return Some(Var { local: *var, iv: Iv::below(*n), never: false });
            }
            _ => return None,
        };
        let last = self.interval(hi).map(|h| if *inclusive { Some(h.hi) } else { h.hi.checked_sub(1) });
        let lo = self.interval(lo).map_or(0, |a| a.lo);
        let iv = last.map(|last| last.filter(|&last| lo <= last).map(|hi| Iv { lo, hi }));
        Some(Var { local: *local, iv: iv.flatten(), never: iv == Some(None) })
    }

    /// The body of the `for` of `v` begins.
    pub fn enter(&mut self, v: Var) -> Option<Saved> {
        let i = v.local.0 as usize;
        let was = std::mem::replace(self.vars.get_mut(i)?, v.iv);
        self.never += u32::from(v.never);
        Some(Saved(v, was, std::mem::replace(&mut self.looped[i], true)))
    }

    /// The body of the `for` [`Env::enter`] began ends.
    pub fn leave(&mut self, saved: Option<Saved>) {
        if let Some(Saved(v, iv, looped)) = saved {
            (self.vars[v.local.0 as usize], self.looped[v.local.0 as usize]) = (iv, looped);
            self.never -= u32::from(v.never);
        }
    }

    /// Whether `l` is the variable of a `for` or a `Build` around the node (V-28: not written there).
    pub fn looped(&self, l: LocalId) -> bool {
        self.looped.get(l.0 as usize) == Some(&true)
    }

    /// Whether the value of `index`, of an element of `base`, is below its length here.
    pub fn proved(&self, index: &Expr, base: CTy) -> bool {
        let Ok(&TyKind::Array(_, n)) = self.parts.kind(base) else { return false };
        self.within(index, Iv::below(n))
    }

    /// Whether the node runs: it is in the body of no `for` that does not
    /// run. Only the stage asks: it keeps the checks there, which a C
    /// compiler that cannot see the loop does not run may warn of.
    pub fn runs(&self) -> bool {
        self.never == 0
    }

    /// Whether every value of `e` here is of `r` (of none, none is), the
    /// one question of V-25, V-26 and V-37: always in the body of a `for`
    /// that does not run, where nothing runs.
    pub fn within(&self, e: &Expr, r: Option<Iv>) -> bool {
        self.never > 0 || r.zip(self.interval(e)).is_some_and(|(r, x)| r.lo <= x.lo && x.hi <= r.hi)
    }

    /// The values `e` can have here: of the rules of its node and of its
    /// children (`Env::rule`), else every value of its type (a backend
    /// keeps a value of a narrow type in its width, `design/04-core.md`).
    pub fn interval(&self, e: &Expr) -> Option<Iv> {
        let max = self.max(e.ty)?;
        Some(self.rule(e, max).unwrap_or(Iv { lo: 0, hi: max }))
    }

    /// The closed list of the rules of the node `e` of a type of the greatest `max`.
    fn rule(&self, e: &Expr, max: u64) -> Option<Iv> {
        match &e.kind {
            ExprKind::Lit(Lit::Int(_)) | ExprKind::Const(_) | ExprKind::Call { .. } => match self.tables.atom(e)? {
                Atom::Int(n) => Iv::point(n).fits(max),
                Atom::Const(c) => self.tables.consts.get(c.0 as usize).copied().flatten(),
            },
            ExprKind::Local(l) => self.local(*l),
            // Of the elements of a table of constants (an index out of it panics).
            ExprKind::Index { base, .. } => self.leaves(base)?.fits(max),
            ExprKind::Block(b) => self.values([b]),
            ExprKind::IfExpr { then, else_, .. } => self.values([then, else_]),
            ExprKind::Switch { arms, default, .. } => self.values(arms.iter().map(|(_, b)| b).chain(default)),
            ExprKind::Exits { arms } => {
                let mut vs = Vec::new();
                crate::walk::leaving(arms, &mut |b| vs.extend(crate::walk::left(b)));
                self.joined(vs.into_iter())
            }
            ExprKind::Binary { op, lhs, rhs, .. } => self.binary(*op, lhs, rhs, max),
            // A widening keeps the value (§3.3); of a signed or wider type, none.
            ExprKind::Cast(x) => self.interval(x)?.fits(max),
            ExprKind::Field { base, index } => {
                Iv { lo: 0, hi: u64::from(self.below(base.ty, *index)?).checked_sub(1)? }.fits(max)
            }
            ExprKind::Prim { prim: prim @ (Prim::IntMin(_) | Prim::IntMax(_)), args } => {
                let [a, b] = &args[..] else { return None };
                let (x, y) = (self.interval(&a.expr)?, self.interval(&b.expr)?);
                Some(match prim {
                    Prim::IntMin(_) => Iv { lo: x.lo.min(y.lo), hi: x.hi.min(y.hi) },
                    _ => Iv { lo: x.lo.max(y.lo), hi: x.hi.max(y.hi) },
                })
            }
            ExprKind::Lit(_)
            | ExprKind::Unset
            | ExprKind::Unary(..)
            | ExprKind::Cmp { .. }
            | ExprKind::Logic { .. }
            | ExprKind::Prim { .. }
            | ExprKind::SpanOf(_)
            | ExprKind::FnRef(_)
            | ExprKind::Closure { .. }
            | ExprKind::AsClosure(_)
            | ExprKind::Struct { .. }
            | ExprKind::Variant { .. }
            | ExprKind::Array(_)
            | ExprKind::Repeat { .. }
            | ExprKind::Tuple(_)
            | ExprKind::Tag(_)
            | ExprKind::Payload { .. }
            | ExprKind::Build { .. }
            | ExprKind::Move(_)
            | ExprKind::Dup(_)
            | ExprKind::Panic { .. } => None,
        }
    }

    /// The values the blocks `bs` give, of those that give one: not of a
    /// block that ends in a way out, of no value or of a value that panics
    /// (nothing after runs). Of their values only: a local of a `let` in a
    /// block is defined before (the walks ask after the children).
    fn values<'b>(&self, bs: impl IntoIterator<Item = &'b Block>) -> Option<Iv> {
        self.joined(bs.into_iter().filter(|b| !b.diverges()).filter_map(|b| b.value.as_deref()))
    }

    /// The values `vs` can have, of those not a panic, joined; none of none.
    fn joined<'b>(&self, vs: impl Iterator<Item = &'b Expr>) -> Option<Iv> {
        let mut ivs = vs.filter(|v| !matches!(v.kind, ExprKind::Panic { .. })).map(|v| self.interval(v));
        let first = ivs.next()??;
        ivs.try_fold(first, |a, b| Some(a.join(b?)))
    }

    /// The values of the elements of `e`, an array a chain of indexes reads
    /// of a constant or of a local defined so: those of its table.
    fn leaves(&self, e: &Expr) -> Option<Iv> {
        match &e.kind {
            ExprKind::Index { base, .. } => self.leaves(base),
            ExprKind::Const(c) => self.tables.consts.get(c.0 as usize).copied().flatten(),
            ExprKind::Local(l) => self.local(*l),
            _ => None,
        }
    }

    /// The value of the initializer `e` of a constant, or of the elements of
    /// an array of them at every depth: of an integer, its interval; of
    /// an array, of those of its elements; of a node of another form, none.
    fn table(&self, e: &Expr) -> Option<Iv> {
        if self.max(e.ty).is_some() {
            return self.interval(e);
        }
        match &e.kind {
            ExprKind::Array(xs) => xs.iter().map(|x| self.table(x)).reduce(|a, b| Some(a?.join(b?)))?,
            ExprKind::Repeat { elem, n } => (*n > 0).then(|| self.table(elem))?,
            ExprKind::Const(_) | ExprKind::Index { .. } => self.leaves(e),
            _ => None,
        }
    }

    /// `a op b` of a type of the greatest `max`, from the intervals of both;
    /// of `+`, `*` and `<<` only when the result fits. What does not
    /// overflow is the value of mathematics, whatever the `Overflow` of the
    /// node. A divisor of 0 panics, and nothing after a panic runs: of `/`
    /// and `%`, the value is that of a divisor of 1 or more (`d`; of one
    /// always 0, that of 1: no value is, and it is no wider of a narrower).
    fn binary(&self, op: BinOp, a: &Expr, b: &Expr, max: u64) -> Option<Iv> {
        let (x, y) = (self.interval(a)?, self.interval(b)?);
        let d = Iv { lo: y.lo.max(1), hi: y.hi.max(1) };
        // A shift by one value below the width, which does not panic (`max` has its bits).
        let by = || y.value().filter(|&k| k < u64::from(max.count_ones())).map(|k| k as u32);
        // No more bits than the wider operand.
        let bits = (x.hi.max(y.hi) + 1).next_power_of_two() - 1;
        match op {
            BinOp::BitAnd => Some(match (x.value(), y.value()) {
                (Some(m), Some(n)) => Iv::point(m & n),
                _ => Iv { lo: 0, hi: x.hi.min(y.hi) },
            }),
            BinOp::BitOr => Some(Iv { lo: x.lo.max(y.lo), hi: bits }),
            BinOp::BitXor => Some(Iv { lo: 0, hi: bits }),
            BinOp::Shr => {
                let k = by()?;
                Some(Iv { lo: x.lo >> k, hi: x.hi >> k })
            }
            // `<<` drops the bits it shifts out (§3.4): a value that may lose one wraps below.
            BinOp::Shl => {
                let k = by()?;
                Iv { lo: x.lo.checked_shl(k)?, hi: x.hi.checked_shl(k)? }.fits(max)
            }
            BinOp::Add => Iv { lo: x.lo.checked_add(y.lo)?, hi: x.hi.checked_add(y.hi)? }.fits(max),
            BinOp::Mul => Iv { lo: x.lo.checked_mul(y.lo)?, hi: x.hi.checked_mul(y.hi)? }.fits(max),
            // Not below 0: the least of `a` is at least the greatest of `b`.
            BinOp::Sub => Some(Iv { lo: x.lo.checked_sub(y.hi)?, hi: x.hi.checked_sub(y.lo)? }),
            BinOp::Div => Some(Iv { lo: x.lo / d.hi, hi: x.hi / d.lo }),
            // Below the least divisor, the remainder is the value.
            BinOp::Rem => Some(if x.hi < d.lo { x } else { Iv { lo: 0, hi: x.hi.min(d.hi - 1) } }),
        }
    }

    /// The greatest value of `t` when it is `U8`, `U16` or `U32`.
    fn max(&self, t: CTy) -> Option<u64> {
        match self.parts.kind(t) {
            Ok(TyKind::Int(k @ (IntKind::U8 | IntKind::U16 | IntKind::U32))) => u64::try_from(k.range().1).ok(),
            _ => None,
        }
    }
}

/// What an interval reads of a module, which the stage and the verifier
/// make each once with [`tables`] (D-15, V-25).
pub struct Tables {
    /// By `ConstId`: of a constant of `U8`, `U16` or `U32`, or of an array
    /// of them at any depth, the values of its initializer (`Env::table`),
    /// where no local is known.
    consts: Vec<Option<Iv>>,
    /// By `FnId`: the value of a body of no statement, of a literal or a
    /// constant (`len` of an array); a constant read when asked, so that a
    /// constant may call one and one return a constant. Empty of
    /// [`const_int`]: a call returns none.
    rets: Vec<Option<Atom>>,
    below: Below,
    /// By (function, parameter): the values its callers give it, of the
    /// record of the lowering (`FlowFns::ranges`: of the variable of a
    /// `par~`, from its first value to its last), proved of each call (V-37).
    params: HashMap<(FnId, LocalId), Iv>,
}

/// A literal of an integer not below 0 or a constant: the value of a body
/// of [`Tables::rets`], and what a node of one is ([`Tables::atom`]).
#[derive(Debug, Clone, Copy)]
enum Atom {
    Int(u64),
    Const(ConstId),
}

impl Atom {
    fn of(e: &Expr) -> Option<Atom> {
        match e.kind {
            ExprKind::Lit(Lit::Int(n)) => u64::try_from(n).ok().map(Atom::Int),
            ExprKind::Const(c) => Some(Atom::Const(c)),
            _ => None,
        }
    }
}

impl Tables {
    /// The atom `e` is, or a call of `e` returns: the one reading of a
    /// call of the rules and of the order of [`consts`] (D-15).
    fn atom(&self, e: &Expr) -> Option<Atom> {
        match &e.kind {
            ExprKind::Call { callee: Callee::Fn(g), .. } => *self.rets.get(g.0 as usize)?,
            _ => Atom::of(e),
        }
    }
}

pub fn tables(m: &Module) -> Tables {
    let ranges = m.flows.iter().flat_map(|fl| &fl.fns.ranges);
    let params = ranges.filter_map(|r| {
        let hi = u64::from(r.from) + u64::from(r.count.checked_sub(1)?);
        Some(((r.fn_, r.param), Iv { lo: u64::from(r.from), hi }))
    });
    let mut tables =
        Tables { consts: vec![None; m.consts.len()], rets: rets(m), below: below(m), params: params.collect() };
    consts(m, &mut tables, 0..m.consts.len());
    tables
}

/// The value of the constant `c` of `m`, of `U8`, `U16` or `U32`, when its
/// interval ([`Tables::consts`]) is one value: the one reading of the
/// integer of a named constant, of the lowering's `effects::in_range` and
/// of the intervals (D-15). Of the constants it reads alone, no return of
/// a function read (its table not made at each call: in the lowering the
/// bodies are not all lowered, W8-06 U6).
pub fn const_int(m: &Module, c: ConstId) -> Option<u64> {
    let mut t =
        Tables { consts: vec![None; m.consts.len()], rets: Vec::new(), below: Below::new(), params: HashMap::new() };
    consts(m, &mut t, [c.0 as usize]);
    t.consts.get(c.0 as usize).copied().flatten().and_then(Iv::value)
}

/// [`Tables::rets`] of `m`.
fn rets(m: &Module) -> Vec<Option<Atom>> {
    let ret = |b: &Block| b.value.as_deref().filter(|_| b.stmts.is_empty()).and_then(Atom::of);
    m.fns.iter().map(|f| f.body.as_ref().and_then(ret)).collect()
}

/// [`Tables::consts`] of `m`, of the constants `roots` and those they read.
/// An initializer is read once, after the constants it reads (through a
/// call of [`Tables::rets`] too), in a walk on a stack of its own: a chain
/// of constants is no recursion (R-319), and the answer is the same in any
/// order it is asked. A constant of a cycle (which the analysis rejects)
/// reads none of the cycle; one of another type is not read.
fn consts(m: &Module, t: &mut Tables, roots: impl IntoIterator<Item = usize>) {
    let parts = Parts { tys: &m.tys, types: &m.types };
    let mut seen = vec![false; m.consts.len()];
    let ints = |c: usize, t: &Tables| {
        let mut leaf = m.consts[c].ty;
        while let Ok(&TyKind::Array(e, _)) = parts.kind(leaf) {
            leaf = e;
        }
        Env::new(parts, t, None).max(leaf).is_some()
    };
    for root in roots {
        let mut stack = vec![(root, false)];
        while let Some((c, done)) = stack.pop() {
            if done {
                t.consts[c] = Env::new(parts, t, None).table(&m.consts[c].init);
            } else if !std::mem::replace(&mut seen[c], true) && ints(c, t) {
                stack.push((c, true));
                let mut reads = Vec::new();
                walk_expr(&m.consts[c].init, &mut |e| reads.extend(t.atom(e)));
                let unseen = reads.into_iter().filter_map(|a| match a {
                    Atom::Const(d) => (seen.get(d.0 as usize) == Some(&false)).then_some((d.0 as usize, false)),
                    Atom::Int(_) => None,
                });
                stack.extend(unseen);
            }
        }
    }
}

/// The root of `p` when it is a local or a chain of indexes of one.
fn indexed(p: &Place) -> Option<LocalId> {
    match p {
        Place::Local(l) => Some(*l),
        Place::Index(b, ..) => indexed(b),
        Place::Field(..) | Place::Payload(..) | Place::Pick { .. } => None,
    }
}

/// By (type, field number): the length `N` every value of the field is
/// below, of the fields of the states of the flows of `m` that have one
/// (`StateField::below`). The verifier proves it of every write (V-26).
pub type Below = HashMap<(TypeId, u32), u32>;

fn below(m: &Module) -> Below {
    let fields = m.flows.iter().flat_map(|f| &f.states).flat_map(|(t, fs)| (0..).zip(fs).map(move |(i, f)| (*t, i, f)));
    fields.filter_map(|(t, i, f)| Some(((t, i), f.below?))).collect()
}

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
        let env = Env::new(Parts { tys, types }, &tables, Some((FnId(i as u32), f)));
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
