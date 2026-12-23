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
//! is defined ([`Env::define`]), and an alias, from the root of the place
//! it names ([`Env::local`]); a constant, from its initializer, and an element of a table
//! of constants, from those of the table; a call of a function of a
//! literal or a constant, from it; a field of a state below the length of a
//! ring, below it, and one of the greatest value written to it, below one
//! more, of the record of the first pass, which the later pass and the
//! verifier read (of the obligation of a backend to start the result of an
//! `init` at 0, `states.rs`) or guessed and proved of all the writes together
//! (`guess.rs`); a parameter of the stage of an event the body does not
//! write, from the record of the lowering (V-37; the [`Tables`]). The base
//! of an index of a `Buf` has its length at run time: no index of one is
//! proved; of a `Span`, see below. A dead path or an empty join gives [`Val::Never`].
//! The verifier accepts every bound on it, and the stage keeps the check. A
//! name has the facts of what it names and the rules are monotone, which
//! the verifier needs (`design/04-core.md`).
//!
//! Of a body in the normal form, a key ([`Key`]) also has the facts of the
//! conditions it is under ([`Env::conds`]): of an `if`, in its arms and,
//! of one arm that leaves, past it; of a `while`, in its body; of the left
//! operand of a `Logic`, in its right. They rest on the normal form: no
//! node of a condition writes (V-09), the ends of a `for` are atoms (V-24:
//! nothing writes between [`Env::variable`] and its body). A write ends the
//! facts of its root only: an `inout` argument does not overlap another
//! argument of its call (§5.2, E0702), as V-13 and V-21 take.
//!
//! Of such a body, a local of a `Span` of one `let` at most and not
//! written whole is of one length (E0710), the key of `len` of it
//! ([`Env::key`]; no key of a place is one, nor are the values of its
//! elements, [`Env::elements`]): a `let ys = xs` names the key of `xs`, a
//! `let ys = slice(xs, a, b)` has a length of `b - a`, a condition puts a
//! fact of it. A key has a relation to a length ([`Env::rel`]): of `x < len(s)`,
//! of `let n = len(s)` or `min(len(s), _)`, of a `for` to such an end. An
//! index of a span is proved of a relation below its length or below its
//! least length. Nothing but a write of the key ends a relation: a callee
//! does not assign a span parameter whole (§5.3, E0710; C13), so an
//! `inout` span or a write of an element ends no length.
//!
//! The later pass marks too, past a read of a field of a state below a length,
//! the checked sums of a key and a literal it proves not to overflow
//! ([`Env::fits`]: `Overflow::Checked` becomes `Known`), proved again by V-41.
//!
//! O(n), but for the type of the base of an index of a place, found from
//! its root ([`Parts::place`]): one walk finds the locals written
//! ([`fixed`]), one marks. An interval stops at an `Index`, at a `Const`
//! and at a `Call`, and of a block, an `if` or a `match` reads the values
//! only, so each node is in the interval of one index, one `let` or one
//! end of a `for`. But of a body of facts, each `Logic` reads the facts of
//! its left operand ([`Env::conds`]): a node of a condition is read once
//! of each `Logic` it is at the left of, of the size of the condition times
//! the depth of a chain of them at the left (§2.5 and V-22 bound it).
//! The walks recurse: they run after V-22, on a Core of at
//! most `CORE_DEPTH_LIMIT` levels, on the stack of a command.

mod facts;
mod guess;
mod mark;
mod no_fill;
mod states;
mod tables;

use std::borrow::Cow;
use std::cell::RefCell;

use crate::alias::{self, resolve};
use crate::effects::writes_none;
use crate::ir::*;
use crate::prim::Prim;
use crate::walk::{Child, Eval, Of, loop_at};

pub use facts::Key;
use facts::{Fact, Facts, Rel, Target, targets};

/// The fact of a condition: a key, its interval and its relation to a length.
type Put = (Key, Iv, Option<Rel>);

/// Facts of enclosing `if` arms in addition to those here ([`Env::arms`]).
type Q<'a> = &'a [Put];

/// The facts here.
const HERE: Q<'static> = &[];

pub(crate) use mark::fixed;
pub use mark::module;
#[cfg(test)]
pub(crate) use no_fill::VISITS;
pub(crate) use no_fill::{collect_no_fill, no_fill};
pub use states::Unbounded;
use tables::Atom;
pub use tables::{Tables, below as state_bounds, const_int, tables};

/// What the interval rules read of the constants, by `ConstId`.
pub fn const_intervals(m: &Module) -> Vec<Option<Val>> {
    tables(m).consts
}

/// The base of an index, of an expression or of a place: of a local, the
/// stage and the verifier ask `Env::in_range` of it alike (D-15).
#[derive(Debug, Clone, Copy)]
pub enum Base<'a> {
    Expr(&'a Expr),
    Place(&'a Place),
}

impl Base<'_> {
    fn local(self) -> Option<LocalId> {
        match self {
            Base::Expr(Expr { kind: ExprKind::Local(l), .. }) | Base::Place(Place::Local(l)) => Some(*l),
            _ => None,
        }
    }
}

/// The values a node can have: from `lo` to `hi`, `lo <= hi <=` the greatest
/// of its type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Iv {
    pub lo: u64,
    pub hi: u64,
}

/// `Val::Never` is below every interval. Unknown values have the full interval of their type (R-647).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Val {
    Never,
    Of(Iv),
}

impl Val {
    const UNKNOWN_LEN: Val = Val::Of(Iv { lo: 0, hi: u32::MAX as u64 });

    fn meet(self, fact: Option<Iv>) -> Option<Val> {
        match self {
            Val::Never => Some(Val::Never),
            Val::Of(iv) => meet(Some(iv), fact).map(Val::Of),
        }
    }

    fn fits(self, max: u64) -> Option<Val> {
        match self {
            Val::Never => Some(Val::Never),
            Val::Of(iv) => iv.fits(max).map(Val::Of),
        }
    }

    /// A single integer, for const_int and no_fill only.
    fn value(self) -> Option<u64> {
        match self {
            Val::Never => None,
            Val::Of(iv) => iv.value(),
        }
    }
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

    fn intersection(self, o: Iv) -> Option<Iv> {
        let iv = Iv { lo: self.lo.max(o.lo), hi: self.hi.min(o.hi) };
        (iv.lo <= iv.hi).then_some(iv)
    }

    /// The values of either.
    fn join(self, o: Iv) -> Iv {
        Iv { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) }
    }
}

/// The variable of a `for` or a `Build` and its interval in the body
/// ([`Env::variable`]); `Val::Never`: the body does not run.
#[derive(Debug, Clone, Copy)]
pub struct Var {
    pub local: LocalId,
    iv: Option<Val>,
    rel: Option<Rel>,
}

/// What [`Env::enter`] changed, which [`Env::leave`] puts back.
pub struct Saved(Var, Option<Val>, Option<Rel>, bool);

/// What is known of the locals of a function where a node is: the walk that
/// reads it tells it where a statement names a local ([`Env::define`]) and
/// where the body of a `for` begins and ends ([`Env::enter`], [`Env::leave`]).
pub struct Env<'m> {
    parts: Parts<'m>,
    tables: &'m Tables,
    /// During a guess, the field lookups and writes of this walk.
    touched: Option<&'m RefCell<Vec<states::Field>>>,
    /// By `LocalId`: the interval of the local, where it has one.
    vars: Vec<Option<Val>>,
    /// By `LocalId`, as `vars`: its relation to a length (none of no `lens`).
    rels: Vec<Option<Rel>>,
    /// By `LocalId`, of a body of facts: of a span of one length, the key
    /// of its length and its interval where it is defined.
    lens: Vec<Option<(LocalId, Val)>>,
    /// The places the aliases of the function name, made once (M-2).
    aliases: Cow<'m, alias::Table>,
    /// The bodies of a `for` that does not run around the node.
    never: u32,
    /// By `LocalId`: a local nothing writes, of one `let` at most ([`fixed`]).
    fixed: Vec<bool>,
    /// By `LocalId`: the variable of a `for` or a `Build` around the node (V-28).
    looped: Vec<bool>,
    /// The facts of the conditions the node is under, of a body in the
    /// normal form ([`Tables::facts`]).
    facts: Option<Facts>,
}

/// What [`Env::open`] keeps of a node for the walk of its children.
pub struct Frame {
    place: bool,
    /// The node, until the first child a loop runs again ([`loop_at`]).
    at: Option<usize>,
    /// The variable of a `for` or a `Build`.
    var: Option<LocalId>,
    /// Where the facts put in the child go back from, of one not always evaluated.
    mark: Option<usize>,
    /// Of a node of a condition, of a body of facts.
    cond: Option<Box<Cond>>,
}

/// Of an `If`, an `IfExpr`, a `While` or a `Logic`: the facts of its first
/// child, the condition, put in each other child where it is true or false.
struct Cond {
    /// The child the walk is at.
    k: usize,
    /// By child: run where the condition is true, false, or not of it.
    sides: [Option<bool>; 3],
    /// Where the condition is true, and false.
    facts: [Vec<Put>; 2],
    /// Which sides have no possible value.
    dead: [bool; 2],
    /// Of an `If` of one arm that leaves, the other, whose facts hold past it.
    stays: Option<usize>,
    /// The facts of the arm that stays, put again past the `If` (A5).
    kept: Vec<(Key, Fact)>,
}

impl<'m> Env<'m> {
    /// The locals of the body of the function `f`; of none (a `const`), no
    /// local. A parameter the body does not write has the values of its
    /// record from its entry ([`Tables::params`], V-37). Its aliases are
    /// those of `aliases`, the verifier's table, or else of
    /// [`alias::table`] (one table of a function, D-15).
    pub fn new(
        parts: Parts<'m>,
        tables: &'m Tables,
        f: Option<(FnId, &FnDef)>,
        aliases: Option<&'m alias::Table>,
    ) -> Env<'m> {
        let n = f.map_or(0, |f| f.1.locals.len());
        let (fixed, lets) = f
            .and_then(|(_, f)| Some((f.body.as_ref()?, &f.locals[..])))
            .map_or_else(Default::default, |(b, ls)| fixed(b, ls));
        let aliases = aliases.map_or_else(
            || Cow::Owned(f.map_or_else(alias::Table::default, |f| alias::table(f.1, parts.tys))),
            Cow::Borrowed,
        );
        let body = f.and_then(|f| f.1.body.as_ref()).filter(|_| tables.facts);
        let facts = body.map(|b| Facts::new(facts::loops(b, &aliases, parts, &fixed)));
        let looped = vec![false; n];
        let lens = f.filter(|_| facts.is_some()).map_or_else(Vec::new, |(_, f)| {
            let param = |i| f.params.iter().any(|p: &Param| p.local.0 as usize == i);
            let span = |(i, l): (usize, &Local)| {
                let ok = matches!(parts.kind(l.ty), Ok(TyKind::Span(_))) && l.kind == LocalKind::Value;
                (ok && lets[i].saturating_add(u8::from(param(i))) <= 1).then_some((LocalId(i as u32), Val::UNKNOWN_LEN))
            };
            let lens: Vec<_> = f.locals.iter().enumerate().map(span).collect();
            // Of no span of one length, no relation: none asked ([`Env::rel`]).
            if lens.iter().any(Option::is_some) { lens } else { Vec::new() }
        });
        let (vars, rels) = (vec![None; n], vec![None; if lens.is_empty() { 0 } else { n }]);
        let mut env = Env { parts, tables, touched: None, vars, rels, lens, aliases, never: 0, fixed, looped, facts };
        for (id, p) in f.iter().flat_map(|(id, f)| f.params.iter().map(move |p| (*id, p.local))) {
            if env.fixed.get(p.0 as usize) == Some(&true) {
                env.vars[p.0 as usize] = tables.params.get(&(id, p)).copied().map(Val::Of);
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

    /// Past `s`, which may name a local, the one place of the stage and of
    /// the verifier (D-15): a name has the facts of what it names. A local
    /// of one `let l = e` that nothing writes has the interval of `e` here,
    /// a copy; of an array, the values of its elements when `e` is of a
    /// table of constants (the normal form names a row of one). An alias
    /// reads past its root ([`Env::local`]).
    pub fn define(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let(l, e) => {
                let i = l.0 as usize;
                if self.fixed.get(i) == Some(&true) {
                    self.vars[i] = self.interval(e).or_else(|| self.elements(e));
                    let rel = self.rel(e, None);
                    self.rels.get_mut(i).into_iter().for_each(|r| *r = rel);
                }
                if let Some(Some(_)) = self.lens.get(i) {
                    let (key, len) =
                        self.span(Base::Expr(e)).unwrap_or_else(|| (*l, self.slice(e).unwrap_or(Val::UNKNOWN_LEN)));
                    let len = if self.runs() { len } else { Val::Never };
                    self.lens[i] = Some((key, len));
                    if len == Val::Never {
                        self.vars[i] = Some(Val::Never);
                    }
                }
            }
            StmtKind::Alias(..)
            | StmtKind::Expr(_)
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

    /// The interval the local `l` has here, of itself or, of an alias, of
    /// the root of the place it names ([`resolve`], M-2) when that is a
    /// local or a chain of indexes of one (one defines an alias before its
    /// uses, V-04). A written alias has none: its root is written ([`fixed`]).
    /// Of a key, met with its facts ([`Env::known`]).
    fn local(&self, l: LocalId, q: Q<'_>) -> Option<Val> {
        let named = resolve(&self.aliases, &Place::Local(l));
        let fact = self.known(q, || place_key(&named));
        match self.named(&named) {
            Some(v) => v.meet(fact),
            None => fact.map(Val::Of),
        }
    }

    /// The interval of the local at the root of `p`, a local or a chain of
    /// indexes of one, defined so ([`Env::define`]): no fact of a condition.
    fn named(&self, mut p: &Place) -> Option<Val> {
        while let Place::Index(b, ..) = p {
            p = b;
        }
        let Place::Local(r) = p else { return None };
        self.vars.get(r.0 as usize).copied().flatten()
    }

    /// The interval the facts of `q` give the key `key` makes, of one.
    fn known(&self, q: Q<'_>, key: impl FnOnce() -> Option<Key>) -> Option<Iv> {
        let (facts, ov) = (self.facts.as_ref()?, q);
        if facts.none() && ov.is_empty() {
            return None;
        }
        let k = key()?;
        ov.iter().filter(|o| o.0 == k).fold(self.fact(&k), |a, o| meet(a, Some(o.1)))
    }

    /// The key `e` reads, of `U8`, `U16` or `U32`: a local or a chain of
    /// fields of one, past the place an alias names.
    fn key(&self, e: &Expr) -> Option<Key> {
        self.max(e.ty)?;
        if let ExprKind::Prim { prim: Prim::Len, args } = &e.kind {
            return Some(Key::len(self.span(Base::Expr(&args.first()?.expr))?.0));
        }
        let (mut x, mut fields) = (e, Vec::new());
        while let ExprKind::Field { base, index } = &x.kind {
            fields.push(*index);
            x = base;
        }
        let ExprKind::Local(l) = x.kind else { return None };
        let mut k = place_key(&resolve(&self.aliases, &Place::Local(l)))?;
        k.fields.extend(fields.iter().rev());
        Some(k)
    }

    /// The facts where `c`, of `Bool`, is `pos` (§3.2 of the memo, F1, F8),
    /// added to `out`, the one reading of the walks and of the arms of an
    /// `if` (U3): through `!`, and the operands of a true `&&` and a false
    /// `||`; of an atom, a comparison but `!=` of a key, or of a checked `+`
    /// of a key and a literal (A2: true, it did not overflow), and a value,
    /// each of the other its interval here (evaluated once, nothing written
    /// past it, V-09). Return false if the facts leave no value (R-647, B8).
    fn conds(&self, c: &Expr, pos: bool, q: Q<'_>, out: &mut Vec<Put>) -> bool {
        match &c.kind {
            ExprKind::Unary(UnOp::Not, x) => self.conds(x, !pos, q, out),
            ExprKind::Logic { op, lhs, rhs } if pos == (*op == LogicOp::And) => {
                self.conds(lhs, pos, q, out) && self.conds(rhs, pos, q, out)
            }
            ExprKind::Cmp { op, lhs, rhs } => {
                use CmpOp::*;
                let op = match (pos, *op) {
                    (true, op) => op,
                    (false, Lt) => Ge,
                    (false, Le) => Gt,
                    (false, Gt) => Le,
                    (false, Ge) => Lt,
                    (false, Eq | Ne) => Ne,
                };
                let flip = match op {
                    Lt => Gt,
                    Le => Ge,
                    Gt => Lt,
                    Ge => Le,
                    Eq | Ne => op,
                };
                self.atom(op, lhs, rhs, q, out) && self.atom(flip, rhs, lhs, q, out)
            }
            _ => true,
        }
    }

    /// The fact of `x op e` of a key `x`, or `x + k` ([`Env::conds`]), and
    /// of `x` at most `e`, its relation of `e` to a length ([`Env::rel`]).
    fn atom(&self, op: CmpOp, x: &Expr, e: &Expr, q: Q<'_>, out: &mut Vec<Put>) -> bool {
        let (x, k) = raised(x).unwrap_or((x, 0));
        let (Some(key), Ok(k)) = (self.key(x), u64::try_from(k)) else { return true };
        let below = matches!(op, CmpOp::Lt | CmpOp::Le | CmpOp::Eq).then(|| self.rel(e, None));
        let rel = below.flatten().map(|(s, st)| (s, st || op == CmpOp::Lt || k > 0));
        let (now, e) = match (self.iv(x, q), self.iv(e, q)) {
            (Some(Val::Never), _) | (_, Some(Val::Never)) => return false,
            (Some(Val::Of(x)), Some(Val::Of(e))) => (x, e),
            (None, _) | (_, None) => return true,
        };
        let (lo, hi) = match op {
            CmpOp::Lt => (0, e.hi.checked_sub(k + 1)),
            CmpOp::Le => (0, e.hi.checked_sub(k)),
            CmpOp::Gt => ((e.lo + 1).saturating_sub(k), Some(now.hi)),
            CmpOp::Ge => (e.lo.saturating_sub(k), Some(now.hi)),
            CmpOp::Eq => (e.lo.saturating_sub(k), e.hi.checked_sub(k)),
            CmpOp::Ne => return true,
        };
        let Some(hi) = hi else { return false };
        let Some(iv) = now.intersection(Iv { lo, hi }) else { return false };
        match out.iter_mut().find(|o| o.0 == key) {
            Some(o) => {
                let Some(iv) = o.1.intersection(iv) else { return false };
                (o.1, o.2) = (iv, o.2.filter(|r| r.1).or(rel).or(o.2));
            }
            None => out.push((key, iv, rel)),
        }
        true
    }

    /// The variable of the loop `of` and its values in its body, the one
    /// choice of this stage and of the verifier (D-15): of `for l in
    /// lo..<hi` (`lo..=hi` when `inclusive`), from the least of `lo` (0 when
    /// not known: `hi` of an interval is unsigned) to the greatest of `hi`
    /// (one less of `..<`); of a `Build` of `n` elements, from 0 to `n - 1`.
    /// Of a `for` of no value of its interval, the body does not run
    /// (`Val::Never`): of narrower ends, it does not either (monotone).
    /// Use the facts here (R-647, F7). The ends are atoms of the normal form (V-24, M-4).
    pub fn variable(&self, of: Of<'_>) -> Option<Var> {
        let (local, lo, hi, inclusive) = match of {
            Of::Stmt(Stmt { kind: StmtKind::ForRange { local, lo, hi, inclusive, .. }, .. }) => {
                (local, lo, hi, inclusive)
            }
            // Of `n` 0, none: `fold` made an array literal of it before.
            Of::Expr(Expr { kind: ExprKind::Build { var, n, .. }, .. }) => {
                return Some(Var { local: *var, iv: Iv::below(*n).map(Val::Of), rel: None });
            }
            _ => return None,
        };
        let body = |lo, hi: u64| {
            let last = if *inclusive { Some(hi) } else { hi.checked_sub(1) };
            last.filter(|&hi| lo <= hi).map_or(Val::Never, |hi| Val::Of(Iv { lo, hi }))
        };
        let iv = match (self.interval(lo), self.interval(hi)) {
            (Some(Val::Never), _) | (_, Some(Val::Never)) => Some(Val::Never),
            (Some(Val::Of(l)), Some(Val::Of(h))) => Some(body(l.lo, h.hi)),
            (None, Some(Val::Of(h))) => Some(body(0, h.hi)),
            (_, None) => None,
        };
        let rel = self.rel(hi, None).map(|(s, st)| (s, st || !*inclusive));
        Some(Var { local: *local, iv, rel })
    }

    /// The body of the `for` of `v` begins.
    pub fn enter(&mut self, v: Var) -> Option<Saved> {
        let i = v.local.0 as usize;
        let was = std::mem::replace(self.vars.get_mut(i)?, v.iv);
        self.never += u32::from(v.iv == Some(Val::Never));
        let rel = self.rels.get_mut(i).and_then(|r| std::mem::replace(r, v.rel));
        Some(Saved(v, was, rel, std::mem::replace(&mut self.looped[i], true)))
    }

    /// The body of the `for` [`Env::enter`] began ends.
    pub fn leave(&mut self, saved: Option<Saved>) {
        if let Some(Saved(v, iv, rel, looped)) = saved {
            let i = v.local.0 as usize;
            (self.vars[i], self.looped[i]) = (iv, looped);
            self.rels.get_mut(i).into_iter().for_each(|r| *r = rel);
            self.never -= u32::from(v.iv == Some(Val::Never));
        }
    }

    /// The node `of` begins, before its children: the stage and the verifier
    /// tell their `Env` the same at the same places, each child ([`Env::child`],
    /// [`Env::child_done`]) and its end ([`Env::close`]) (D-15).
    pub fn open(&self, of: Of<'_>) -> Frame {
        let var = match of {
            Of::Stmt(Stmt { kind: StmtKind::ForRange { local: l, .. }, .. })
            | Of::Expr(Expr { kind: ExprKind::Build { var: l, .. }, .. }) => Some(*l),
            _ => None,
        };
        let sides = match of {
            Of::Stmt(Stmt { kind: StmtKind::If(..), .. }) | Of::Expr(Expr { kind: ExprKind::IfExpr { .. }, .. }) => {
                [None, Some(true), Some(false)]
            }
            Of::Stmt(Stmt { kind: StmtKind::While(..), .. }) => [None, Some(true), None],
            Of::Expr(Expr { kind: ExprKind::Logic { op, .. }, .. }) => [None, Some(*op == LogicOp::And), None],
            _ => [None; 3],
        };
        let stays = match of {
            Of::Stmt(Stmt { kind: StmtKind::If(_, a, b), .. }) => match (leaves(a), leaves(b)) {
                (false, true) => Some(1),
                (true, false) => Some(2),
                _ => None,
            },
            _ => None,
        };
        let cond = (self.facts.is_some() && sides[1].is_some()).then(|| {
            Box::new(Cond { k: 0, sides, facts: Default::default(), dead: [false; 2], stays, kept: Vec::new() })
        });
        Frame { place: matches!(of, Of::Place), at: Some(loop_at(of)), var, mark: None, cond }
    }

    /// Before the child `c` of the node of `fr`: of the first a loop runs
    /// again, the facts of what the loop writes end, and of its variable;
    /// of one not always evaluated, the facts put in it end past it; of a
    /// part a condition is true or false in, its facts are put.
    pub fn child(&mut self, fr: &mut Frame, c: &Child<'_>) {
        if c.eval() == Eval::Loop
            && let Some(at) = fr.at.take()
            && let Some((facts, ..)) = self.ending()
        {
            facts.entry(at);
            if let Some(l) = fr.var {
                facts.kill(Target::Root(l));
            }
        }
        let Some(facts) = &mut self.facts else { return };
        fr.mark = (c.eval() != Eval::Always).then(|| facts.mark());
        if let Some(cd) = &mut fr.cond
            && let Some(&Some(pos)) = cd.sides.get(cd.k)
        {
            let side = usize::from(!pos);
            if cd.dead[side] {
                facts.stop();
            } else {
                std::mem::take(&mut cd.facts[side]).into_iter().for_each(|(k, iv, r)| self.put(k, iv, r));
            }
        }
    }

    /// Past the child `c` of the node of `fr`: the facts of what it writes
    /// end ([`alias::child_wrote`], [`targets`]), and those put in it if it
    /// is not always evaluated: of the arm of an `If` that stays past it,
    /// those of no write kept for [`Env::close`] (A5). Of a condition, its facts.
    pub fn child_done(&mut self, fr: &mut Frame, c: &Child<'_>) {
        if !fr.place
            && let Some((facts, aliases, parts)) = self.ending()
        {
            alias::child_wrote(aliases, c, &mut |w| targets(aliases, parts, w, &mut |x| facts.kill(x)));
        }
        let Some(facts) = &mut self.facts else { return };
        let k = fr.cond.as_mut().map(|cd| {
            cd.k += 1;
            cd.k - 1
        });
        if let Some(mark) = fr.mark.take() {
            if let Some(cd) = fr.cond.as_mut().filter(|cd| cd.stays.is_some() && cd.stays == k) {
                cd.kept = facts.live(mark);
            }
            facts.back(mark);
        }
        if let (Some(cd), Some(0), Child::Expr(x, ..)) = (&mut fr.cond, k, c) {
            for pos in [true, false].into_iter().filter(|&p| cd.sides.contains(&Some(p))) {
                let side = usize::from(!pos);
                cd.dead[side] = !self.conds(x, pos, HERE, &mut cd.facts[side]);
            }
        }
    }

    /// Past the children of `of`, of the frame `fr`: of a `Let` or an assignment,
    /// the facts of its target end; of an `If` of an arm that stays, its facts kept are
    /// put again, each of its time (a write in the other arm ends it).
    pub fn close(&mut self, fr: Frame, of: Of<'_>) {
        if let Some((facts, aliases, parts)) = self.ending() {
            alias::wrote(aliases, of, None, &mut |w| targets(aliases, parts, w, &mut |x| facts.kill(x)));
        }
        if let (Some(cd), Some(facts)) = (fr.cond, &mut self.facts) {
            facts.restore(cd.kept);
        }
    }

    /// The facts, of a body of facts where a write may end one: some is
    /// here or to put back ([`Facts::idle`]). Of none, the walks end
    /// nothing, and do not find what is written (the one place, D-15).
    fn ending(&mut self) -> Option<(&mut Facts, &alias::Table, Parts<'m>)> {
        let Env { facts: Some(facts), aliases, parts, .. } = self else { return None };
        (!facts.idle()).then_some((facts, aliases, *parts))
    }

    /// The fact that `k` is of `iv` and `rel` from here, of a body of facts.
    pub(crate) fn put(&mut self, k: Key, iv: Iv, rel: Option<Rel>) {
        if let Some(facts) = &mut self.facts {
            facts.put(k, iv, rel);
        }
    }

    /// The interval of `k` here, of a fact put and of no write since.
    pub(crate) fn fact(&self, k: &Key) -> Option<Iv> {
        self.facts.as_ref()?.get(k)
    }

    /// Whether `l` is the variable of a `for` or a `Build` around the node (V-28: not written there).
    pub fn looped(&self, l: LocalId) -> bool {
        self.looped.get(l.0 as usize) == Some(&true)
    }

    /// Whether the value of `index`, of an element of `base` of the type
    /// `ty`, is below its length here: of a span, a local of one length
    /// ([`Env::span`]), of a relation below its length ([`Env::rel`]) or
    /// below its least length.
    pub fn proved(&self, index: &Expr, ty: CTy, base: Base<'_>) -> bool {
        match self.interval(index) {
            Some(Val::Never) => true,
            Some(Val::Of(x)) => self.in_range(index, x, ty, base),
            None => false,
        }
    }

    fn in_range(&self, index: &Expr, x: Iv, ty: CTy, base: Base<'_>) -> bool {
        match self.parts.kind(ty) {
            Ok(&TyKind::Array(_, n)) => x.hi < u64::from(n),
            Ok(TyKind::Span(_)) => {
                let Some(s) = self.span(base) else { return false };
                match self.length(s, HERE) {
                    Some(Val::Never) => true,
                    Some(Val::Of(n)) if x.hi < n.lo => true,
                    Some(Val::Of(_)) | None => self.rel(index, Some(s.0)).is_some_and(|r| r.1),
                }
            }
            _ => false,
        }
    }

    /// Whether the sum `e` of a key and a literal ([`raised`]) does not
    /// overflow here, the one question of the stage and of V-41 (D-15): of
    /// no other form, so that it reads a key and a literal only (a node is
    /// read of one sum). The rule of a `+` has a value only of one that
    /// fits, or of a key of no value.
    pub fn fits(&self, e: &Expr) -> bool {
        let (Some((x, _)), Some(max)) = (raised(e), self.max(e.ty)) else { return false };
        !self.runs() || self.key(x).is_some() && self.rule(e, max, HERE).is_some()
    }

    /// Neither in an empty loop nor under contradictory conditions.
    /// The stage keeps checks where nothing runs (a C compiler may warn).
    pub fn runs(&self) -> bool {
        self.never == 0 && !self.facts.as_ref().is_some_and(Facts::stopped)
    }

    /// Whether every value of `e` here is of `r` (of none, none is), the
    /// question of V-26 and V-37: always true of `Val::Never`.
    pub fn within(&self, e: &Expr, r: Option<Iv>) -> bool {
        match self.interval(e) {
            Some(Val::Never) => true,
            Some(Val::Of(x)) => r.is_some_and(|r| r.lo <= x.lo && x.hi <= r.hi),
            None => false,
        }
    }

    /// The values `e` can have here: of the rules of its node and of its
    /// children (`Env::rule`), else every value of its type (a backend
    /// keeps a value of a narrow type in its width, `design/04-core.md`).
    pub fn interval(&self, e: &Expr) -> Option<Val> {
        if self.runs() { self.iv(e, HERE) } else { Some(Val::Never) }
    }

    /// [`Env::interval`] of the facts of `q`.
    fn iv(&self, e: &Expr, q: Q<'_>) -> Option<Val> {
        let max = self.max(e.ty)?;
        Some(self.rule(e, max, q).unwrap_or(Val::Of(Iv { lo: 0, hi: max })))
    }

    /// The closed list of the rules of the node `e` of a type of the greatest `max`.
    fn rule(&self, e: &Expr, max: u64, q: Q<'_>) -> Option<Val> {
        match &e.kind {
            ExprKind::Lit(Lit::Int(_)) | ExprKind::Const(_) | ExprKind::Call { .. } => match self.tables.atom(e)? {
                Atom::Int(n) => Iv::point(n).fits(max).map(Val::Of),
                Atom::Const(c) => self.tables.consts.get(c.0 as usize).copied().flatten(),
            },
            ExprKind::Local(l) => self.local(*l, q),
            // Of the elements of a table of constants (an index out of it panics).
            ExprKind::Index { base, .. } => self.elements(base)?.fits(max),
            ExprKind::Block(b) => self.values([b], q),
            ExprKind::IfExpr { cond, then, else_ } => self.arms(cond, [then, else_], q),
            ExprKind::Switch { arms, default, .. } => self.values(arms.iter().map(|(_, b)| b).chain(default), q),
            ExprKind::Exits { arms } => {
                let mut vs = Vec::new();
                crate::walk::leaving(arms, &mut |b| vs.extend(crate::walk::left(b)));
                let exits = vs.into_iter().filter(|v| !matches!(v.kind, ExprKind::Panic { .. }));
                Self::joined(exits.map(|v| self.iv(v, q)))
            }
            ExprKind::Binary { op, lhs, rhs, .. } => self.binary(*op, lhs, rhs, max, q),
            // A widening keeps the value (§3.3); of a signed or wider type, none.
            ExprKind::Cast(x) => self.iv(x, q)?.fits(max),
            ExprKind::Field { base, index } => {
                let below = self.below(base.ty, *index).and_then(Iv::below).and_then(|iv| iv.fits(max));
                meet(below, self.known(q, || self.key(e))).map(Val::Of)
            }
            ExprKind::Prim { prim: Prim::Len, args } => self.length(self.span(Base::Expr(&args.first()?.expr))?, q),
            ExprKind::Prim { prim: prim @ (Prim::IntMin(_) | Prim::IntMax(_)), args } => {
                let [a, b] = &args[..] else { return None };
                let (x, y) = match (self.iv(&a.expr, q)?, self.iv(&b.expr, q)?) {
                    (Val::Never, _) | (_, Val::Never) => return Some(Val::Never),
                    (Val::Of(x), Val::Of(y)) => (x, y),
                };
                Some(Val::Of(match prim {
                    Prim::IntMin(_) => Iv { lo: x.lo.min(y.lo), hi: x.hi.min(y.hi) },
                    _ => Iv { lo: x.lo.max(y.lo), hi: x.hi.max(y.hi) },
                }))
            }
            ExprKind::Lit(_)
            | ExprKind::ConstOnPath(_)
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
            | ExprKind::Event { .. }
            | ExprKind::Variant { .. }
            | ExprKind::Array(_)
            | ExprKind::Repeat { .. }
            | ExprKind::Tuple(_)
            | ExprKind::EventRead(..)
            | ExprKind::Tag(_)
            | ExprKind::Payload { .. }
            | ExprKind::Build { .. }
            | ExprKind::Move(_)
            | ExprKind::RefOf(_)
            | ExprKind::Dup(_)
            | ExprKind::Panic { .. } => None,
        }
    }

    /// The values the blocks `bs` give, of those that give one: not of a
    /// block that leaves ([`leaves`]: nothing after runs), nor of one of no
    /// value. Of their values only: a local of a `let` in a block is
    /// defined before (the walks ask after the children).
    fn values<'b>(&self, bs: impl IntoIterator<Item = &'b Block>, q: Q<'_>) -> Option<Val> {
        let vs = bs.into_iter().filter(|b| !leaves(b)).filter_map(|b| b.value.as_deref());
        Self::joined(vs.map(|v| self.iv(v, q)))
    }

    /// The values of the arms `arms` of `if cond` ([`Env::values`]): of
    /// one of no statement whose value writes nothing, of a body of facts,
    /// under the facts of `cond` too, true in the then arm and false in
    /// the else (U3: the value follows the condition, of the same values).
    /// Skip contradictory arms. An empty join gives `Val::Never`.
    fn arms(&self, cond: &Expr, arms: [&Block; 2], q: Q<'_>) -> Option<Val> {
        if self.facts.is_none() {
            return self.values(arms, q);
        }
        let ivs = arms.into_iter().zip([true, false]).filter_map(|(b, pos)| {
            let v = b.value.as_deref().filter(|_| !leaves(b))?;
            if !b.stmts.is_empty() || !writes_none(v, self.parts.tys) {
                return Some(self.iv(v, q));
            }
            let mut ov = q.to_vec();
            self.conds(cond, pos, q, &mut ov).then(|| self.iv(v, &ov))
        });
        Self::joined(ivs)
    }

    /// Of `base` a local of a span of one length, the key of its length and
    /// its interval where it is defined: the one place that reads which
    /// local is the key of a length (`lens`, D-15).
    fn span(&self, base: Base<'_>) -> Option<(LocalId, Val)> {
        self.lens.get(base.local()?.0 as usize).copied().flatten()
    }

    /// The length of `slice(s, a, b)` if it does not panic: `b - a`.
    fn slice(&self, e: &Expr) -> Option<Val> {
        let ExprKind::Prim { prim: Prim::Slice, args } = &e.kind else { return None };
        let [_, a, b] = &args[..] else { return None };
        match (self.interval(&a.expr)?, self.interval(&b.expr)?) {
            (Val::Never, _) | (_, Val::Never) => Some(Val::Never),
            (Val::Of(a), Val::Of(b)) => {
                Some(Val::Of(Iv { lo: b.lo.saturating_sub(a.hi), hi: b.hi.saturating_sub(a.lo) }))
            }
        }
    }

    /// The length of the span of the key `s.0` here: where it is defined,
    /// `s.1`, met with its facts.
    fn length(&self, s: (LocalId, Val), q: Q<'_>) -> Option<Val> {
        s.1.meet(self.known(q, || Some(Key::len(s.0))))
    }

    /// The relation of `e` here to the length of a span, of the key `to`
    /// if some: of `len(s)`, at most it; of `min`, of an operand; of a
    /// key, of its fact, and of a local, of its `let` or `for` (`rels`).
    fn rel(&self, e: &Expr, to: Option<LocalId>) -> Option<Rel> {
        if self.lens.is_empty() {
            return None;
        }
        let best = |rs: &mut dyn Iterator<Item = Rel>| rs.filter(|r| to.is_none_or(|s| r.0 == s)).max_by_key(|r| r.1);
        match &e.kind {
            ExprKind::Prim { prim: Prim::Len, .. } => best(&mut self.key(e).map(|k| (k.root, false)).into_iter()),
            ExprKind::Prim { prim: Prim::IntMin(_), args } => {
                best(&mut args.iter().filter_map(|a| self.rel(&a.expr, to)))
            }
            ExprKind::Local(_) | ExprKind::Field { .. } => {
                let k = self.key(e)?;
                let local = k.fields.is_empty().then(|| self.rels.get(k.root.0 as usize).copied().flatten());
                best(&mut self.facts.as_ref().and_then(|f| f.rel(&k)).into_iter().chain(local.flatten()))
            }
            _ => None,
        }
    }

    /// Only arms that give a value contribute to the join.
    fn joined(mut vs: impl Iterator<Item = Option<Val>>) -> Option<Val> {
        vs.try_fold(Val::Never, |a, b| match (a, b?) {
            (Val::Never, v) | (v, Val::Never) => Some(v),
            (Val::Of(x), Val::Of(y)) => Some(Val::Of(x.join(y))),
        })
    }

    /// The values of the elements of `e`, an array a chain of indexes reads
    /// of a constant or of a local defined so: those of its table ([`Env::named`]).
    fn elements(&self, e: &Expr) -> Option<Val> {
        match &e.kind {
            ExprKind::Index { base, .. } => self.elements(base),
            ExprKind::Const(c) => self.tables.consts.get(c.0 as usize).copied().flatten(),
            ExprKind::Local(l) => self.named(&resolve(&self.aliases, &Place::Local(*l))),
            _ => None,
        }
    }

    /// The value of the initializer `e` of a constant, or of the elements of
    /// an array of them at every depth: of an integer, its interval; of
    /// an array, of those of its elements; of a node of another form, none.
    fn table(&self, e: &Expr) -> Option<Val> {
        if self.max(e.ty).is_some() {
            return self.interval(e);
        }
        match &e.kind {
            // Empty arrays have no rule, as in Values::int_ranges after evaluation.
            ExprKind::Array(xs) if !xs.is_empty() => Self::joined(xs.iter().map(|x| self.table(x))),
            ExprKind::Repeat { elem, n } => (*n > 0).then(|| self.table(elem))?,
            ExprKind::Const(_) | ExprKind::Index { .. } => self.elements(e),
            _ => None,
        }
    }

    /// `a op b` of a type of the greatest `max`, from the intervals of both;
    /// of `+`, `*` and `<<` only when the result fits. What does not
    /// overflow is the value of mathematics, whatever the `Overflow` of the
    /// node. A divisor of 0 panics, and nothing after a panic runs: of `/`
    /// and `%`, the value is that of a divisor of 1 or more (`d`; of one
    /// always 0, that of 1: no value is, and it is no wider of a narrower).
    fn binary(&self, op: BinOp, a: &Expr, b: &Expr, max: u64, q: Q<'_>) -> Option<Val> {
        let (x, y) = match (self.iv(a, q)?, self.iv(b, q)?) {
            (Val::Never, _) | (_, Val::Never) => return Some(Val::Never),
            (Val::Of(x), Val::Of(y)) => (x, y),
        };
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
        .map(Val::Of)
    }

    /// [`int_max`] of `t`.
    fn max(&self, t: CTy) -> Option<u64> {
        int_max(self.parts, t)
    }
}

/// The greatest value of `t` when it is `U8`, `U16` or `U32`: of a node of an interval, and of a field inferred.
fn int_max(parts: Parts<'_>, t: CTy) -> Option<u64> {
    match parts.kind(t) {
        Ok(TyKind::Int(k @ (IntKind::U8 | IntKind::U16 | IntKind::U32))) => u64::try_from(k.range().1).ok(),
        _ => None,
    }
}

/// The values of both, of one, or none; of an empty meet, those of `a`.
fn meet(a: Option<Iv>, b: Option<Iv>) -> Option<Iv> {
    let Some((a, b)) = a.zip(b) else { return a.or(b) };
    a.intersection(b).or(Some(a))
}

/// Of `x + k` of a literal `k` on either side, `x` and `k`: of a sum that
/// does not overflow where its value is read (it panics, or is proved, V-41).
fn raised(e: &Expr) -> Option<(&Expr, i128)> {
    let ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Checked | Overflow::Known, lhs, rhs } = &e.kind else {
        return None;
    };
    match (&lhs.kind, &rhs.kind) {
        (_, ExprKind::Lit(Lit::Int(k))) => Some((lhs, *k)),
        (ExprKind::Lit(Lit::Int(k)), _) => Some((rhs, *k)),
        _ => None,
    }
}

/// The key of the value of a place of a local and of fields only (never a length).
fn place_key(p: &Place) -> Option<Key> {
    match p {
        Place::Local(r) => Some(Key { root: *r, fields: Vec::new(), len: false }),
        Place::Field(b, i) => place_key(b).map(|mut k| (k.fields.push(*i), k).1),
        Place::Index(..) | Place::Payload(..) | Place::Pick { .. } => None,
    }
}

/// Whether nothing runs past the block `b`, the one judgement of the walks
/// and of the values of blocks (D-15): it ends in a way out or a panic.
fn leaves(b: &Block) -> bool {
    let panics = |e: Option<&Expr>| matches!(e, Some(Expr { kind: ExprKind::Panic { .. }, .. }));
    let last = match b.stmts.last() {
        Some(Stmt { kind: StmtKind::Expr(e), .. }) => Some(e),
        _ => None,
    };
    b.diverges() || panics(b.value.as_deref()) || panics(last)
}
