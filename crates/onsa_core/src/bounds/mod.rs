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
//! ring, below it; a parameter of the stage of an event the body does not
//! write, from the record of the lowering (V-37; the [`Tables`]). The base
//! of an index of a `Span` or a `Buf` has its length at run time: no index
//! of one is proved. In the body of a `for` that does not run, all is
//! proved ([`Env::within`]), and the stage marks none ([`Env::runs`]). A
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
mod mark;
mod tables;

use std::borrow::Cow;

use crate::alias::{self, resolve};
use crate::effects::writes_none;
use crate::ir::*;
use crate::prim::Prim;
use crate::walk::{Child, Eval, Of, loop_at};

pub use facts::Key;
use facts::{Fact, Facts, Target, targets};

/// Of a question: `None`, of no fact ([`Env::variable`]); else of the facts
/// here and of those of the arms of an `if` it is in ([`Env::arms`]).
type Q<'a> = Option<&'a [(Key, Iv)]>;

/// The facts here.
const HERE: Q<'static> = Some(&[]);

pub(crate) use mark::fixed;
pub use mark::module;
use tables::Atom;
pub use tables::{Tables, const_int, tables};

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
    facts: [Vec<(Key, Iv)>; 2],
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
        let fixed =
            f.and_then(|(_, f)| Some((f.body.as_ref()?, &f.locals[..]))).map_or_else(Vec::new, |(b, ls)| fixed(b, ls));
        let aliases = aliases.map_or_else(
            || Cow::Owned(f.map_or_else(alias::Table::default, |f| alias::table(f.1, parts.tys))),
            Cow::Borrowed,
        );
        let body = f.and_then(|f| f.1.body.as_ref()).filter(|_| tables.facts);
        let facts = body.map(|b| Facts::new(facts::loops(b, &aliases, parts, &fixed)));
        let looped = vec![false; n];
        let mut env = Env { parts, tables, vars: vec![None; n], aliases, never: 0, fixed, looped, facts };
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

    /// The length the values of the field `i` of a value of `base` are below ([`tables::below`]).
    pub fn below(&self, base: CTy, i: u32) -> Option<u32> {
        let Ok(&TyKind::Struct(t)) = self.parts.kind(base) else { return None };
        self.tables.below.get(&(t, i)).copied()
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
                if self.fixed.get(l.0 as usize) == Some(&true) {
                    self.vars[l.0 as usize] = self.interval(e).or_else(|| self.elements(e, HERE));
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
    fn local(&self, l: LocalId, q: Q<'_>) -> Option<Iv> {
        let named = resolve(&self.aliases, &Place::Local(l));
        let mut p = &named;
        while let Place::Index(b, ..) = p {
            p = b;
        }
        let var = match p {
            Place::Local(r) => self.vars.get(r.0 as usize).copied().flatten(),
            _ => None,
        };
        meet(var, self.known(q, || place_key(&named)))
    }

    /// The interval the facts of `q` give the key `key` makes, of one.
    fn known(&self, q: Q<'_>, key: impl FnOnce() -> Option<Key>) -> Option<Iv> {
        let (facts, ov) = (self.facts.as_ref()?, q?);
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
    /// past it, V-09). A fact that leaves no value is not added (B8).
    fn conds(&self, c: &Expr, pos: bool, q: Q<'_>, out: &mut Vec<(Key, Iv)>) {
        match &c.kind {
            ExprKind::Unary(UnOp::Not, x) => self.conds(x, !pos, q, out),
            ExprKind::Logic { op, lhs, rhs } if pos == (*op == LogicOp::And) => {
                self.conds(lhs, pos, q, out);
                self.conds(rhs, pos, q, out);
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
                self.atom(op, lhs, rhs, q, out);
                self.atom(flip, rhs, lhs, q, out);
            }
            _ => {}
        }
    }

    /// The fact of `x op e` of a key `x`, or `x + k` ([`Env::conds`]).
    fn atom(&self, op: CmpOp, x: &Expr, e: &Expr, q: Q<'_>, out: &mut Vec<(Key, Iv)>) {
        let (x, k) = match &x.kind {
            ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Checked, lhs, rhs } => {
                match (&lhs.kind, &rhs.kind) {
                    (_, ExprKind::Lit(Lit::Int(k))) => (&**lhs, *k),
                    (ExprKind::Lit(Lit::Int(k)), _) => (&**rhs, *k),
                    _ => return,
                }
            }
            _ => (x, 0),
        };
        let (Some(key), Ok(k)) = (self.key(x), u64::try_from(k)) else { return };
        let (Some(now), Some(e)) = (self.iv(x, q), self.iv(e, q)) else { return };
        let (lo, hi) = match op {
            CmpOp::Lt => (0, e.hi.checked_sub(k + 1)),
            CmpOp::Le => (0, e.hi.checked_sub(k)),
            CmpOp::Gt => ((e.lo + 1).saturating_sub(k), Some(now.hi)),
            CmpOp::Ge => (e.lo.saturating_sub(k), Some(now.hi)),
            CmpOp::Eq => (e.lo.saturating_sub(k), e.hi.checked_sub(k)),
            CmpOp::Ne => return,
        };
        let Some(iv) = hi.map(|hi| Iv { lo: lo.max(now.lo), hi: hi.min(now.hi) }).filter(|iv| iv.lo <= iv.hi) else {
            return;
        };
        match out.iter_mut().find(|o| o.0 == key) {
            Some(o) => o.1 = meet(Some(o.1), Some(iv)).unwrap_or(o.1),
            None => out.push((key, iv)),
        }
    }

    /// The variable of the loop `of` and its values in its body, the one
    /// choice of this stage and of the verifier (D-15): of `for l in
    /// lo..<hi` (`lo..=hi` when `inclusive`), from the least of `lo` (0 when
    /// not known: `hi` of an interval is unsigned) to the greatest of `hi`
    /// (one less of `..<`); of a `Build` of `n` elements, from 0 to `n - 1`.
    /// Of a `for` of no value of its interval, the body does not run
    /// (`never`): of narrower ends, it does not either (monotone). The
    /// interval has the facts here; `never` none (F7: nor does an empty
    /// meet make one, B8). The ends are atoms of the normal form (V-24, M-4).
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
        let ends = |q| {
            let last = self.iv(hi, q).map(|h| if *inclusive { Some(h.hi) } else { h.hi.checked_sub(1) });
            let lo = self.iv(lo, q).map_or(0, |a| a.lo);
            last.map(|last| last.filter(|&last| lo <= last).map(|hi| Iv { lo, hi }))
        };
        let iv = ends(HERE);
        let never = if self.facts.is_some() { ends(None) } else { iv };
        Some(Var { local: *local, iv: iv.flatten(), never: never == Some(None) })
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
        let cond = (self.facts.is_some() && sides[1].is_some())
            .then(|| Box::new(Cond { k: 0, sides, facts: Default::default(), stays, kept: Vec::new() }));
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
            std::mem::take(&mut cd.facts[usize::from(!pos)]).into_iter().for_each(|(k, iv)| self.put(k, iv));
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
                self.conds(x, pos, HERE, &mut cd.facts[usize::from(!pos)]);
            }
        }
    }

    /// Past the children of `of`, of the frame `fr`: of a `Let`, the facts
    /// of its local end; of an `If` of an arm that stays, its facts kept are
    /// put again, each of its time (a write in the other arm ends it).
    pub fn close(&mut self, fr: Frame, of: Of<'_>) {
        if let Some((facts, aliases, parts)) = self.ending() {
            alias::wrote(aliases, of, None, &mut |w| targets(aliases, parts, w, &mut |x| facts.kill(x)));
        }
        if let (Some(facts), Some(cd)) = (&mut self.facts, fr.cond) {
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

    /// The fact that `k` is of `iv` from here, of a body of facts.
    pub(crate) fn put(&mut self, k: Key, iv: Iv) {
        if let Some(facts) = &mut self.facts {
            facts.put(k, iv);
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
        self.iv(e, HERE)
    }

    /// [`Env::interval`] of the facts of `q`.
    fn iv(&self, e: &Expr, q: Q<'_>) -> Option<Iv> {
        let max = self.max(e.ty)?;
        Some(self.rule(e, max, q).unwrap_or(Iv { lo: 0, hi: max }))
    }

    /// The closed list of the rules of the node `e` of a type of the greatest `max`.
    fn rule(&self, e: &Expr, max: u64, q: Q<'_>) -> Option<Iv> {
        match &e.kind {
            ExprKind::Lit(Lit::Int(_)) | ExprKind::Const(_) | ExprKind::Call { .. } => match self.tables.atom(e)? {
                Atom::Int(n) => Iv::point(n).fits(max),
                Atom::Const(c) => self.tables.consts.get(c.0 as usize).copied().flatten(),
            },
            ExprKind::Local(l) => self.local(*l, q),
            // Of the elements of a table of constants (an index out of it panics).
            ExprKind::Index { base, .. } => self.elements(base, q)?.fits(max),
            ExprKind::Block(b) => self.values([b], q),
            ExprKind::IfExpr { cond, then, else_ } => self.arms(cond, [then, else_], q),
            ExprKind::Switch { arms, default, .. } => self.values(arms.iter().map(|(_, b)| b).chain(default), q),
            ExprKind::Exits { arms } => {
                let mut vs = Vec::new();
                crate::walk::leaving(arms, &mut |b| vs.extend(crate::walk::left(b)));
                self.joined(vs.into_iter(), q)
            }
            ExprKind::Binary { op, lhs, rhs, .. } => self.binary(*op, lhs, rhs, max, q),
            // A widening keeps the value (§3.3); of a signed or wider type, none.
            ExprKind::Cast(x) => self.iv(x, q)?.fits(max),
            ExprKind::Field { base, index } => {
                let below = self.below(base.ty, *index).and_then(Iv::below).and_then(|iv| iv.fits(max));
                meet(below, self.known(q, || self.key(e)))
            }
            ExprKind::Prim { prim: prim @ (Prim::IntMin(_) | Prim::IntMax(_)), args } => {
                let [a, b] = &args[..] else { return None };
                let (x, y) = (self.iv(&a.expr, q)?, self.iv(&b.expr, q)?);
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
    /// block that leaves ([`leaves`]: nothing after runs), nor of one of no
    /// value. Of their values only: a local of a `let` in a block is
    /// defined before (the walks ask after the children).
    fn values<'b>(&self, bs: impl IntoIterator<Item = &'b Block>, q: Q<'_>) -> Option<Iv> {
        self.joined(bs.into_iter().filter(|b| !leaves(b)).filter_map(|b| b.value.as_deref()), q)
    }

    /// The values of the arms `arms` of `if cond` ([`Env::values`]): of
    /// one of no statement whose value writes nothing, of a body of facts,
    /// under the facts of `cond` too, true in the then arm and false in
    /// the else (U3: the value follows the condition, of the same values).
    fn arms(&self, cond: &Expr, arms: [&Block; 2], q: Q<'_>) -> Option<Iv> {
        let Some(ov) = q.filter(|_| self.facts.is_some()) else { return self.values(arms, q) };
        let mut ivs = arms.into_iter().zip([true, false]).filter_map(|(b, pos)| {
            let v = b.value.as_deref().filter(|_| !leaves(b))?;
            if !b.stmts.is_empty() || !writes_none(v, self.parts.tys) {
                return Some(self.iv(v, q));
            }
            let mut ov = ov.to_vec();
            self.conds(cond, pos, q, &mut ov);
            Some(self.iv(v, Some(&ov)))
        });
        let first = ivs.next()??;
        ivs.try_fold(first, |a, b| Some(a.join(b?)))
    }

    /// The values `vs` can have, of those not a panic, joined; none of none.
    /// Of expressions: the values of the ways out of an `Exits` are not of blocks ([`leaves`]).
    fn joined<'b>(&self, vs: impl Iterator<Item = &'b Expr>, q: Q<'_>) -> Option<Iv> {
        let mut ivs = vs.filter(|v| !matches!(v.kind, ExprKind::Panic { .. })).map(|v| self.iv(v, q));
        let first = ivs.next()??;
        ivs.try_fold(first, |a, b| Some(a.join(b?)))
    }

    /// The values of the elements of `e`, an array a chain of indexes reads
    /// of a constant or of a local defined so: those of its table.
    fn elements(&self, e: &Expr, q: Q<'_>) -> Option<Iv> {
        match &e.kind {
            ExprKind::Index { base, .. } => self.elements(base, q),
            ExprKind::Const(c) => self.tables.consts.get(c.0 as usize).copied().flatten(),
            ExprKind::Local(l) => self.local(*l, q),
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
            ExprKind::Const(_) | ExprKind::Index { .. } => self.elements(e, HERE),
            _ => None,
        }
    }

    /// `a op b` of a type of the greatest `max`, from the intervals of both;
    /// of `+`, `*` and `<<` only when the result fits. What does not
    /// overflow is the value of mathematics, whatever the `Overflow` of the
    /// node. A divisor of 0 panics, and nothing after a panic runs: of `/`
    /// and `%`, the value is that of a divisor of 1 or more (`d`; of one
    /// always 0, that of 1: no value is, and it is no wider of a narrower).
    fn binary(&self, op: BinOp, a: &Expr, b: &Expr, max: u64, q: Q<'_>) -> Option<Iv> {
        let (x, y) = (self.iv(a, q)?, self.iv(b, q)?);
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

/// The values of both, of one, or none; of an empty meet, those of `a`.
fn meet(a: Option<Iv>, b: Option<Iv>) -> Option<Iv> {
    let Some((a, b)) = a.zip(b) else { return a.or(b) };
    Some(Iv { lo: a.lo.max(b.lo), hi: a.hi.min(b.hi) }).filter(|m| m.lo <= m.hi).or(Some(a))
}

/// The key of a place of a local and of fields only.
fn place_key(p: &Place) -> Option<Key> {
    match p {
        Place::Local(r) => Some(Key { root: *r, fields: Vec::new() }),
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
