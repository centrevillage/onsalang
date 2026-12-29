//! The tables an interval reads of a module ([`Tables`]): of the constants,
//! of the returns of functions, of the fields below a length and of the
//! parameters of a record.

use std::collections::HashMap;

use super::{Env, Iv, Val};
use crate::ir::*;
use crate::walk::walk_expr;

/// What an interval reads of a module, which the stage and the verifier
/// make each once with [`tables`] (D-15, V-25).
pub struct Tables {
    /// By `ConstId`: of a constant of `U8`, `U16` or `U32`, or of an array
    /// of them at any depth, the values of its initializer (`Env::table`),
    /// where no local is known.
    pub(super) consts: Vec<Option<Val>>,
    /// By `FnId`: the value of a body of no statement, of a literal or a
    /// constant (`len` of an array); a constant read when asked, so that a
    /// constant may call one and one return a constant. Empty of
    /// [`const_int`]: a call returns none.
    rets: Vec<Option<Atom>>,
    pub(super) below: Below,
    /// By (function, parameter): the values its callers give it, of the
    /// record of the lowering (`FlowFns::ranges`: of the variable of a
    /// `par`, from its first value to its last), proved of each call (V-37).
    pub(super) params: HashMap<(FnId, LocalId), Iv>,
    /// Whether an [`Env`] knows the facts of the conditions a node is under:
    /// of a module in the normal form only (the stage's second pass and
    /// the verifier of it, `design/04-core.md`); else of the rules alone.
    pub(super) facts: bool,
}

/// A literal of an integer not below 0 or a constant: the value of a body
/// of [`Tables::rets`], and what a node of one is ([`Tables::atom`]).
#[derive(Debug, Clone, Copy)]
pub(super) enum Atom {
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
    pub(super) fn atom(&self, e: &Expr) -> Option<Atom> {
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
    // A table initializer is called only by the evaluator, with exactly
    // the indices of its dimensions. Its reads use the same proof as a stage.
    let mut params: HashMap<_, _> = params.collect();
    for c in &m.consts {
        let Some(g) = c.replica_init() else { continue };
        let Some(f) = m.fns.get(g.0 as usize) else { continue };
        for (p, r) in f.params.iter().zip(&c.replicas) {
            let lo = u64::from(r.from);
            params.insert((g, p.local), Iv { lo, hi: lo + u64::from(r.count) - 1 });
        }
    }
    let (rets, below) = (rets(m), below(m));
    let mut tables = Tables { consts: vec![None; m.consts.len()], rets, below, params, facts: false };
    consts(m, &mut tables, 0..m.consts.len());
    tables.facts = m.form == crate::verify::Form::Normal;
    tables
}

/// The value of the constant `c` of `m`, of `U8`, `U16` or `U32`, when its
/// interval ([`Tables::consts`]) is one value: the one reading of the
/// integer of a named constant, of the lowering's `effects::in_range` and
/// of the intervals (D-15). Of the constants it reads alone, no return of
/// a function read (its table not made at each call: in the lowering the
/// bodies are not all lowered, W8-06 U6).
pub fn const_int(m: &Module, c: ConstId) -> Option<u64> {
    let (below, params) = (Below::new(), HashMap::new());
    let mut t = Tables { consts: vec![None; m.consts.len()], rets: Vec::new(), below, params, facts: false };
    consts(m, &mut t, [c.0 as usize]);
    t.consts.get(c.0 as usize).copied().flatten().and_then(Val::value)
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
    let int_range = m.values.int_ranges(&m.tys);
    let ints = |c: usize, t: &Tables| {
        let mut leaf = m.consts[c].ty;
        while let Ok(&TyKind::Array(e, _)) = parts.kind(leaf) {
            leaf = e;
        }
        Env::new(parts, t, None, None).max(leaf).is_some()
    };
    for root in roots {
        let mut stack = vec![(root, false)];
        while let Some((c, done)) = stack.pop() {
            if !done && (std::mem::replace(&mut seen[c], true) || !ints(c, t)) {
                continue;
            }
            let Some(e) = m.consts[c].init_expr() else {
                t.consts[c] = m.consts[c]
                    .value()
                    .and_then(&int_range)
                    .map(|(lo, hi)| Val::Of(Iv { lo: lo as u64, hi: hi as u64 }));
                continue;
            };
            if done {
                t.consts[c] = Env::new(parts, t, None, None).table(e);
            } else {
                stack.push((c, true));
                let mut reads = Vec::new();
                walk_expr(e, &mut |e| reads.extend(t.atom(e)));
                let unseen = reads.into_iter().filter_map(|a| match a {
                    Atom::Const(d) => (seen.get(d.0 as usize) == Some(&false)).then_some((d.0 as usize, false)),
                    Atom::Int(_) => None,
                });
                stack.extend(unseen);
            }
        }
    }
}

/// By (type, field number): the length `N` every value of the field is
/// below, of the fields of the states of the flows of `m` that have one
/// (`StateField::below`) or one inferred of their writes and recorded
/// (`StateField::inferred`, [`super::states`]). The verifier proves it of
/// every write (V-26).
pub type Below = HashMap<(TypeId, u32), u32>;

pub fn below(m: &Module) -> Below {
    let fields = m.flows.iter().flat_map(|f| &f.states).flat_map(|(t, fs)| (0..).zip(fs).map(move |(i, f)| (*t, i, f)));
    fields.filter_map(|(t, i, f)| Some(((t, i), f.below.or(f.inferred)?))).collect()
}
