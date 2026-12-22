//! The normalization after lowering (S-288): the comparisons whose result the
//! types or the identity of the operands decide become constants, a `for`
//! over a range that the types make empty is dropped, a `Build` of no element
//! is an array literal of none, and an assignment of a place to itself is dropped.
//!
//! The source is valid and its meaning is plain (§3.4): an integer, `Bool` or
//! `Char` compared with itself; a value compared with a constant outside or
//! at the edge of the values it can have (`x >= 0` of an unsigned `x`,
//! `x <= I8.MAX`, `(x as I32) < 256` of a `U8`); `for i in lo..0` over an
//! unsigned `i`; `y = y`. A C compiler warns about the same text
//! (`-Wtautological-compare`, `-Wtype-limits`, `-Wself-assign`), and §13.4
//! promises C without a warning for every source that checks. The fold is
//! done in the lowering, so every backend reads the same Core (plan D-15);
//! it does not change a value, so the interpreter's results do not change.
//!
//! - The operands of a folded comparison, and the bounds of a dropped `for`,
//!   are still evaluated, in order, as expression statements (of a block
//!   whose value is the constant): their effects stay.
//! - Only operands that Core knows to be the same binding fold as a
//!   self-comparison: the same local, the same fields of it, or their lengths. An element
//!   (`a[i]`) never does: its index has a check.
//! - The values a value can have are those of its type, or of the type a
//!   widening `as` converted it from (§3.3: the conversion keeps the value).
//!   A constant is a literal, a `const` whose value is one, or the length of
//!   an array (its type has it). Two constants compared fold to the result
//!   (`K0 < K0` of a `const K0`, R-522).
//! - A float never folds: a NaN changes the result of a comparison with
//!   itself, and the edges of a float type are not a C warning.
//! - An assignment of a place to itself becomes the place as an expression
//!   statement.
//! - Once more after the normalization ([`fold_normal`], R-540), which puts
//!   out the statements of a block and leaves its value (`({ …; n }) < n` is
//!   `n < n`). A comparison folds there only of operands that are pure
//!   ([`pure`]), as a block of their statements would break the normal form
//!   (V-09).

use super::build::{bool_lit, lit};
use crate::effects::{pure, steady};
use crate::ir::*;
use crate::prim::Prim;
use crate::walk::{
    ChildMut, PartMut, Role, block_children_mut, expr_children_mut, place_children_mut, stmt_children_mut,
};

/// Fold every function body of `m`.
pub fn fold_module(m: &mut Module) {
    fold(m, false)
}

/// Fold every function body of `m` normalized: what folds leaves no statement.
pub fn fold_normal(m: &mut Module) {
    fold(m, true)
}

/// The result of `lhs op rhs` that the types or the identity of the
/// operands decide, of the fold's judgment: the C backend writes one left
/// unfolded (an operand does something, R-541) with no comparison.
pub fn decided(m: &Module, op: CmpOp, lhs: &Expr, rhs: &Expr) -> Option<bool> {
    Folder { values: &m.values, consts: &m.consts, tys: &m.tys, normal: true }.decided(op, lhs, rhs)
}

fn fold(m: &mut Module, normal: bool) {
    let (consts, tys) = (&m.consts, &m.tys);
    let f = Folder { values: &m.values, consts, tys, normal };
    for def in &mut m.fns {
        if let Some(b) = &mut def.body {
            f.block(b);
        }
    }
}

struct Folder<'m> {
    values: &'m crate::values::Values,
    consts: &'m [ConstDef],
    tys: &'m Types,
    /// After the normalization: a comparison folds only of operands that are pure.
    normal: bool,
}

impl Folder<'_> {
    /// Each part of `b` folded, then the `for`s that never run dropped.
    fn block(&self, b: &mut Block) {
        block_children_mut(b, Role::Read, &mut |p| match p {
            PartMut::Stmt(s) => self.stmt(s),
            PartMut::Value(v, _) => self.expr(v),
        });
        for s in std::mem::take(&mut b.stmts) {
            match s.kind {
                // It never runs: its bounds stay as statements.
                StmtKind::ForRange { lo, hi, inclusive: false, .. } if self.never_runs(&hi) => {
                    b.stmts.extend(self.effects([lo, hi]))
                }
                kind => b.stmts.push(Stmt { span: s.span, kind }),
            }
        }
    }

    /// A `for` over `lo..<hi` whose `hi` is at or below the smallest value of
    /// the loop variable's type never runs (one over `lo..=hi` runs when `lo`
    /// is that value: `hi` alone does not say).
    fn never_runs(&self, hi: &Expr) -> bool {
        matches!((self.constant(hi), limits(hi.ty)), (Some(k), Some((lo, _))) if k <= lo)
    }

    /// The expressions as statements, in order, but those without an effect
    /// or a read (a literal, a `const`).
    fn effects(&self, xs: impl IntoIterator<Item = Expr>) -> Vec<Stmt> {
        xs.into_iter().filter(|x| !steady(x)).map(|x| Stmt { span: x.span, kind: StmtKind::Expr(x) }).collect()
    }

    fn child(&self, c: ChildMut<'_>) {
        match c {
            ChildMut::Expr(x, ..) => self.expr(x),
            ChildMut::Block(b, ..) => self.block(b),
            ChildMut::Place(p, role) => place_children_mut(p, role, &mut |c| self.child(c)),
        }
    }

    /// The parts of `s` folded, then an assignment of a place to itself
    /// made the place as an expression statement: a read of it, of a `Move`
    /// of a local too (`b = move b` leaves `b` as it was). A path is moved
    /// nowhere: one taken out is a block (`drops::take_out`), and its root
    /// is not written after (sema's E0704).
    fn stmt(&self, s: &mut Stmt) {
        stmt_children_mut(s, &mut |c| self.child(c));
        if let StmtKind::Assign(p, e) = &mut s.kind
            && e.read_place().is_some_and(|q| p.same_path(&q))
        {
            let mut e = std::mem::replace(e, lit(Types::UNIT, s.span, Lit::Unit));
            if let ExprKind::Move(Place::Local(l)) = e.kind {
                e.kind = ExprKind::Local(l);
            }
            s.kind = StmtKind::Expr(e);
        }
    }

    /// The parts of `e` folded, then `e` if it is a comparison decided or a
    /// `Build` of no element, whose body C would not read (`-Wunused-parameter`).
    fn expr(&self, e: &mut Expr) {
        expr_children_mut(e, &mut |c| self.child(c));
        if let ExprKind::Build { n: 0, .. } = e.kind {
            e.kind = ExprKind::Array(Vec::new());
        }
        if let ExprKind::Cmp { op, lhs, rhs } = &e.kind
            && let Some(value) = self.decided(*op, lhs, rhs)
            && (!self.normal || pure(lhs, self.tys) && pure(rhs, self.tys))
        {
            let ExprKind::Cmp { lhs, rhs, .. } = std::mem::replace(&mut e.kind, ExprKind::Lit(Lit::Unit)) else {
                unreachable!("matched above")
            };
            let operands = if same_binding(&lhs, &rhs, self.tys) { vec![*lhs] } else { vec![*lhs, *rhs] };
            let stmts = if self.normal { Vec::new() } else { self.effects(operands) };
            let lit = bool_lit(e.span, value);
            e.kind =
                if stmts.is_empty() { lit.kind } else { ExprKind::Block(Block { stmts, value: Some(Box::new(lit)) }) };
        }
    }

    /// The result of `lhs op rhs` when the types or the identity of the
    /// operands decide it; `None` otherwise.
    fn decided(&self, op: CmpOp, lhs: &Expr, rhs: &Expr) -> Option<bool> {
        limits(lhs.ty)?;
        if same_binding(lhs, rhs, self.tys) {
            return Some(matches!(op, CmpOp::Eq | CmpOp::Le | CmpOp::Ge));
        }
        // Written as `x op k`, the constant on the right.
        let (op, x, k) = match (self.constant(lhs), self.constant(rhs)) {
            (_, Some(k)) => (op, lhs, k),
            (Some(k), None) => (mirror(op), rhs, k),
            _ => return None,
        };
        // Of two constants, `x` has its one value (R-522).
        let (lo, hi) = self.constant(x).map_or_else(|| values(x), |a| Some((a, a)))?;
        match op {
            CmpOp::Lt if hi < k => Some(true),
            CmpOp::Lt if lo >= k => Some(false),
            CmpOp::Le if hi <= k => Some(true),
            CmpOp::Le if lo > k => Some(false),
            CmpOp::Gt if lo > k => Some(true),
            CmpOp::Gt if hi <= k => Some(false),
            CmpOp::Ge if lo >= k => Some(true),
            CmpOp::Ge if hi < k => Some(false),
            CmpOp::Eq if k < lo || k > hi => Some(false),
            CmpOp::Ne if k < lo || k > hi => Some(true),
            CmpOp::Eq if lo == k && hi == k => Some(true),
            CmpOp::Ne if lo == k && hi == k => Some(false),
            _ => None,
        }
    }

    /// The value of a constant of an exact type: a literal, a `const` whose
    /// value is one, a widening `as` of one, or the length of an array place.
    fn constant(&self, e: &Expr) -> Option<i128> {
        self.constant_at(e, 0)
    }

    fn constant_at(&self, e: &Expr, depth: usize) -> Option<i128> {
        // A `const` refers to another at most this deep here (the checks of
        // the cycles are the analysis'; this only bounds the walk).
        if depth > 64 {
            return None;
        }
        match &e.kind {
            ExprKind::Lit(Lit::Int(v)) => Some(*v),
            ExprKind::Lit(Lit::Bool(b)) => Some(i128::from(*b)),
            ExprKind::Lit(Lit::Char(c)) => Some(i128::from(u32::from(*c))),
            ExprKind::Const(c) => {
                let def = self.consts.get(c.0 as usize)?;
                let Some(v) = def.value() else { return self.constant_at(def.init_expr()?, depth + 1) };
                let crate::values::ValueNode::Scalar(bits) = *self.values.node(v) else { return None };
                match self.tys.kind(def.ty) {
                    TyKind::Int(k) => Some(crate::values::integer(*k, bits)),
                    TyKind::Bool | TyKind::Char => Some(bits.into()),
                    _ => None,
                }
            }
            ExprKind::Cast(x) if limits(x.ty).is_some() => self.constant_at(x, depth + 1),
            ExprKind::Prim { prim: Prim::Len, args } => {
                match (self.tys.kind(args.first()?.expr.ty), args[0].expr.as_place()) {
                    (TyKind::Array(_, n), Some(p)) if !p.indexed() => Some(i128::from(*n)),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

/// `k op x` as `x op' k`.
fn mirror(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Ge => CmpOp::Le,
        CmpOp::Eq => CmpOp::Eq,
        CmpOp::Ne => CmpOp::Ne,
    }
}

/// The values an exact type has (§3.1, §4.1); `None` for a float and the
/// other types. A `Char` is a scalar value of Unicode, at most U+10FFFF.
fn limits(ty: CTy) -> Option<(i128, i128)> {
    match Types::builtin(ty)? {
        TyKind::Int(k) => Some(k.range()),
        TyKind::Bool => Some((0, 1)),
        TyKind::Char => Some((0, 0x10FFFF)),
        _ => None,
    }
}

/// The values `x` can have: those of the type it was widened from by `as`
/// (§3.3), or of its own type.
fn values(x: &Expr) -> Option<(i128, i128)> {
    match &x.kind {
        ExprKind::Cast(inner) if limits(inner.ty).is_some() => values(inner),
        _ => limits(x.ty),
    }
}

/// Two reads of the same place or its length (R-648). Array lengths stay
/// constants. An element never matches, as its index is checked.
fn same_binding(a: &Expr, b: &Expr, tys: &Types) -> bool {
    let (a, b) = match (&a.kind, &b.kind) {
        (ExprKind::Prim { prim: Prim::Len, args: xs }, ExprKind::Prim { prim: Prim::Len, args: ys }) => {
            let ([x], [y]) = (xs.as_slice(), ys.as_slice()) else { return false };
            if !matches!(tys.kind(x.expr.ty), TyKind::Span(_)) {
                return false;
            }
            (&x.expr, &y.expr)
        }
        _ => (a, b),
    };
    match (a.as_place(), b.as_place()) {
        (Some(p), Some(q)) => p.same_path(&q),
        _ => false,
    }
}

#[cfg(test)]
mod tests;
