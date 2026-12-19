//! The helpers that read or make the C text: the operands, the values
//! evaluated once, the lvalues of the chains, the conditions, the names.

use super::*;

impl<'a, 'm> FnEmitter<'a, 'm> {
    /// The operands, left to right. Nothing else keeps their order: what a
    /// tree writes as statements before them (a call, an element made apart,
    /// the loop of a `Repeat`, `parts`) writes no place of the caller (V-09,
    /// V-10), so an operand read before reads the same value after them.
    pub(super) fn operands(&mut self, es: &[&Expr]) -> R<Vec<String>> {
        es.iter().map(|e| self.expr(e)).collect()
    }

    /// The value of `e` in a new temporary, declared as a `let` is.
    pub(super) fn named(&mut self, e: &Expr) -> R<String> {
        let (t, _) = self.temp(e.ty);
        self.declare(&t, e.ty, Some(e))?;
        Ok(t)
    }

    /// The element of a `Repeat`, whose text is written for each element but
    /// which is evaluated once (§3.5): a literal, a constant or a local as it
    /// is, another expression in a temporary.
    pub(super) fn once(&mut self, e: &Expr) -> R<String> {
        match e.kind {
            ExprKind::Lit(_) | ExprKind::Const(_) | ExprKind::Local(_) => self.expr(e),
            _ => self.named(e),
        }
    }

    /// The C lvalue of `e`, a child read as a place (`walk::read_as_place`),
    /// which the normal form makes a chain of a local or a constant (N6,
    /// V-31): another expression is an internal error, at its span.
    pub(super) fn lvalue(&mut self, e: &Expr) -> R<String> {
        match &e.kind {
            ExprKind::Local(_) | ExprKind::Const(_) => self.expr(e),
            ExprKind::Field { base, index } => {
                if let ExprKind::Local(l) = base.kind
                    && let Some(names) = self.split.get(&l)
                {
                    return Ok(names[*index as usize].clone());
                }
                let bs = match &base.kind {
                    ExprKind::Local(l) => self.base_of_local(*l)?,
                    _ => (self.lvalue(base)?, false),
                };
                self.field_access(&bs, base.ty, *index)
            }
            ExprKind::Index { base, index, bounds } => {
                let bs = self.lvalue(base)?;
                let idx = self.expr(index)?;
                self.index_access(&bs, base.ty, &idx, e.span, *bounds)
            }
            ExprKind::Payload { base, tag, index } => {
                let bs = self.lvalue(base)?;
                self.payload_access(&bs, base.ty, *tag, *index)
            }
            ExprKind::Lit(_)
            | ExprKind::ConstOnPath(_)
            | ExprKind::Unset
            | ExprKind::Unary(..)
            | ExprKind::Cast(_)
            | ExprKind::Binary { .. }
            | ExprKind::Cmp { .. }
            | ExprKind::Logic { .. }
            | ExprKind::Call { .. }
            | ExprKind::Prim { .. }
            | ExprKind::SpanOf(_)
            | ExprKind::EventRead(..)
            | ExprKind::Tag(_)
            | ExprKind::Struct { .. }
            | ExprKind::Event { .. }
            | ExprKind::Variant { .. }
            | ExprKind::Array(_)
            | ExprKind::Repeat { .. }
            | ExprKind::Tuple(_)
            | ExprKind::IfExpr { .. }
            | ExprKind::Switch { .. }
            | ExprKind::Exits { .. }
            | ExprKind::Block(_)
            | ExprKind::Build { .. }
            | ExprKind::Move(_)
            | ExprKind::RefOf(_)
            | ExprKind::Dup(_)
            | ExprKind::Panic { .. }
            | ExprKind::FnRef(_)
            | ExprKind::Closure { .. }
            | ExprKind::AsClosure(_) => {
                onsa_diag::internal::bug(Some(e.span), "internal C backend error: read as a place, no chain (V-31)")
            }
        }
    }
}

/// `if (cond)`, of a `cond` with no parentheses around the whole of it
/// ([`FnEmitter::condition`], R-142).
pub(super) fn if_(cond: &str) -> String {
    format!("if ({cond})")
}

/// `while (cond)`, as [`if_`].
pub(super) fn while_(cond: &str) -> String {
    format!("while ({cond})")
}

/// The text of a form of [`FnEmitter::bare`] as [`FnEmitter::expr`] writes it.
pub(super) fn whole((s, wrapped): (String, bool)) -> String {
    if wrapped { format!("({s})") } else { s }
}

/// The head of the name of a temporary ([`FnEmitter::temp`]), before its number.
pub(super) const TEMP: &str = "onsa__t";

/// The parameter of a function of a closure that its environment is, and
/// the head of the name of an environment, before its number ([`FnEmitter::region`]).
/// Core names with this prefix always get a leading mark in [`Scope`].
pub(super) const ENV: &str = "onsa__env";
