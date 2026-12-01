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
        self.declare(&t, e.ty, e)?;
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
                let TyKind::Enum(id) = self.kind(base.ty) else { return Err(internal("payload of a non-enum")) };
                let vname = ident(&self.cx.variants(*id)[*tag as usize].0);
                Ok(format!("{bs}.u.v_{vname}.f{index}"))
            }
            ExprKind::Lit(_)
            | ExprKind::Zeroed
            | ExprKind::Unary(..)
            | ExprKind::Cast(_)
            | ExprKind::Binary { .. }
            | ExprKind::Cmp { .. }
            | ExprKind::Logic { .. }
            | ExprKind::Call { .. }
            | ExprKind::Prim { .. }
            | ExprKind::SpanOf(_)
            | ExprKind::Tag(_)
            | ExprKind::Struct { .. }
            | ExprKind::Variant { .. }
            | ExprKind::Array(_)
            | ExprKind::Repeat { .. }
            | ExprKind::Tuple(_)
            | ExprKind::IfExpr { .. }
            | ExprKind::Switch { .. }
            | ExprKind::Block(_)
            | ExprKind::Panic { .. } => {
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

/// Whether the C `body` names the result `(*out)` outside its string literals
/// (a message may read so, [`c_string`](super::c_string)).
pub(super) fn names_result(body: &str) -> bool {
    let unquoted = body.replace("\\\\", "").replace("\\\"", "");
    unquoted.split('"').step_by(2).any(|code| code.contains("(*out)"))
}

/// The head of the name of a temporary ([`FnEmitter::temp`]), before its number.
pub(super) const TEMP: &str = "onsa_t";
