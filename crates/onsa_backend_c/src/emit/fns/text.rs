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
                let bs = self.lvalue(base)?;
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

/// `if (cond)`: every `if` the backend writes is made here, so its condition
/// goes through [`condition`] (R-142).
pub(super) fn if_(cond: &str) -> String {
    format!("if ({})", condition(cond))
}

/// `while (cond)`, as [`if_`].
pub(super) fn while_(cond: &str) -> String {
    format!("while ({})", condition(cond))
}

/// Whether the C `body` names the result `(*out)` outside its string literals
/// (a message may read so, [`c_string`](super::c_string)).
pub(super) fn names_result(body: &str) -> bool {
    let unquoted = body.replace("\\\\", "").replace("\\\"", "");
    unquoted.split('"').step_by(2).any(|code| code.contains("(*out)"))
}

/// A C expression as the condition of `if (…)` / `while (…)`: without the
/// parentheses that wrap the whole of it (a comparison is emitted as
/// `(a == b)`, and `if ((a == b))` is clang's `-Wparentheses-equality`, R-142).
fn condition(s: &str) -> &str {
    let b = s.as_bytes();
    if b.first() != Some(&b'(') || b.last() != Some(&b')') {
        return s;
    }
    let mut depth = 0usize;
    for (i, &c) in b.iter().enumerate() {
        match c {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return if i == b.len() - 1 { &s[1..s.len() - 1] } else { s };
                }
            }
            _ => {}
        }
    }
    s
}

/// The name of a C parameter declaration (`const T* x` → `x`).
pub(super) fn c_param_name(decl: &str) -> &str {
    let start = decl.rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).map_or(0, |i| i + 1);
    &decl[start..]
}

/// `base.` — or `p->` when `base` is a dereferenced pointer parameter `(*p)`.
pub(super) fn dot(base: &str) -> String {
    if let Some(inner) = base.strip_prefix("(*").and_then(|r| r.strip_suffix(')'))
        && inner.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return format!("{inner}->");
    }
    format!("{base}.")
}

/// The head of the name of a temporary ([`FnEmitter::temp`]), before its number.
pub(super) const TEMP: &str = "onsa_t";
