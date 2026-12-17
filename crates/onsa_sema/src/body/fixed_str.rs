//! A string literal of the type `FixedStr[N]` of `std.text` (§4.2, §4.7,
//! S-614): where the expected type is one, a literal with no interpolation
//! is a value of it. The one judgment of an expression (`check_lit` and
//! the comparisons); a pattern of a `match` is to call it too (§7, U3a).

use onsa_syntax::ast::StrLit;

use super::*;

impl Checker<'_> {
    /// The type of the string literal `lit` at `span` whose expected type is
    /// `want`: `Some` of the `FixedStr[N]` it is a value of, `None` where it
    /// is a `Str` (no expected type, or another). An interpolation is an
    /// E0401 (§2.4: it makes a new `Str`); a character out of ASCII and a
    /// literal longer than `N` are E0408. An `N` not decided is the length of
    /// the literal (S-614 C1), as the length of an array literal.
    pub(super) fn fixed_literal(&mut self, span: Span, lit: &StrLit, want: Option<TyId>) -> R<Option<TyId>> {
        let Some(want) = want.map(|t| self.shallow(t)) else { return Ok(None) };
        let Ty::Named(d, args) = self.ty(want) else { return Ok(None) };
        if self.a.modules.lang.fixed_str(d).is_none() {
            return Ok(None);
        }
        // The value of a literal with no interpolation.
        let Some(text) = lit.value() else {
            let shown = self.display(want);
            let msg = format!("a string literal with an interpolation makes a new `Str`, not a `{shown}` (§2.4, §4.2)");
            return Err(self.err(Code::E0401, span, msg));
        };
        if let Some(c) = text.chars().find(|c| !c.is_ascii()) {
            let msg =
                format!("`{}` holds ASCII alone; the literal has `{}` (§4.2)", self.display(want), c.escape_unicode());
            return Err(self.err(Code::E0408, span, msg));
        }
        let length = text.len() as u32;
        let n = self.infer.resolve(&mut self.a.types, args[0]);
        match self.a.types.const_arg(n) {
            Some(ConstArg::Value(c)) if length > c => {
                let shown = self.display(want);
                let msg = format!("the literal of length {length} is longer than the capacity of `{shown}` (§4.2)");
                Err(self.err(Code::E0408, span, msg))
            }
            Some(ConstArg::Var(_) | ConstArg::Poly(_)) if !self.a.types.mentions_param(n) => {
                let t = self.a.types.intern(Ty::ConstVal(length));
                self.unify_at(span, t, args[0])?;
                Ok(Some(want))
            }
            // A capacity that is a const parameter of the item is not known
            // where it is defined, so no literal has the type (§4.2, S-1005).
            Some(ConstArg::Param(_) | ConstArg::Poly(_) | ConstArg::Var(_)) => {
                let shown = self.display(want);
                let msg = format!("a string literal cannot have type `{shown}`: its capacity is a parameter (§4.2)");
                let rule = "a literal goes to an argument with its own capacity: `u.put_str!(\"warm\")`, or a \
                            function of two capacities, `fn same[const N: U32, const M: U32](a: FixedStr[N], b: \
                            FixedStr[M])` (§4.2)";
                let d = Diagnostic::new(Stage::Types, Code::E0401, span, msg).with_found(self.src(span));
                Err(self.diag(d.with_rule(rule)))
            }
            Some(ConstArg::Over(e)) => Err(self.diag(self.const_over(span, e))),
            Some(ConstArg::Value(_) | ConstArg::Error) | None => Ok(Some(want)),
        }
    }
}
