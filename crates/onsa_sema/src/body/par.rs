//! `par i in a ..< b { e }` outside a flow body (§7, S-1177): the array
//! `[T; N]` of the values of `e` for each `i`, whose range and `N` are those
//! of the `par` of a flow (§11.5), and whose body nothing leaves.

use super::*;
use onsa_syntax::ast::RangeEnd;

/// The number of the copies of a `par` or `par~` over `lo` and `hi` with
/// `end` (§11.5), counted in a width with no overflow, or the message of its
/// E0808: the range is empty, or the number does not fit in `U32` (S-1147).
/// Of the `par` of a flow and of one outside (§7); each stage reports it.
pub(crate) fn par_count(end: RangeEnd, lo: u32, hi: u32) -> Result<u32, String> {
    let (n, count) = match end {
        RangeEnd::Excluded => (i64::from(hi) - i64::from(lo), "`b - a`"),
        RangeEnd::Included => (i64::from(hi) - i64::from(lo) + 1, "`b - a + 1`"),
    };
    let gives = if n <= 0 {
        "none".to_string()
    } else if let Ok(n) = u32::try_from(n) {
        return Ok(n);
    } else {
        // S-1147: a count past `U32` is E0808, as an N past its limit is.
        format!("{n}, more than the size `N` of `[T; N]`, a `U32`, holds")
    };
    Err(format!(
        "`par` / `par~` replicates {count} instances; the bounds `{lo}{}{hi}` give {gives} (§11.5)",
        end.symbol()
    ))
}

impl<'a> Checker<'a> {
    /// The `par` at `e` of a body that is no flow's (§7). Its ends are
    /// read as the length of `[e; N]` is; one whose value is not known (a
    /// constant whose unit failed, §18.1) makes it the error type with no
    /// diagnostic. The first and the count go to [`BodyInfo::pars`].
    pub(super) fn check_value_par(&mut self, e: ExprId, expected: Option<TyId>) -> R<TyId> {
        let ast = self.ast;
        let ExprKind::Par { var, range, body, .. } = &ast.expr(e).kind else {
            onsa_diag::internal::bug(Some(ast.expr(e).span), "a `par` that is no `par`")
        };
        let span = ast.expr(e).span;
        // The evaluator of the initializers has no `par` yet (W9-03).
        if matches!(self.a.body_kind(self.def), Some(BodyKind::Initializer(_))) {
            let head = crate::names::body::par_head(span, None);
            return Err(self.unsupported(head, Feature::ConstPar, &[]));
        }
        let (lo, hi) = (self.par_end(range.lo)?, self.par_end(range.hi)?);
        let count = match lo.zip(hi) {
            Some((lo, hi)) => Some(par_count(range.end, lo, hi).map_err(|msg| self.err(Code::E0808, span, msg))?),
            None => None,
        };
        let exp_elem = expected.and_then(|t| match self.ty(self.shallow(t)) {
            Ty::Array(el, _) => Some(el),
            _ => None,
        });
        let (lid, u32) = (self.local_of(Origin::Par(e))?, self.u32());
        self.bind_local(lid, u32, var.span)?;
        let ret = self.frames.last().unwrap().ret;
        self.frames.push(Frame { ret, loop_depth: 0, par: true });
        let t = self.check_expr(*body, exp_elem);
        self.frames.pop();
        let t = t?;
        // Of any type, as of `array.from_fn` (S-1300).
        let (Some(from), Some(n)) = (lo, count) else {
            let error = self.a.types.error();
            self.unify_at(span, t, error)?;
            return Ok(error);
        };
        self.info.pars.insert(e, (from, n));
        Ok(self.a.types.intern(Ty::Array(t, Len::Const(n))))
    }

    /// The value of the end `end` of a `par` outside a flow body, a
    /// constant expression (§4.5); none when it is not known.
    fn par_end(&mut self, end: ExprId) -> R<Option<u32>> {
        match self.const_len(end)? {
            Some(Len::Const(v)) => Ok(Some(v)),
            // SPEC-GAP(S-1299): the range may be empty in an instance; this
            // version does not read it (E0200).
            Some(Len::Param(_)) => Err(self.unsupported(self.expr(end).span, Feature::ParConstParam, &[])),
            Some(Len::Var(_)) | None => Ok(None),
        }
    }

    /// E0200 at `span` of a `return`, a `?` or, `in_loop`, a `break` or a
    /// `continue` that would leave the body of a `par` (§7, S-1177 (4)):
    /// the innermost frame is a `par`'s, and no loop of it closes the
    /// `break`.
    pub(crate) fn within_par(&mut self, span: Span, in_loop: bool) -> R<()> {
        let f = self.frames.last().unwrap();
        if f.par && !(in_loop && f.loop_depth > 0) {
            return Err(self.unsupported(span, Feature::ParExit, &[]));
        }
        Ok(())
    }
}
