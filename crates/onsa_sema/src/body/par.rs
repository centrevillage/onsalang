//! `par i in a ..< b { e }` outside a flow body (§7, S-1177): the array
//! `[T; N]` of the values of `e` for each `i`. Nothing leaves its body.

use super::*;
use crate::poly::Poly;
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
    /// diagnostic. Both go to [`BodyInfo::pars`] (the count is the
    /// length of its type).
    pub(super) fn check_value_par(&mut self, e: ExprId, expected: Option<TyId>) -> R<TyId> {
        let ast = self.ast;
        let ExprKind::Par { var, range, body, .. } = &ast.expr(e).kind else {
            onsa_diag::internal::bug(Some(ast.expr(e).span), "a `par` that is no `par`")
        };
        let span = ast.expr(e).span;
        let (lo, hi) = (self.const_len(range.lo)?, self.const_len(range.hi)?);
        // S-1302 (a): the E0808 is of the types stage, which stops the
        // statement (a flow's is held).
        let count = match lo.zip(hi) {
            Some((lo, hi)) => Some(self.value_count(range.end, lo, hi, span)?),
            None => None,
        };
        let exp_elem = self.par_index(e, var.span, expected)?.1;
        let outer = self.frames.last().unwrap();
        self.frames.push(Frame { ret: outer.ret, fn_: outer.fn_, loop_depth: 0, par: true, exits: false });
        let t = self.check_expr(*body, exp_elem);
        self.frames.pop();
        let t = t?;
        // Of any type, as of `array.from_fn` (S-1300).
        let (Some(bounds), Some(n)) = (lo.zip(hi), count) else {
            let error = self.a.types.error();
            self.unify_at(span, t, error)?;
            return Ok(error);
        };
        self.info.pars.insert(e, bounds);
        Ok(self.a.types.intern(Ty::Array(t, n)))
    }

    /// The index of the `par` or `par~` `e` (§7, §11.5), declared at `var`,
    /// bound as a `U32`, and the element type `expected` gives its body.
    pub(crate) fn par_index(&mut self, e: ExprId, var: Span, expected: Option<TyId>) -> R<(LocalId, Option<TyId>)> {
        let elem = expected.and_then(|t| match self.ty(self.shallow(t)) {
            Ty::Array(el, _) => Some(el),
            _ => None,
        });
        let (lid, u32) = (self.local_of(Origin::Par(e))?, self.u32());
        self.bind_local(lid, u32, var)?;
        Ok((lid, elem))
    }

    /// Cancel before adding the inclusive copy: neither `1 ..= N` nor
    /// `N ..= N + U32.MAX` needs an intermediate signed or oversized term.
    fn value_count(&mut self, end: RangeEnd, lo: TyId, hi: TyId, span: Span) -> R<TyId> {
        let types = &self.a.types;
        if let (Some(ConstArg::Value(a)), Some(ConstArg::Value(b))) = (types.const_arg(lo), types.const_arg(hi)) {
            let n = par_count(end, a, b).map_err(|msg| self.err(Code::E0808, span, msg))?;
            return Ok(self.a.types.intern(Ty::ConstVal(n)));
        }
        let (sub, count) = Poly::of(types, lo).unwrap().cancel(Poly::of(types, hi).unwrap());
        let (sub, extra) = sub.cancel(Poly::constant(u32::from(end == RangeEnd::Included)));
        if sub != Poly::constant(0) {
            return Err(self.err(
                Code::E0417,
                span,
                "the number of copies of this `par` has a negative coefficient (§7)",
            ));
        }
        let count = count.add(types, &extra).map_err(|e| self.diag(self.const_over(span, e)))?;
        if count == Poly::constant(0) {
            return Err(self.err(Code::E0808, span, "this `par` always has an empty range (§7)"));
        }
        Ok(self.a.types.poly(Ok(count)))
    }

    /// E0200 at `span` of a `return`, a `?` or, `in_loop`, a `break` or a
    /// `continue` that would leave the body of a `par` (§7, S-1177 (4)):
    /// the innermost frame is a `par`'s, and no loop of it closes the
    /// `break`, which a loop around it would (none: E0002 after).
    pub(crate) fn within_par(&mut self, span: Span, in_loop: bool) -> R<()> {
        let f = self.frames.last().unwrap();
        if !f.par || in_loop && f.loop_depth > 0 {
            return Ok(());
        }
        // S-1302 (d): a `break` or a `continue` no loop holds is the E0002
        // it is outside a `par`.
        let mut out = self.frames.iter().rev().skip_while(|f| f.par && f.loop_depth == 0);
        if in_loop && out.next().is_none_or(|f| f.loop_depth == 0) {
            return Ok(());
        }
        Err(self.unsupported(span, Feature::ParExit, &[]))
    }

    /// The result type of the frame a `return` or a `?` leaves, after
    /// [`Self::within_par`]: the innermost, a function's or an anonymous
    /// function's (S-192), marked as left ([`BodyInfo::exits`]).
    pub(crate) fn exit(&mut self, span: Span, what: &str) -> R<TyId> {
        let f = self.frames.last_mut().unwrap();
        if !f.fn_ {
            return Err(self.err(Code::E0002, span, format!("`{what}` outside a function")));
        }
        f.exits = true;
        Ok(f.ret)
    }
}
