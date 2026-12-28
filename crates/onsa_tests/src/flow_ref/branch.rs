//! `par` (§11.5) makes a replica of its body for each value of its index. Each replica has its own state.
//! The run keeps the index and the bindings of selected `match` arms in scope for the second phase of the tick.

use onsa_sema::LocalId;
use onsa_syntax::ast::{ExprId, ExprKind, PatId, RangeEnd};

use super::expr::{Eval, Frame, Stop};
use super::scalar::Fault::{Internal, Unavailable};
use super::value::{IntKind, Value};

impl<'a> Frame<'a> {
    /// `go` for each replica of the `par` `par` (the range evaluated here, `i` bound to its value, the index of the replica
    /// and the binding kept in the run while `go` goes); the results in the order of the index.
    pub(super) fn replicate<R>(
        &mut self,
        par: ExprId,
        places: impl Fn(&R) -> usize,
        mut go: impl FnMut(&mut Self) -> Result<R, Stop>,
    ) -> Result<Vec<R>, Stop> {
        let (ast, at) = (self.body.ast, self.body.ast.expr(par).span);
        let here = |fault| Stop { fault, at };
        let ExprKind::Par { var, range, .. } = &ast.expr(par).kind else { return Err(here(Internal("not a `par`"))) };
        let var = self.body.par_var(var.span).map_err(here)?;
        let bound = |f: &mut Self, e| match f.eval(e)? {
            Value::Int(_, n, _) => Ok(n),
            _ => Err(here(Internal("a range of a `par` that is not of integers"))),
        };
        let (lo, hi) = (bound(self, range.lo)?, bound(self, range.hi)?);
        let n = hi - lo + i128::from(range.end == RangeEnd::Included);
        let n = usize::try_from(n).ok().filter(|n| *n > 0).ok_or(here(Internal("an empty range of a `par`")))?;
        if !self.limits.holds(n) {
            return Err(here(Unavailable("a `par` of more replicas than the evaluator holds")));
        }
        self.run.as_ref().ok_or(here(Unavailable("a `par` outside an instance of a flow")))?;
        let mut out = Vec::with_capacity(n.min(1024));
        // An event stage of a maker in a replica goes through that replica of the `par` that holds the maker (`events::fire`), the replica its own `par` of the same depth is in.
        let pinned = self.run.as_ref().and_then(|r| {
            let (call, ks) = r.pin.as_ref()?;
            let (outer, inner) = (self.body.ast.expr(par).span, self.body.ast.expr(*call).span);
            let holds = outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end;
            holds.then(|| ks.get(r.replicas.len()).copied()).flatten()
        });
        for k in (0..n).filter(|k| pinned.is_none_or(|p| p as usize == *k)) {
            let i = Value::int(IntKind::U32, lo + k as i128);
            let value = self.with_bindings(&[k as u32], vec![(var, i)], |f| go(f))?;
            // The values of all the replicas are as many places as the first has, n times (as `[e; N]` is held, `aggregate.rs`):
            // the nest of `par`s is stopped at its first row, before the product is made.
            if k == 0 && !self.limits.holds(n.saturating_mul(places(&value))) {
                return Err(here(Unavailable("the values of a `par` are more places than the evaluator holds")));
            }
            out.push(value);
        }
        Ok(out)
    }

    /// `par i in a ..< b { e }`: the array of the values of `e` for each `i` (§11.5).
    #[inline(never)]
    pub(super) fn par(&mut self, e: ExprId) -> Eval {
        let ExprKind::Par { body, .. } = &self.body.ast.expr(e).kind else {
            return Err(Stop { fault: Internal("not a `par`"), at: self.body.ast.expr(e).span });
        };
        Ok(Value::Array(self.replicate(e, Value::places, |f| f.eval(*body))?))
    }

    /// The values the locals of the pattern `pat` have now (the arm it is of has just matched).
    pub(super) fn pat_values(&self, pat: PatId) -> Result<Vec<(LocalId, Value)>, Stop> {
        let at = self.body.ast.pat(pat).span;
        let locals = self.body.pat_locals(pat).map_err(|fault| Stop { fault, at })?;
        Ok(locals.into_iter().filter_map(|l| self.locals.get(&l).map(|v| (l, v.clone()))).collect())
    }
}
