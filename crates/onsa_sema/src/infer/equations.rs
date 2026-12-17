//! Const equations (§4.5, S-1303). The original sides survive every partial substitution.
use std::collections::VecDeque;

use super::*;
use crate::poly::Poly;

#[derive(Debug, Clone)]
pub(super) struct Equation(TyId, TyId, Cause);

#[derive(Debug, Default, Clone)]
pub(super) struct Equations {
    pub(super) items: Vec<Option<Equation>>,
    watching: HashMap<u32, Vec<usize>>,
    pub(super) ready: VecDeque<usize>,
}

impl Equations {
    pub(super) fn longer(&self, i: u32, j: u32) -> bool {
        let len = |v| self.watching.get(&v).map_or(0, Vec::len);
        !self.watching.is_empty() && len(i) > len(j)
    }

    // A variable joins the root with the longer list. An equation needing
    // both roots is necessarily in the shorter list too.
    pub(super) fn wake(&mut self, var: u32, other: Option<u32>) {
        let Some(ids) = self.watching.remove(&var) else { return };
        self.ready.extend(&ids);
        if let Some(j) = other {
            self.watching.entry(j).or_default().extend(ids);
        }
    }
}

impl Infer {
    pub(crate) fn pending(&self, t: &Types, id: TyId) -> Option<(TyId, TyId, Cause)> {
        let ids = self.equations.watching.get(&self.root_var(t, id)?)?;
        let Equation(a, b, c) = ids.iter().find_map(|&k| self.equations.items[k].as_ref())?;
        Some((*a, *b, c.clone()))
    }

    pub(super) fn equation(&mut self, t: &mut Types, a: TyId, b: TyId, cause: &Cause) -> Result<(), Mismatch> {
        if !self.unify_const(t, a, b, cause)? {
            let mut vars = Vec::new();
            self.open_vars(t, a, &mut vars);
            self.open_vars(t, b, &mut vars);
            vars.sort_unstable();
            vars.dedup();
            for v in vars {
                self.equations.watching.entry(v).or_default().push(self.equations.items.len());
            }
            self.equations.items.push(Some(Equation(a, b, cause.clone())));
        }
        Ok(())
    }

    // False means wait. A const variable binds only to another variable
    // or to a closed answer, never to an expression with open variables.
    fn unify_const(&mut self, t: &mut Types, a: TyId, b: TyId, cause: &Cause) -> Result<bool, Mismatch> {
        let (x, y) = (self.resolve(t, a), self.resolve(t, b));
        if let Some(e) = t.over(x).or(t.over(y)) {
            return Err(Mismatch::Over(e));
        }
        if t.has_error(x) || t.has_error(y) {
            let err = t.error();
            self.absorb(t, a, err, cause)?;
            self.absorb(t, b, err, cause)?;
            return Ok(true);
        }
        if x == y {
            return Ok(true);
        }
        if !matches!(t.get(x), Ty::Poly(_)) && !matches!(t.get(y), Ty::Poly(_)) {
            return self.unify_inner(t, x, y, cause).map(|()| true);
        }
        let poly = |id| Poly::of(t, id).map_err(Mismatch::Over);
        let (p, q) = (poly(x)?, poly(y)?);
        // rewrite kept the original because a partial substitution exceeded a limit.
        if p.atoms().chain(q.atoms()).any(|v| self.shallow(t, v) != v) {
            return Ok(false);
        }
        let Some((var, answer)) = p.solve(t, q).map_err(|()| Mismatch::Types)? else { return Ok(false) };
        let value = t.poly(Ok(answer));
        self.bind(t, var, value, cause)?;
        Ok(true)
    }

    // Only a new binding queues work. Even on failure, drain it, keeping
    // the direct mismatch first, then the first failed equation.
    pub(super) fn settle(&mut self, t: &mut Types, cause: &Cause) -> Result<(), Mismatch> {
        let mut result = Ok(());
        while let Some(k) = self.equations.ready.pop_front() {
            let Some(eq) = self.equations.items[k].take() else { continue };
            match self.unify_const(t, eq.0, eq.1, cause) {
                Ok(false) => self.equations.items[k] = Some(eq),
                Ok(true) => {}
                Err(Mismatch::Types) => result = result.and(Err(Mismatch::Length(eq.0, eq.1, eq.2))),
                Err(e) => result = result.and(Err(e)),
            }
        }
        result
    }
}
