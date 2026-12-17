//! Natural polynomials of const arguments (§4.5, S-1303).
use std::cmp::Reverse;

use onsa_diag::hash::HashMap;
use onsa_diag::{Code, Diagnostic, Span, Stage};
use serde::{Deserialize, Serialize};

use crate::ty::{ConstArg, Env, Ty, TyId, Types};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Over {
    Size,
    Value,
}

const LIMIT: usize = 64;

impl Over {
    pub fn diagnostic(self, stage: Stage, at: Span) -> Diagnostic {
        let (code, msg) = match self {
            Self::Value => (Code::E0419, "a const argument exceeds the range of `U32` (§4.5)".into()),
            Self::Size => (Code::E0422, format!("a const argument has more than {LIMIT} names and numbers (§4.5)")),
        };
        Diagnostic::new(stage, code, at, msg)
    }
}

/// Products of parameters and variables, with positive U32 coefficients.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Poly(Vec<(Vec<TyId>, u32)>);

impl Poly {
    pub(crate) fn constant(n: u32) -> Self {
        Self(if n == 0 { vec![] } else { vec![(vec![], n)] })
    }

    pub(crate) fn of(t: &Types, id: TyId) -> Result<Self, Over> {
        match t.const_arg(id) {
            Some(ConstArg::Value(n)) => Ok(Self::constant(n)),
            Some(ConstArg::Param(_) | ConstArg::Var(_)) => Ok(Self(vec![(vec![id], 1)])),
            Some(ConstArg::Poly(p)) => Ok(p.clone()),
            Some(ConstArg::Over(e)) => Err(e),
            Some(ConstArg::Error) | None => unreachable!("expected a const argument"),
        }
    }

    pub(crate) fn atoms(&self) -> impl Iterator<Item = TyId> + '_ {
        self.0.iter().flat_map(|(xs, _)| xs.iter().copied())
    }

    pub(crate) fn may_be_zero(&self) -> bool {
        self.0.last().is_none_or(|(xs, _)| !xs.is_empty())
    }

    pub(crate) fn size(&self) -> usize {
        self.0.iter().map(|(xs, n)| xs.len() + usize::from(xs.is_empty() || *n != 1)).sum()
    }

    // At most 64 x 64 products. Count even overflowing coefficients before reporting them.
    fn collect(t: &Types, terms: impl Iterator<Item = (Vec<TyId>, u64)>) -> Result<Self, Over> {
        let key = |&x: &TyId| match t.get(x) {
            Ty::Param(i) => (false, *i),
            Ty::Var(i) => (true, *i),
            _ => unreachable!("polynomial atom"),
        };
        let mut sums = HashMap::default();
        for (mut xs, n) in terms {
            xs.sort_unstable_by_key(key);
            let sum = sums.entry(xs).or_insert(0u64);
            *sum = sum.saturating_add(n);
        }
        let max = u64::from(u32::MAX);
        let overflow = sums.values().any(|&n| n > max);
        let mut p = Self(sums.into_iter().map(|(xs, n)| (xs, n.min(max) as u32)).collect());
        if p.size() > LIMIT {
            return Err(Over::Size);
        }
        if overflow {
            return Err(Over::Value);
        }
        p.0.sort_by_cached_key(|(xs, _)| (Reverse(xs.len()), xs.iter().map(key).collect::<Vec<_>>()));
        Ok(p)
    }

    pub(crate) fn add(&self, t: &Types, q: &Self) -> Result<Self, Over> {
        Self::collect(t, self.0.iter().chain(&q.0).map(|(xs, n)| (xs.clone(), u64::from(*n))))
    }

    pub(crate) fn mul(&self, t: &Types, q: &Self) -> Result<Self, Over> {
        Self::collect(
            t,
            self.0.iter().flat_map(|(xs, n)| {
                q.0.iter().map(move |(ys, m)| ([xs.as_slice(), ys].concat(), u64::from(*n) * u64::from(*m)))
            }),
        )
    }

    #[allow(dead_code)] // U3 cancels common terms before solving a length equation.
    pub(crate) fn cancel(mut self, mut q: Self) -> (Self, Self) {
        for (xs, n) in &mut self.0 {
            if let Some((_, m)) = q.0.iter_mut().find(|(ys, _)| xs == ys) {
                let common = (*n).min(*m);
                *n -= common;
                *m -= common;
            }
        }
        self.0.retain(|(_, n)| *n != 0);
        q.0.retain(|(_, n)| *n != 0);
        (self, q)
    }

    pub(crate) fn rewrite(&self, t: &Types, f: impl Fn(TyId) -> TyId) -> Result<Self, Over> {
        self.0.iter().try_fold(Self::constant(0), |sum, (xs, n)| {
            if xs.iter().any(|&x| matches!(t.get(f(x)), Ty::ConstVal(0))) {
                return Ok(sum);
            }
            let term = xs.iter().try_fold(Self::constant(*n), |p, &x| p.mul(t, &Self::of(t, f(x))?))?;
            sum.add(t, &term)
        })
    }

    // Saturation retains the distinction between an overflow and a later zero factor.
    pub fn value(&self, mut f: impl FnMut(TyId) -> Option<u32>) -> Result<Option<u32>, Over> {
        let mut sum = 0u64;
        for (xs, n) in &self.0 {
            let mut product = u64::from(*n);
            for &x in xs {
                let Some(v) = f(x) else { return Ok(None) };
                product = product.saturating_mul(u64::from(v));
            }
            sum = sum.saturating_add(product);
        }
        u32::try_from(sum).map(Some).map_err(|_| Over::Value)
    }

    pub fn display(&self, name: impl Fn(TyId) -> String) -> String {
        let mut terms = Vec::new();
        for (xs, n) in &self.0 {
            let mut factors: Vec<_> = xs.iter().copied().map(&name).collect();
            if xs.is_empty() || *n != 1 {
                factors.push(n.to_string());
            }
            terms.push(factors.join(" * "));
        }
        if terms.is_empty() { "0".into() } else { terms.join(" + ") }
    }
}

impl Types {
    pub(crate) fn poly(&mut self, result: Result<Poly, Over>) -> TyId {
        let ty = match result {
            Err(e) => Ty::Over(e),
            Ok(p) => match p.0.as_slice() {
                [] => Ty::ConstVal(0),
                [(xs, n)] if xs.is_empty() => Ty::ConstVal(*n),
                [(xs, 1)] if xs.len() == 1 => return xs[0],
                _ => Ty::Poly(p),
            },
        };
        self.intern(ty)
    }

    pub(crate) fn rewrite(&mut self, id: TyId, p: Poly, f: impl Fn(&Types, TyId) -> TyId) -> TyId {
        let args = || p.atoms().map(|x| f(self, x));
        if args().any(|x| matches!(self.const_arg(x), None | Some(ConstArg::Error))) {
            return self.error();
        }
        let result = p.rewrite(self, |x| f(self, x));
        if result.is_err() && args().any(|x| self.holds_infer_var(x)) { id } else { self.poly(result) }
    }

    pub(crate) fn value_in(&self, id: TyId, env: Option<&Env>) -> Option<u32> {
        self.eval(id, env, &mut HashMap::default())
    }

    // Repeated squaring through nested fields must not double the work at each level.
    fn eval(&self, id: TyId, env: Option<&Env>, known: &mut HashMap<(TyId, usize), u32>) -> Option<u32> {
        let (id, env) = self.resolve(id, env);
        match self.const_arg(id) {
            Some(ConstArg::Value(n)) => Some(n),
            Some(ConstArg::Poly(p)) => {
                let key = (id, std::ptr::from_ref(env?).addr());
                if let Some(&n) = known.get(&key) {
                    return Some(n);
                }
                let n = match p.value(|x| self.eval(x, env, known)) {
                    Ok(n) => n?,
                    Err(Over::Value | Over::Size) => return None,
                };
                known.insert(key, n);
                Some(n)
            }
            Some(ConstArg::Param(_) | ConstArg::Var(_) | ConstArg::Over(_) | ConstArg::Error) | None => None,
        }
    }
}
