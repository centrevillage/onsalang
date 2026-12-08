//! Unification variables for body inference (spec §4.7, T2-5). Variables are
//! interned as `Ty::Var(i)`; a literal variable carries the `IntLit` /
//! `FloatLit` constraint. Array lengths use `Len::Var(i)` bound to a
//! `Ty::ConstVal(n)`.

use onsa_diag::Span;
use onsa_diag::hash::{HashMap, HashSet};
use onsa_syntax::ast::Mode;

use crate::ty::{FnTy, Len, Measure, TYPE_DEPTH_LIMIT, Ty, TyId, Types};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LitKind {
    Int,
    Float,
}

impl LitKind {
    /// The kind in the words of a diagnostic, with its article: `an integer` / `a float`
    /// (S-854; `… literal` for the literal itself).
    pub fn words(self) -> &'static str {
        match self {
            LitKind::Int => "an integer",
            LitKind::Float => "a float",
        }
    }

    /// A variable of the kind inside a type shown in a diagnostic: `{integer}` / `{float}` (R-353).
    pub fn braced(self) -> &'static str {
        match self {
            LitKind::Int => "{integer}",
            LitKind::Float => "{float}",
        }
    }
}

#[derive(Debug, Clone)]
enum VarState {
    Unbound(Option<LitKind>),
    Bound(TyId),
}

/// Why a variable was bound: the note of a requirement that a later statement
/// decided points at the expression that decided the type (spec §4.5, S-235).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cause {
    /// The expression at `span` was checked against an expected type; `why`
    /// says where the expected type came from (`the argument of `f``).
    At { span: Span, why: Option<String> },
    /// The default of an integer literal at the end of the body (§4.7).
    Default,
}

#[derive(Debug, Default, Clone)]
pub struct Infer {
    vars: Vec<VarState>,
    /// For each bound variable, the order of the binding and its cause.
    causes: Vec<Option<(u32, Cause)>>,
    seq: u32,
    /// The variables in the order they were bound ([`Infer::bound_since`]).
    bound: Vec<u32>,
    /// The variables whose literal kind a binding of two variables changed,
    /// in that order, each with the place of that binding in `bound`: the
    /// bound one or the open one.
    kinded: Vec<(u32, u32)>,
    /// The type parameters of the body whose bounds hold `Float`.
    float_params: Vec<u32>,
}

/// One or more walks of [`Infer::measure`] with the same bindings: the parts
/// measured whole.
#[derive(Debug, Default)]
pub struct Walk {
    memo: HashMap<TyId, Measured>,
    /// The last walk stopped below the depth limit.
    cut: bool,
}

/// What [`Infer::measure`] finds of a type.
#[derive(Debug, Clone, Copy)]
pub struct Measured {
    pub measure: Measure,
    /// An unbound variable that is not a literal's is in it: a later
    /// statement may make it larger (a literal's is decided to a name). Not
    /// known of a type over the limits (the walk stops).
    pub waits: bool,
    /// The error type is in it: it is not judged (§18.1).
    pub error: bool,
}

/// Why two types did not unify (for messages).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Mismatch {
    /// Plain structural mismatch.
    Types,
    /// An integer literal where a non-integer type is required (or vice versa).
    Literal,
    /// Of the function type fit to an expected one ([`Infer::fits`]), the
    /// modes of these parameters alone, each the default on one side and
    /// `move` on the other (the note of §8.1, S-874).
    Modes(Vec<usize>),
    /// Of the function type fit to an expected one, a value that may
    /// capture (`fn!`) where a `fn` is expected, all else fits (§8.1
    /// rule 4): an E0710 (§5.3, S-1029).
    Captures,
}

/// How a function type meets another (§8.1, §4.7): `Equal` inside other
/// types, `Directed` where it is expected, `Join` as a branch of a merge with
/// no expected type, where the effect rows and `rt` are joined instead.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fit {
    Equal,
    Directed,
    Join,
}

impl Infer {
    /// The state of a body with the type parameters `float_params`, those whose bounds hold `Float`.
    pub fn new(float_params: Vec<u32>) -> Infer {
        Infer { float_params, ..Infer::default() }
    }

    /// Whether a float literal can have the type `ty`: a float type, or a type
    /// parameter whose bounds hold `Float` (§6.6, S-881).
    pub fn float_fits(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Float(_) => true,
            Ty::Param(p) => self.float_params.contains(p),
            _ => false,
        }
    }

    pub fn fresh(&mut self, types: &mut Types, lit: Option<LitKind>) -> TyId {
        let i = self.vars.len() as u32;
        self.vars.push(VarState::Unbound(lit));
        self.causes.push(None);
        types.intern(Ty::Var(i))
    }

    pub fn fresh_len(&mut self) -> Len {
        let i = self.vars.len() as u32;
        self.vars.push(VarState::Unbound(None));
        self.causes.push(None);
        Len::Var(i)
    }

    /// Follow bindings at the top level only.
    pub fn shallow(&self, types: &Types, mut ty: TyId) -> TyId {
        loop {
            match types.get(ty) {
                Ty::Var(i) => match &self.vars[*i as usize] {
                    VarState::Bound(t) => ty = *t,
                    VarState::Unbound(_) => return ty,
                },
                _ => return ty,
            }
        }
    }

    /// The literal constraint of an unbound variable, if any.
    pub fn lit_of(&self, types: &Types, ty: TyId) -> Option<LitKind> {
        match types.get(self.shallow(types, ty)) {
            Ty::Var(i) => self.var_lit(*i),
            _ => None,
        }
    }

    /// The literal constraint of the variable `var` if it is unbound.
    pub fn var_lit(&self, var: u32) -> Option<LitKind> {
        match self.vars.get(var as usize) {
            Some(VarState::Unbound(l)) => *l,
            _ => None,
        }
    }

    pub fn is_unresolved(&self, types: &Types, ty: TyId) -> bool {
        matches!(types.get(self.shallow(types, ty)), Ty::Var(_))
    }

    fn root_var(&self, types: &Types, ty: TyId) -> Option<u32> {
        match types.get(self.shallow(types, ty)) {
            Ty::Var(i) => Some(*i),
            _ => None,
        }
    }

    pub fn shallow_len(&self, types: &Types, len: Len) -> Len {
        let mut len = len;
        loop {
            match len {
                Len::Var(i) => match &self.vars[i as usize] {
                    VarState::Bound(t) => match types.get(*t) {
                        Ty::ConstVal(n) => return Len::Const(*n),
                        // A const parameter of the body being checked (R-150).
                        Ty::Param(p) => return Len::Param(*p),
                        Ty::Var(j) => len = Len::Var(*j),
                        _ => return len,
                    },
                    VarState::Unbound(_) => return len,
                },
                other => return other,
            }
        }
    }

    fn occurs(&self, types: &Types, var: u32, ty: TyId) -> bool {
        if !types.holds_infer_var(ty) {
            return false;
        }
        let ty = self.shallow(types, ty);
        match types.get(ty) {
            Ty::Var(i) => *i == var,
            Ty::Array(e, _) => self.occurs(types, var, *e),
            Ty::Tuple(ts) | Ty::Named(_, ts) | Ty::Builtin(_, ts) => ts.iter().any(|&t| self.occurs(types, var, t)),
            Ty::Fn(f) => f.params.iter().any(|(_, t)| self.occurs(types, var, *t)) || self.occurs(types, var, f.ret),
            _ => false,
        }
    }

    fn set_bound(&mut self, var: u32, ty: TyId, cause: &Cause) {
        self.vars[var as usize] = VarState::Bound(ty);
        self.seq += 1;
        self.bound.push(var);
        self.causes[var as usize] = Some((self.seq, cause.clone()));
    }

    fn bind(&mut self, types: &Types, var: u32, ty: TyId, cause: &Cause) -> Result<(), Mismatch> {
        let lit = match &self.vars[var as usize] {
            VarState::Unbound(l) => *l,
            VarState::Bound(_) => unreachable!("bind of a bound variable"),
        };
        let ty_s = self.shallow(types, ty);
        match (lit, types.get(ty_s)) {
            (_, Ty::Var(j)) => {
                let j = *j;
                if j == var {
                    return Ok(());
                }
                let other = match &self.vars[j as usize] {
                    VarState::Unbound(l) => *l,
                    VarState::Bound(_) => None,
                };
                let merged = match (lit, other) {
                    (Some(a), Some(b)) if a != b => return Err(Mismatch::Literal),
                    (a, b) => a.or(b),
                };
                self.vars[j as usize] = VarState::Unbound(merged);
                // What waits on either sees another kind ([`Infer::kinded_since`]).
                let at = self.bound.len() as u32;
                self.kinded.extend(
                    [(lit != merged, var), (other != merged, j)].into_iter().filter(|p| p.0).map(|p| (at, p.1)),
                );
            }
            (Some(LitKind::Int), Ty::Int(_)) | (None, _) => {}
            (Some(LitKind::Float), t) if self.float_fits(t) => {}
            (Some(_), Ty::Error) => {}
            (Some(_), _) => return Err(Mismatch::Literal),
        }
        if self.occurs(types, var, ty_s) && !matches!(types.get(ty_s), Ty::Var(_)) {
            return Err(Mismatch::Types);
        }
        self.set_bound(var, ty_s, cause);
        Ok(())
    }

    pub fn unify_len(&mut self, types: &mut Types, a: Len, b: Len, cause: &Cause) -> Result<(), Mismatch> {
        let a = self.shallow_len(types, a);
        let b = self.shallow_len(types, b);
        if a == b {
            return Ok(());
        }
        match (a, b) {
            (Len::Var(i), Len::Const(n)) | (Len::Const(n), Len::Var(i)) => {
                let t = types.intern(Ty::ConstVal(n));
                self.set_bound(i, t, cause);
                Ok(())
            }
            // A const parameter of the body passed on to another generic (R-150).
            (Len::Var(i), Len::Param(p)) | (Len::Param(p), Len::Var(i)) => {
                let t = types.intern(Ty::Param(p));
                self.set_bound(i, t, cause);
                Ok(())
            }
            (Len::Var(i), Len::Var(j)) => {
                let t = types.intern(Ty::Var(j));
                self.set_bound(i, t, cause);
                Ok(())
            }
            _ => Err(Mismatch::Types),
        }
    }

    /// Unify two types. `Ty::Error` unifies with anything (no cascades).
    pub fn unify(&mut self, types: &mut Types, a: TyId, b: TyId, cause: &Cause) -> Result<(), Mismatch> {
        let a = self.shallow(types, a);
        let b = self.shallow(types, b);
        if a == b {
            return Ok(());
        }
        let (ta, tb) = (types.get(a).clone(), types.get(b).clone());
        match (&ta, &tb) {
            (Ty::Error, _) => self.absorb(types, b, a, cause),
            (_, Ty::Error) => self.absorb(types, a, b, cause),
            (Ty::Var(i), _) => self.bind(types, *i, b, cause),
            (_, Ty::Var(j)) => self.bind(types, *j, a, cause),
            (Ty::Array(e1, l1), Ty::Array(e2, l2)) => {
                self.unify(types, *e1, *e2, cause)?;
                self.unify_len(types, *l1, *l2, cause)
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    self.unify(types, *x, *y, cause)?;
                }
                Ok(())
            }
            (Ty::Named(d1, xs), Ty::Named(d2, ys)) if d1 == d2 && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    self.unify(types, *x, *y, cause)?;
                }
                Ok(())
            }
            (Ty::Builtin(b1, xs), Ty::Builtin(b2, ys)) if b1 == b2 && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    self.unify(types, *x, *y, cause)?;
                }
                Ok(())
            }
            (Ty::Fn(f1), Ty::Fn(f2)) => self.unify_fns(types, (f1, f2), Fit::Equal, cause),
            (Ty::ConstVal(n), Ty::ConstVal(m)) if n == m => Ok(()),
            _ => Err(Mismatch::Types),
        }
    }

    /// Whether a value of the type `actual` can be used where `expected` is
    /// expected (§8.1, §4.7, S-1031), and whether both are function types:
    /// their outermost pair meets as `how` says (`Directed`: the row of
    /// `actual` is in that of `expected`, and it is `rt` where `expected`
    /// is). As a branch of a merge (`Join`), a function type and an
    /// undecided variable are left to [`Infer::join`]. Any other pair unifies.
    pub fn fits(
        &mut self,
        types: &mut Types,
        (actual, expected): (TyId, TyId),
        how: Fit,
        cause: &Cause,
    ) -> Result<bool, Mismatch> {
        let (a, b) = (self.shallow(types, actual), self.shallow(types, expected));
        match (types.get(a).clone(), types.get(b).clone()) {
            (Ty::Fn(f1), Ty::Fn(f2)) => self.unify_fns(types, (&f1, &f2), how, cause).map(|()| true),
            (Ty::Var(i), Ty::Fn(_)) | (Ty::Fn(_), Ty::Var(i)) if how == Fit::Join && self.var_lit(i).is_none() => {
                Ok(false)
            }
            _ => self.unify(types, a, b, cause).map(|()| false),
        }
    }

    /// The join of `a` and `b`, the types of two branches of a merge that
    /// were fit with [`Fit::Join`] (§4.7, S-1031): of two function types, the
    /// union of the effect rows, `rt` when both are, `fn!` when either is
    /// (S-1029); a function type, of it
    /// and an undecided variable (a branch the join decides); `a` of any
    /// other pair, which unified.
    pub fn join(&mut self, types: &mut Types, a: TyId, b: TyId) -> TyId {
        let (sa, sb) = (self.shallow(types, a), self.shallow(types, b));
        match (types.get(sa).clone(), types.get(sb).clone()) {
            (Ty::Var(_), Ty::Fn(_)) => b,
            // What names not read may have meant joins too (S-691).
            (Ty::Fn(f), Ty::Fn(g)) => {
                let mut effects = f.effects.clone();
                effects.union(&g.effects);
                let (rt, may_capture) = (f.rt && g.rt, f.may_capture || g.may_capture);
                if (rt, may_capture) == (f.rt, f.may_capture) && effects == f.effects {
                    a
                } else {
                    types.intern(Ty::Fn(FnTy { rt, may_capture, effects, ..f }))
                }
            }
            _ => a,
        }
    }

    /// The function types `found` and `wanted`, with the same parameter
    /// types, modes and result (§8.1 rule 1; modes are part of the type,
    /// §4.1); `Directed`, rules 2 and 3, `Equal`, the same effect row (a
    /// set) and the same `rt` (§10), `Join`, any of either (§4.7); of `fn!`
    /// (rule 4), `Directed`, a `fn` where a `fn!` is expected, `Equal`, the
    /// same mark, `Join`, either (S-1029). A row with an effect row variable, on
    /// either side, is not compared (R-27 (3), §8.1). The parts come
    /// first: the text of a mismatch of the modes, the effects or `rt`
    /// shows the types they decide (§18.1).
    fn unify_fns(
        &mut self,
        types: &mut Types,
        (found, wanted): (&FnTy, &FnTy),
        how: Fit,
        cause: &Cause,
    ) -> Result<(), Mismatch> {
        if found.params.len() != wanted.params.len() {
            return Err(Mismatch::Types);
        }
        for ((_, x), (_, y)) in found.params.iter().zip(&wanted.params) {
            self.unify(types, *x, *y, cause)?;
        }
        self.unify(types, found.ret, wanted.ret, cause)?;
        let pairs = found.params.iter().zip(&wanted.params).map(|(x, y)| [x.0, y.0]);
        let differ: Vec<(usize, [Mode; 2])> = (0..).zip(pairs).filter(|(_, m)| m[0] != m[1]).collect();
        let (row, other) = (&found.effects, &wanted.effects);
        let open = row.is_open() || other.is_open();
        let effects = open || how == Fit::Join || row.within(other) && (how == Fit::Directed || other.within(row));
        let rt = found.rt == wanted.rt || how == Fit::Join || how == Fit::Directed && found.rt;
        let bang = match how {
            Fit::Equal => found.may_capture == wanted.may_capture,
            Fit::Directed => !found.may_capture || wanted.may_capture,
            Fit::Join => true,
        };
        // Of a pair that differs with no `inout`, one is the default and the other `move`.
        let alone = how != Fit::Equal && differ.iter().all(|(_, m)| !m.contains(&Mode::Inout));
        // Rule 4 is judged last: a value that breaks it and another rule
        // too is the E0401 alone.
        // SPEC-GAP(S-1307): of rules 2 or 3 with rule 4, the E0401 alone.
        match (effects && rt, differ.is_empty(), bang) {
            (true, true, true) => Ok(()),
            (true, false, _) if alone => Err(Mismatch::Modes(differ.into_iter().map(|(k, _)| k).collect())),
            (true, true, false) if how == Fit::Directed => Err(Mismatch::Captures),
            _ => Err(Mismatch::Types),
        }
    }

    /// `ty` unified with the error type `err`: each variable of `ty` (of a
    /// type and of a length) takes it, so that nothing waits for it to be
    /// decided (a literal's type, `None`, `[]`; S-59, R-71, R-271). Goes down
    /// the type once; the types form no cycle.
    fn absorb(&mut self, types: &mut Types, ty: TyId, err: TyId, cause: &Cause) -> Result<(), Mismatch> {
        let ty = self.shallow(types, ty);
        match types.get(ty).clone() {
            Ty::Var(i) => self.bind(types, i, err, cause),
            Ty::Array(e, l) => {
                if let Len::Var(i) = self.shallow_len(types, l)
                    && matches!(self.vars[i as usize], VarState::Unbound(_))
                {
                    self.set_bound(i, err, cause);
                }
                self.absorb(types, e, err, cause)
            }
            Ty::Tuple(ts) | Ty::Named(_, ts) | Ty::Builtin(_, ts) => {
                ts.iter().try_for_each(|&t| self.absorb(types, t, err, cause))
            }
            Ty::Fn(f) => {
                f.params.iter().map(|p| p.1).chain([f.ret]).try_for_each(|t| self.absorb(types, t, err, cause))
            }
            _ => Ok(()),
        }
    }

    /// A length variable still open: unbound (one bound to the error type is
    /// decided, `absorb`).
    fn open_len(&self, types: &Types, len: Len) -> bool {
        matches!(self.shallow_len(types, len), Len::Var(i) if matches!(self.vars[i as usize], VarState::Unbound(_)))
    }

    /// Substitute every bound variable, interning the result.
    pub fn resolve(&self, types: &mut Types, ty: TyId) -> TyId {
        if !types.holds_infer_var(ty) {
            return ty;
        }
        let ty = self.shallow(types, ty);
        match types.get(ty).clone() {
            Ty::Array(e, l) => {
                let e2 = self.resolve(types, e);
                let l2 = self.shallow_len(types, l);
                if e2 == e && l2 == l { ty } else { types.intern(Ty::Array(e2, l2)) }
            }
            Ty::Tuple(ts) => {
                let ns: Vec<TyId> = ts.iter().map(|&t| self.resolve(types, t)).collect();
                if ns == ts { ty } else { types.intern(Ty::Tuple(ns)) }
            }
            Ty::Named(d, ts) => {
                let ns: Vec<TyId> = ts.iter().map(|&t| self.resolve(types, t)).collect();
                if ns == ts { ty } else { types.intern(Ty::Named(d, ns)) }
            }
            Ty::Builtin(b, ts) => {
                let ns: Vec<TyId> = ts.iter().map(|&t| self.resolve(types, t)).collect();
                if ns == ts { ty } else { types.intern(Ty::Builtin(b, ns)) }
            }
            Ty::Fn(f) => {
                let params: Vec<_> = f.params.iter().map(|(m, t)| (*m, self.resolve(types, *t))).collect();
                let ret = self.resolve(types, f.ret);
                if params == f.params && ret == f.ret {
                    ty
                } else {
                    types.intern(Ty::Fn(crate::ty::FnTy { params, ret, ..f }))
                }
            }
            _ => ty,
        }
    }

    /// Whether the resolved type still contains a variable.
    pub fn has_vars(&self, types: &Types, ty: TyId) -> bool {
        self.holds_var(types, ty, |_| true)
    }

    /// Whether the type still contains a variable other than a literal one
    /// (E0406 is for those; a literal variable is E0405 or the `I32` default, §4.7).
    pub fn has_open_vars(&self, types: &Types, ty: TyId) -> bool {
        self.holds_var(types, ty, |lit| lit.is_none())
    }

    /// Whether the type still contains a variable the end of the body does
    /// not decide: any but an integer literal's (§4.7, §6.1).
    pub fn has_undefaulted_vars(&self, types: &Types, ty: TyId) -> bool {
        self.holds_var(types, ty, |lit| lit != Some(LitKind::Int))
    }

    /// Whether the type contains a variable (or an open length) whose literal
    /// kind `counts`.
    fn holds_var(&self, types: &Types, ty: TyId, counts: fn(Option<LitKind>) -> bool) -> bool {
        if !types.holds_infer_var(ty) {
            return false;
        }
        let ty = self.shallow(types, ty);
        match types.get(ty) {
            Ty::Var(i) => matches!(self.vars[*i as usize], VarState::Unbound(lit) if counts(lit)),
            Ty::Array(e, l) => self.holds_var(types, *e, counts) || self.open_len(types, *l),
            Ty::Tuple(ts) | Ty::Named(_, ts) | Ty::Builtin(_, ts) => {
                ts.iter().any(|&t| self.holds_var(types, t, counts))
            }
            Ty::Fn(f) => {
                f.params.iter().any(|(_, t)| self.holds_var(types, *t, counts)) || self.holds_var(types, f.ret, counts)
            }
            _ => false,
        }
    }

    /// The measure of `ty` with the bound variables followed (§4.4, S-264):
    /// a part with no variable is read from the interner, a bound variable is
    /// its type, an unbound one a name. Each part with a variable is measured
    /// once in `walk`, and no deeper than the limit: a part found below it
    /// makes the whole deeper than the limit, and the walk stops there.
    pub fn measure(&self, types: &Types, ty: TyId, walk: &mut Walk) -> Measured {
        walk.cut = false;
        let mut m = self.measure_in(types, ty, 0, walk);
        if walk.cut {
            m.measure.depth = TYPE_DEPTH_LIMIT as u16 + 1;
            m.error = self.reaches_error(types, ty);
        }
        m
    }

    fn measure_in(&self, types: &Types, ty: TyId, level: u32, walk: &mut Walk) -> Measured {
        let ty = self.shallow(types, ty);
        if let Some(&m) = walk.memo.get(&ty) {
            return m;
        }
        let mut m = Measured { measure: types.measure_of(ty), waits: false, error: types.has_error(ty) };
        if !types.holds_infer_var(ty) {
            return m;
        }
        if level > TYPE_DEPTH_LIMIT {
            walk.cut = true;
            return m;
        }
        if let Ty::Var(i) = types.get(ty) {
            m.waits = self.var_lit(*i).is_none();
        } else if let Some((own, parts)) = crate::ty::form_of(types.get(ty)) {
            m.measure = Measure::form(own);
            for p in parts {
                let pm = self.measure_in(types, p, level + 1, walk);
                if walk.cut {
                    return m;
                }
                m = Measured {
                    measure: m.measure.with(pm.measure),
                    waits: m.waits || pm.waits,
                    error: m.error || pm.error,
                };
            }
        }
        // Only a part measured whole is kept: a cut walk returns before.
        walk.memo.insert(ty, m);
        m
    }

    /// Whether the error type is in `ty` with the bound variables followed:
    /// for a measure cut at the limit. Each part is visited once.
    fn reaches_error(&self, types: &Types, ty: TyId) -> bool {
        let (mut seen, mut todo) = (HashSet::default(), vec![ty]);
        while let Some(t) = todo.pop() {
            let t = self.shallow(types, t);
            if !types.holds_infer_var(t) || !seen.insert(t) {
                if types.has_error(t) {
                    return true;
                }
                continue;
            }
            todo.extend(crate::ty::form_of(types.get(t)).map(|(_, parts)| parts).unwrap_or_default());
        }
        false
    }

    /// The open variables `ty` reaches with the bound ones followed, a
    /// literal's and a length's too, each part visited once: what a deferred
    /// item waits on (`deferred.rs`).
    pub fn open_vars(&self, types: &Types, ty: TyId, out: &mut Vec<u32>) {
        let (mut seen, mut todo) = (HashSet::default(), vec![ty]);
        while let Some(t) = todo.pop() {
            let t = self.shallow(types, t);
            if !types.holds_infer_var(t) || !seen.insert(t) {
                continue;
            }
            match types.get(t) {
                Ty::Var(i) => out.push(*i),
                Ty::Array(_, l) => {
                    if let Len::Var(i) = self.shallow_len(types, *l)
                        && self.binding(i).is_none()
                    {
                        out.push(i);
                    }
                }
                _ => {}
            }
            todo.extend(crate::ty::form_of(types.get(t)).map(|(_, parts)| parts).unwrap_or_default());
        }
    }

    /// The type the variable `var` is bound to, if it is.
    pub fn binding(&self, var: u32) -> Option<TyId> {
        match self.vars.get(var as usize) {
            Some(VarState::Bound(t)) => Some(*t),
            _ => None,
        }
    }

    /// The variables bound after the first `from` bindings ([`Infer::generation`]).
    pub fn bound_since(&self, from: u32) -> &[u32] {
        &self.bound[from as usize..]
    }

    /// The variables whose literal kind changed after the first `from` such
    /// changes, each with the binding that changed it ([`Infer::bound_since`]).
    pub fn kinded_since(&self, from: usize) -> &[(u32, u32)] {
        &self.kinded[from..]
    }

    /// The default of the integer literals (spec §2.4, §4.7): every integer literal
    /// variable still unbound at the end of the body becomes `int` (`I32`).
    pub fn default_int_literals(&mut self, int: TyId) {
        for i in 0..self.vars.len() {
            if matches!(self.vars[i], VarState::Unbound(Some(LitKind::Int))) {
                self.set_bound(i as u32, int, &Cause::Default);
            }
        }
    }

    /// The cause of the last binding among the variables a type reaches: once the
    /// type has no variable left, the binding that removed the last one.
    pub fn decided_by(&self, types: &Types, ty: TyId) -> Option<Cause> {
        let mut best: Option<(u32, Cause)> = None;
        self.last_binding(types, ty, &mut best);
        best.map(|(_, c)| c)
    }

    fn note_var(&self, types: &Types, i: u32, best: &mut Option<(u32, Cause)>) {
        if let Some((seq, cause)) = &self.causes[i as usize]
            && best.as_ref().is_none_or(|(b, _)| seq > b)
        {
            *best = Some((*seq, cause.clone()));
        }
        if let VarState::Bound(t) = self.vars[i as usize] {
            self.last_binding(types, t, best);
        }
    }

    fn last_binding(&self, types: &Types, ty: TyId, best: &mut Option<(u32, Cause)>) {
        if !types.holds_infer_var(ty) {
            return;
        }
        match types.get(ty) {
            Ty::Var(i) => self.note_var(types, *i, best),
            Ty::Array(e, l) => {
                self.last_binding(types, *e, best);
                if let Len::Var(i) = l {
                    self.note_var(types, *i, best);
                }
            }
            Ty::Tuple(ts) | Ty::Named(_, ts) | Ty::Builtin(_, ts) => {
                for &t in ts {
                    self.last_binding(types, t, best);
                }
            }
            Ty::Fn(f) => {
                for (_, t) in &f.params {
                    self.last_binding(types, *t, best);
                }
                self.last_binding(types, f.ret, best);
            }
            _ => {}
        }
    }

    /// The number of bindings made so far: unchanged means no type got more decided.
    pub fn generation(&self) -> u32 {
        self.seq
    }

    pub fn var_count(&self) -> usize {
        self.vars.len()
    }

    /// Whether variable `i` (as a `TyId` of `Ty::Var`) is the same root as `ty`.
    pub fn same_var(&self, types: &Types, a: TyId, b: TyId) -> bool {
        match (self.root_var(types, a), self.root_var(types, b)) {
            (Some(x), Some(y)) => x == y,
            _ => false,
        }
    }
}
