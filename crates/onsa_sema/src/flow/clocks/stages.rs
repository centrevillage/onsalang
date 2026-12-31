//! The stages of the expressions of a flow body (§11.3, S-1196, S-1161,
//! S-1166): made once of the clocks the walk recorded, the one place of the
//! judgement (D-15). An expression decided by tickless values
//! alone (constants, `init`, `param`, through `at` and parentheses, names
//! and bindings of them) is of the stage of its values whatever clock an
//! `at` gives it; one that reads a tick is of the stage of its clock. A
//! condition, a scrutinee and a guard count by their clocks, `at` counted
//! (the stage they are decided at). The marking ([`crate::flow::hoist`]) and
//! the plan read them ([`ClockInfo::stage`], [`FlowLet::stage`]).

use super::*;

#[cfg(test)]
mod tests;

/// Of a tickless clock, its place in their order (§11.3).
fn param(c: Clock) -> Option<u8> {
    match c {
        Clock::Const => Some(0),
        Clock::Init => Some(1),
        Clock::Param => Some(2),
        _ => None,
    }
}

struct Stages<'a> {
    ast: &'a Ast,
    body: &'a BodyInfo,
    out: &'a ClockInfo,
    let_of_local: &'a HashMap<LocalId, usize>,
    fixed: &'a dyn Fn(ExprId) -> bool,
    memo: HashMap<ExprId, Clock>,
    /// The stages of the `let`s made, in their order: a name reads an
    /// earlier one, `^y` a later one, with no recursion through the chain of
    /// the `let`s (one not made yet, read only in error, E0801, is of its clock).
    lets: Vec<Option<Clock>>,
}

/// The stages of the expressions and the locals the walk recorded,
/// those that differ from their clocks ([`ClockInfo::stages`]), and of its
/// `let`s in their order. Each expression is made once (memoized), of the
/// stages of its parts: linear in the body.
pub(in crate::flow) fn of_walk(info: &mut FlowInfo, ast: &Ast, inputs: &super::super::special::Inputs) {
    let fixed =
        |e| inputs.nodes.get(&e) == Some(&None) || inputs.sample_rate.contains(&e) || inputs.sample_tick.contains(&e);
    let mut s = Stages {
        ast,
        body: &info.decl.body,
        out: &info.clocks,
        let_of_local: info.decl.let_of_local(&info.lets),
        fixed: &fixed,
        memo: HashMap::default(),
        lets: vec![None; info.all_lets().len()],
    };
    for k in lets::value_order(info.all_lets().iter().map(|l| l.parent)) {
        let l = &mut info.lets.all_mut()[k];
        l.stage = s.of_let(k, l.init, l.clock);
    }
    for &e in info.clocks.exprs.keys() {
        s.of(e);
    }
    s.memo.retain(|e, c| info.clocks.exprs.get(e) != Some(c));
    let locals = info.lets.all().iter().flat_map(|l| l.locals.iter().map(move |&v| (v, l.stage)));
    info.clocks.stages = s.memo;
    info.clocks.local_stages.extend(locals.filter(|(l, c)| info.clocks.locals.get(l) != Some(c)));
}

/// Whether `e`, recorded by the walk `w`, is of a stage of the parameter
/// kinds, of the `let`s it checked: of a condition of a modifier as it is
/// checked ([`Walk::guard_cond`]). The stages of those `let`s are kept in
/// the walk and each made once: linear in the body over all the calls.
// S-1421: whether a condition inside a border is gathered goes by the declared clock of the input, before input specialization.
// S-1227: of `c && b` (a signal and a tickless value), the
// stage of the signal: the whole condition is gathered.
pub(super) fn of_params(w: &mut Walk, e: ExprId) -> bool {
    let lets = std::mem::take(&mut w.let_stages);
    let fixed = |e| w.calls.contains_key(&e) || w.time.contains_key(&e);
    let mut s = Stages {
        ast: w.ast,
        body: w.body,
        out: &w.out,
        let_of_local: &w.cx.let_of_local,
        fixed: &fixed,
        memo: HashMap::default(),
        lets,
    };
    s.lets.resize(w.checked.len(), None);
    for &k in &w.value_order[w.staged..] {
        let Some(own) = w.checked[k] else { break };
        s.of_let(k, w.cx.pending[k].init, own);
        w.staged += 1;
    }
    let of = s.of(e).and_then(param).is_some();
    w.let_stages = s.lets;
    of
}

impl Stages<'_> {
    /// The stage of `e`, as a clock; none of one the walk did not record.
    fn of(&mut self, e: ExprId) -> Option<Clock> {
        let c = *self.out.exprs.get(&e)?;
        if let Some(&s) = self.memo.get(&e) {
            return Some(s);
        }
        let s = if param(c).is_some() || matches!(c, Clock::Tick(_)) { self.rule(e, c) } else { c };
        self.memo.insert(e, s);
        Some(s)
    }

    /// The stage of the `let`: of its initializer, of its clock when that
    /// reads a tick.
    fn of_let(&mut self, k: usize, init: ExprId, own: Clock) -> Clock {
        let c = self.of(init).filter(|&s| param(s).is_some()).unwrap_or(own);
        self.lets[k] = Some(c);
        c
    }

    /// The stage of `e` of the clock `c` (§11.3): of its parts, its
    /// conditions by their clocks; `c` when one reads a tick.
    fn rule(&mut self, e: ExprId, c: Clock) -> Clock {
        let ast = self.ast;
        let (mut conds, mut parts) = (Vec::new(), Vec::new());
        match &ast.expr(e).kind {
            ExprKind::Path(_) | ExprKind::Feedback(_) => return self.name(e, c),
            ExprKind::Field { .. } if self.body.targets.contains_key(&e) => return self.name(e, c),
            ExprKind::At { expr, .. } => return self.of(*expr).filter(|&s| param(s).is_some()).unwrap_or(c),
            // A node, `sample_rate()` and `sample_tick()` have the clock of what they make.
            ExprKind::Call { .. } if (self.fixed)(e) => return c,
            ExprKind::Call { callee, args, .. } => {
                parts.extend(crate::names::body::receiver(ast, *callee));
                parts.extend(args.iter().map(|x| x.expr));
            }
            ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Binary { .. } => {
                for (x, pos) in positions(ast, e) {
                    match pos {
                        Pos::Cond | Pos::Choose => conds.push(x),
                        Pos::Link => {}
                        Pos::Always | Pos::Branch { .. } | Pos::Right => parts.push(x),
                    }
                }
            }
            ExprKind::Par { body, .. } => parts.push(*body),
            _ => parts = ast.value_exprs(e),
        }
        let out = self.out;
        let conds = conds.into_iter().filter_map(|x| out.exprs.get(&x).copied());
        let parts: Vec<Clock> = parts.into_iter().filter_map(|x| self.of(x)).collect();
        // The stage of a returned computation cannot fall back to Const
        // just because its arguments are all literal (§11.3).
        let mut s = if self.out.returned.contains_key(&e) { Clock::Init } else { Clock::Const };
        for k in conds.chain(parts) {
            match (param(k), param(s)) {
                (None, _) => return c,
                (Some(a), Some(b)) if a > b => s = k,
                _ => {}
            }
        }
        s
    }

    /// A name: of a `let`, the stage of the `let`, `^y` too (made before the
    /// expressions, [`of_walk`]: the first argument of a delay, where
    /// `^y` is, is not walked for a `let`); of a specialized input, its argument stage; of a binding of an arm
    /// (whose stage is the clock its choice is decided by) and the index of a
    /// `par`, its clock.
    // S-1199: a binding of an arm is of its clock, not of the stage of its value.
    // S-1200: a name a `let` destructures is of the stage of the whole `let`.
    // S-1326: `^y` counts as `y` does (§11.3); `^q` of its own delay reads a tick.
    fn name(&mut self, e: ExprId, c: Clock) -> Clock {
        let Some(Target::Local(id)) = self.body.targets.get(&e) else { return c };
        match self.let_of_local.get(id) {
            Some(&k) => self.lets[k].filter(|&s| param(s).is_some()).unwrap_or(c),
            None => self.out.local_stages.get(id).copied().unwrap_or(c),
        }
    }
}
