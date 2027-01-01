//! Whether a branch is never taken (§11.5, S-1555, S-1561, S-1564): of each
//! part in a branch of `if` / `match`, and of each constant, hoist and `init` statement
//! in its arguments and in the conditions of its modifiers, the fold of the constant parts of
//! what chooses the branches around it, the rest unknown. The lowering makes
//! a constant of each fold, runs no stage of a part whose fold is `true` and
//! evaluates no constant of it (D-15). Apart from the stages
//! ([`super::hoist::Guards`]): another question on the same steps
//! ([`super::branching::steps`]).

use onsa_syntax::ast::{Ast, BinOp, Lit, UnOp};

use super::*;

#[cfg(test)]
mod tests;

/// The value expression and its index in `FlowInfo::konsts`, if any.
type Leaf = (ExprId, Option<usize>);

/// A node of the folds of a flow ([`Folds`]), of the nodes before it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Never {
    /// A largest expression of the constant clock (§11.3, S-1569 (1)).
    Leaf(Leaf),
    /// That the pattern of the arm (the index) of the `match` (the expression)
    /// matches its constant object, a leaf too.
    Arm(ExprId, u32, Leaf),
    /// The root of another fold, a constant of its own: of the branches
    /// around, or of the value of a `let` a name reads (S-1561).
    Fold(u32),
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
    Unknown,
}

/// The folds of a flow ([`FlowInfo::folds`]), `true` where the branch is never taken.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Folds {
    pub nodes: Vec<Never>,
    /// Of a part in a branch and of a constant, hoist or `init` statement in its
    /// arguments and in the conditions of its modifiers, the root of the fold
    /// of the branches around it; none where no leaf is in it.
    pub of: HashMap<ExprId, u32>,
}

impl FlowInfo {
    pub(super) fn mark_gone(&mut self, flow: DefId, never: &crate::NeverParts) {
        if !never.is_empty() {
            self.gone = self.node_of.iter().filter_map(|(&e, &id)| never.contains(&(flow, e)).then_some(id)).collect();
        }
    }

    pub fn gone(&self, id: NodeId) -> bool {
        self.gone.contains(&id)
    }

    /// Expressions inside the arguments and modifier conditions of removed
    /// instances (§11.5). Visit overlapping subtrees only once.
    pub(super) fn gone_arguments(&self, ast: &Ast) -> HashSet<ExprId> {
        let mut inside = HashSet::default();
        let mut todo = Vec::new();
        for &id in &self.gone {
            let n = self.node(id);
            let PlanKind::Instance { args, .. } = &n.kind else { unreachable!() };
            todo.extend(args.iter().copied());
            todo.extend(n.chain.iter().filter_map(|m| m.cond));
        }
        while let Some(e) = todo.pop() {
            if inside.insert(e) {
                todo.extend(super::branching::steps(ast, e).map(|s| s.x));
            }
        }
        inside
    }

    /// The root of the fold of `e` ([`Folds::of`]).
    pub fn never_of(&self, e: ExprId) -> Option<u32> {
        self.folds.of.get(&e).copied()
    }
}

/// [`Folds`] of the `let`s and the output, none of a flow with no instance.
/// Linear in the body: a fold is made where a part is first reached, once
/// for each branch on the path, and of each `let` once, in their order.
pub(super) fn folds(info: &FlowInfo, ast: &Ast) -> Folds {
    let bindings = info.konsts.iter().filter_map(|k| k.binding);
    let indices = info.nodes.iter().filter_map(|n| match n.kind {
        PlanKind::Par { var, .. } => Some(var),
        _ => None,
    });
    let names = bindings.flat_map(|i| info.let_at(i).locals.iter().copied()).chain(indices).collect();
    let konsts = info
        .konsts
        .iter()
        .enumerate()
        .filter(|(_, k)| k.binding.is_none_or(|i| info.position(info.let_at(i).init).is_some()));
    let konsts = konsts.map(|(i, k)| (k.expr, i));
    let (konsts, path, lets) = (konsts.collect(), Vec::new(), HashMap::default());
    let order = lets::value_order(info.all_lets().iter().map(|l| l.parent)).into_iter();
    let (matches, bound) = (HashMap::default(), HashMap::default());
    let mut b = Build { info, ast, konsts, names, lets, order, path, matches, bound, out: Folds::default() };
    if info.nodes.iter().any(|n| matches!(n.kind, PlanKind::Instance { .. })) {
        info.direct_lets().map(|(_, l)| l.init).chain(info.output).for_each(|e| b.walk(e, false));
    }
    b.out
}

/// The node of `t`, none where it is known (an arm after one surely taken is
/// left to the run).
fn node(t: Tri) -> Option<u32> {
    match t {
        Tri::Node(n) => n,
        Tri::Is(_) => None,
    }
}

struct Build<'a> {
    info: &'a FlowInfo,
    ast: &'a Ast,
    konsts: HashMap<ExprId, usize>,
    names: HashSet<LocalId>,
    /// The fold of the value of each `let` to the last a name reads, in their order.
    lets: HashMap<usize, Option<u32>>,
    order: std::vec::IntoIter<usize>,
    /// The steps into the branches around the expression walked now, each with its fold once made.
    path: Vec<(FlowStep, Option<Option<u32>>)>,
    /// Of each `match` an arm of which is on a path, that each arm is never taken.
    matches: HashMap<ExprId, Vec<Option<u32>>>,
    /// Whole-object bindings in guards and arm bodies, keyed by their distinct locals.
    bound: HashMap<LocalId, u32>,
    out: Folds,
}

/// A fold that may be known while it is made: an arm with no guard and a
/// pattern `_` is surely taken by the object.
#[derive(Clone, Copy)]
enum Tri {
    Is(bool),
    Node(Option<u32>),
}

impl Build<'_> {
    /// `e` and its parts; `part`: in an argument of a part or a condition of a modifier.
    fn walk(&mut self, e: ExprId, mut part: bool) {
        let instance = self.info.node_of.get(&e).map(|&id| &self.info.node(id).kind);
        let instance = matches!(instance, Some(PlanKind::Instance { .. }));
        if (instance
            || part
                && (self.konsts.contains_key(&e)
                    || self.info.hoist_of(e).is_some()
                    || self.info.inner_stage(e) == Some(ClockStage::Init)))
            && let Some(f) = self.here()
        {
            self.out.of.insert(e, f);
        }
        part |= instance || self.info.modifiers.contains_key(&e);
        for s in super::branching::steps(self.ast, e) {
            let step = s.to.filter(|&t| self.branch(e, t));
            step.into_iter().for_each(|t| self.path.push((t, None)));
            self.walk(s.x, part);
            self.path.truncate(self.path.len() - usize::from(step.is_some()));
        }
    }

    fn branch(&self, e: ExprId, t: FlowStep) -> bool {
        match (t, &self.ast.expr(e).kind) {
            (FlowStep::Test { .. }, ExprKind::If { .. }) => true,
            (FlowStep::Arm { guard, .. }, ExprKind::Match { .. }) => !guard,
            _ => false,
        }
    }

    /// The fold of the branches around: of each step, that of the one around
    /// it or its own (§11.5, the innermost one holds the others).
    fn here(&mut self) -> Option<u32> {
        let mut f = None;
        for i in 0..self.path.len() {
            f = match self.path[i] {
                (_, Some(made)) => made,
                (t, None) => {
                    let own = self.step(t);
                    let made = match (f, own) {
                        (Some(o), Some(s)) => {
                            let o = self.push(Never::Fold(o));
                            Some(self.push(Never::Or(o, s)))
                        }
                        (o, s) => o.or(s),
                    };
                    self.path[i].1 = Some(made);
                    made
                }
            };
        }
        f
    }

    /// That the step `t` is never taken: of an `if`, by its condition; of an
    /// arm, by the arms of its `match` ([`Self::arms`]).
    fn step(&mut self, t: FlowStep) -> Option<u32> {
        match t {
            FlowStep::Test { cond, take } => {
                let f = self.cond(cond);
                if take { self.not(f) } else { f }
            }
            FlowStep::Arm { head, index, .. } => {
                if !self.matches.contains_key(&head) {
                    let arms = self.arms(head);
                    self.matches.insert(head, arms);
                }
                self.matches[&head].get(index).copied().flatten()
            }
        }
    }

    /// Of each arm of the `match` `head`, that it is never taken (§11.5,
    /// S-1564): where the object folds, its pattern misses, its guard folds to
    /// false or an arm before is surely taken, from the top; else its guard
    /// folds to false. A pattern of a constant object is a leaf, one of an
    /// object folded through names is a `Bool` literal, a binding, `_` or
    /// `|` (else unknown), and its binding of the whole object is the object
    /// in its guard and body (S-1568 (1)). Linear in the arms: whether
    /// an earlier arm is surely taken is a fold of its own.
    fn arms(&mut self, head: ExprId) -> Vec<Option<u32>> {
        let ExprKind::Match { scrutinee, arms, .. } = &self.ast.expr(head).kind else { return Vec::new() };
        let object = self.cond(*scrutinee);
        let (mut before, mut out) = (Tri::Is(false), Vec::with_capacity(arms.len()));
        for (j, arm) in arms.iter().enumerate() {
            let whole = matches!(self.ast.pat(arm.pat).kind, PatKind::Bind(_));
            let local = self.info.body.pat_locals.get(&arm.pat).filter(|_| whole);
            self.bound.extend(local.copied().zip(object));
            let guard = arm.guard.map_or(Tri::Is(true), |g| Tri::Node(self.cond(g)));
            let Some(o) = object else {
                let g = self.tri_not(guard);
                out.push(node(g));
                continue;
            };
            let hit = match self.out.nodes[o as usize] {
                Never::Leaf(leaf) => Tri::Node(Some(self.push(Never::Arm(head, j as u32, leaf)))),
                _ => self.pattern(arm.pat, o),
            };
            let (miss, fails) = (self.tri_not(hit), self.tri_not(guard));
            let never = self.join(miss, fails, true);
            let never = self.join(never, before, true);
            out.push(node(never));
            let taken = self.join(hit, guard, false);
            before = match self.join(before, taken, true) {
                Tri::Node(Some(r)) if !matches!(self.out.nodes[r as usize], Never::Fold(_)) => {
                    Tri::Node(Some(self.push(Never::Fold(r))))
                }
                t => t,
            };
        }
        out
    }

    /// That the pattern `p` matches the object folded to `o`, a `Bool`.
    fn pattern(&mut self, p: PatId, o: u32) -> Tri {
        match &self.ast.pat(p).kind {
            PatKind::Wild | PatKind::Bind(_) => Tri::Is(true),
            PatKind::Lit(Lit::Bool(true)) => Tri::Node(Some(o)),
            PatKind::Lit(Lit::Bool(false)) => Tri::Node(self.not(Some(o))),
            PatKind::Or(ps) => ps.iter().fold(Tri::Is(false), |a, &q| {
                let m = self.pattern(q, o);
                self.join(a, m, true)
            }),
            _ => Tri::Node(None),
        }
    }

    fn tri_not(&mut self, a: Tri) -> Tri {
        match a {
            Tri::Is(v) => Tri::Is(!v),
            Tri::Node(n) => Tri::Node(self.not(n)),
        }
    }

    /// `a || b` where `or`, else `a && b`.
    fn join(&mut self, a: Tri, b: Tri, or: bool) -> Tri {
        match (a, b) {
            (Tri::Is(v), _) | (_, Tri::Is(v)) if v == or => Tri::Is(or),
            (Tri::Is(_), x) | (x, Tri::Is(_)) => x,
            (Tri::Node(a), Tri::Node(b)) => Tri::Node(self.both(a, b, if or { Never::Or } else { Never::And })),
        }
    }

    /// The fold of the selecting expression `x` (§11.5): its largest parts of
    /// the constant clock the leaves, joined by `&&`, `||`, `!` and `at`; a
    /// name of a `let` the fold of its value (S-1561); the rest unknown. In
    /// postorder, with no recursion.
    fn cond(&mut self, x: ExprId) -> Option<u32> {
        let root = x;
        let (mut todo, mut done) = (vec![(x, false)], Vec::<Option<u32>>::new());
        while let Some((x, ready)) = todo.pop() {
            if let Some(y) = super::hoist::value_of(&self.ast.expr(x).kind) {
                todo.push((y, false));
                continue;
            }
            let k = self.konsts.get(&x).copied();
            if self.info.clocks.exprs.get(&x) == Some(&Clock::Const) && (k.is_some() || self.plain_leaf(x)) {
                done.push(Some(self.push(Never::Leaf((x, k)))));
                continue;
            }
            let v = match &self.ast.expr(x).kind {
                ExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
                    if !ready {
                        todo.extend([(x, true), (*rhs, false), (*lhs, false)]);
                        continue;
                    }
                    let (b, a) = (done.pop().flatten(), done.pop().flatten());
                    let op = if *op == BinOp::And { Never::And } else { Never::Or };
                    self.both(a, b, op)
                }
                ExprKind::Unary { op: UnOp::Not, expr } | ExprKind::At { expr, .. } if !ready => {
                    todo.extend([(x, true), (*expr, false)]);
                    continue;
                }
                ExprKind::Unary { op: UnOp::Not, .. } => {
                    let a = done.pop().flatten();
                    self.not(a)
                }
                ExprKind::At { .. } => done.pop().flatten(),
                ExprKind::Path(_) => self.name(x),
                // §11.5: fold the leaves of a returned condition separately.
                _ if x != root
                    && self.info.clocks.returned.contains_key(&x)
                    && super::reads::locals(&self.info.body, self.ast, std::iter::once(x)).is_subset(&self.names) =>
                {
                    Some(self.push(Never::Leaf((x, None))))
                }
                _ => None,
            };
            done.push(v);
        }
        done.pop().flatten()
    }

    /// The fold of the value of the `let` of one name the name `x` reads,
    /// a constant of its own; of each `let` to it once, in their order (a
    /// `let` reads the ones before it alone).
    fn name(&mut self, x: ExprId) -> Option<u32> {
        let Some(&Target::Local(id)) = self.info.body.targets.get(&x) else { return None };
        if let Some(&o) = self.bound.get(&id) {
            return Some(o);
        }
        let &k = self.info.let_of_local().get(&id)?;
        let l = self.info.let_at(k);
        if l.name.is_none() || l.locals != [id] {
            return None;
        }
        while !self.lets.contains_key(&k) {
            let i = self.order.next()?;
            let f = self.cond(self.info.let_at(i).init);
            self.lets.insert(i, f);
        }
        self.lets[&k].map(|r| self.push(Never::Fold(r)))
    }

    /// A literal or a constant name, possibly read through fields alone.
    fn plain_leaf(&self, x: ExprId) -> bool {
        let mut e = x;
        loop {
            match (self.info.body.targets.get(&e), &self.ast.expr(e).kind) {
                (Some(Target::Const { .. }), _) => return true,
                (Some(Target::Local(l)), _) => return self.names.contains(l),
                (None, ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. }) => e = *base,
                (None, ExprKind::Lit(_)) => return e == x,
                (_, k) => match super::hoist::value_of(k) {
                    Some(y) => e = y,
                    None => return false,
                },
            }
        }
    }

    fn push(&mut self, n: Never) -> u32 {
        self.out.nodes.push(n);
        self.out.nodes.len() as u32 - 1
    }

    fn not(&mut self, a: Option<u32>) -> Option<u32> {
        a.map(|a| self.push(Never::Not(a)))
    }

    /// `a` and `b` joined by `op`, an unknown one a node of its own; none of two unknown.
    fn both(&mut self, a: Option<u32>, b: Option<u32>, op: fn(u32, u32) -> Never) -> Option<u32> {
        if a.is_none() && b.is_none() {
            return None;
        }
        let [a, b] = [a, b].map(|x| x.unwrap_or_else(|| self.push(Never::Unknown)));
        Some(self.push(op(a, b)))
    }
}
