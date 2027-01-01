//! Hoisting (§11.3, S-33, S-1157): the slow subexpressions of a flow body
//! read at a faster stage are evaluated at their stage (S-1196), and
//! the state keeps their values in hidden fields (`a._hoist_0`, §11.6,
//! §12.4). The marking ([`super::reads`]) asks [`Choose::place`] of each
//! expression it walks, with the stage it is read at, and reads the parts
//! of a hoisted one at its stage: the stages the locals are read at
//! ([`FlowInfo::read_at`], [`FlowInfo::stored`]) come of the choice, made
//! once in one walk (D-15). [`table`] names and orders the fields of the
//! plan; the lowering writes and reads them by [`FlowInfo::hoist_of`].

use onsa_diag::hash::HashSet;
use onsa_syntax::ast::{Ast, Block};

use super::plan::names;
use super::*;
use crate::flow_names::{HOIST, OUTPUT_SCOPE};

#[cfg(test)]
pub(super) mod tests;

/// The conditions on the path from a root (a `let`, the output, an
/// argument of a node) to an expression (§11.3, S-1157): the stage at which
/// the one decided last is decided, joined. `None`: no condition. `Const`:
/// constants only, decided at compile time (S-888). `Init`, `Param`:
/// decided at that stage, where what they guard is written under them.
/// `Tick`: an event is the one tick that decides them. `Late`: one decided
/// per sample, by a value that is not Copy at a sample, or two by stages with
/// none in common (two events, an event and `param`): what is under it is
/// evaluated where it is reached. The body of a `par` is no conditional
/// position.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Cond {
    None,
    Const,
    Init,
    Param,
    Tick(ClockStage),
    Late,
}

impl Cond {
    fn of(s: ClockStage) -> Cond {
        match s {
            ClockStage::Init => Cond::Init,
            ClockStage::Param => Cond::Param,
            ClockStage::Event(_) => Cond::Tick(s),
            // A part of a periodic tick stands in the conditional positions of an expression
            // of a faster clock, whose conditions are at that clock (`at`).
            ClockStage::Tick(_) => Cond::Late,
        }
    }

    /// Both conditions on one path.
    pub(super) fn join(self, o: Cond) -> Cond {
        match (self, o) {
            (Cond::Tick(a), Cond::Tick(b)) if a != b => Cond::Late,
            (Cond::Tick(_), Cond::Param) | (Cond::Param, Cond::Tick(_)) => Cond::Late,
            (a, b) => a.max(b),
        }
    }

    pub(super) fn stage(self) -> Option<ClockStage> {
        match self {
            Cond::Init => Some(ClockStage::Init),
            Cond::Param => Some(ClockStage::Param),
            Cond::Tick(s) => Some(s),
            Cond::None | Cond::Const | Cond::Late => None,
        }
    }

    /// §11.3. A tickless value can move only as far as its choices allow.
    pub(super) fn tickless(self, value: ClockStage) -> Option<ClockStage> {
        match self {
            Cond::Late | Cond::Tick(_) => None,
            g => Some(g.stage().map_or(value, |c| c.max(value))),
        }
    }

    /// Whether the conditions are decided by the stage `s` (§11.3, §11.5):
    /// constants, or decided at `s` or before it.
    pub(super) fn decided_by(self, s: ClockStage) -> bool {
        self == Cond::Const || self.stage().is_some_and(|d| d <= s)
    }

    /// The stage the conditions are decided at, of an expression read at
    /// `at`: of those decided where it is reached, `at`.
    pub(super) fn decided(self, at: ClockStage) -> ClockStage {
        self.stage().unwrap_or(at)
    }

    /// Whether a part of the tick `s` may stand under the conditions (§11.3,
    /// S-1158 (c)): of constants, `init` and that tick only.
    pub(super) fn admits(self, s: ClockStage) -> bool {
        match self {
            Cond::None | Cond::Const | Cond::Init => true,
            Cond::Tick(t) => t == s,
            Cond::Param | Cond::Late => false,
        }
    }
}

/// The index of a hoisted subexpression in [`FlowInfo::hoists`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct HoistId(pub u32);

/// A hoisted subexpression and its field of the state (§11.3, §11.6).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[cfg_attr(test, derive(PartialEq))]
pub struct Hoist {
    pub expr: ExprId,
    /// The stage it is evaluated at, `init`, `param` ([`ClockInfo::stage`]
    /// and its conditions) or a tick ([`FlowInfo::starts_default`]): before
    /// every stage that reads it.
    pub stage: ClockStage,
    /// Written only when the conditions on its path hold (S-1157): under
    /// a conditional position, but of [`Place::Field`] ([`Hoist::written`]).
    /// Of one of `arms`, whether the scrutinee of its first `match` is a
    /// guarded field of its stage, whose writes it follows.
    pub guarded: bool,
    /// Of a read of a binding of an arm ([`Place::Arm`]), the `match`es
    /// and the arms its root is bound by, the outermost first (`r.w`
    /// of `match v { V.B(q) => match q.k { W.S(r) => … } }`): written when
    /// their patterns match its scrutinees, under no other condition.
    pub arms: Vec<(ExprId, u32)>,
    pub owner: Owner,
    /// `_hoist_<n>`, numbered per qualifier from 0 in the order of the
    /// starts of the subexpressions (§11.6).
    pub name: String,
    /// The name after its qualifier (`a._hoist_0`,
    /// `_out._hoist_0`, `saws._hoist_0` of the body of the `par` `saws`):
    /// its field in the `State`; in a replica, relative to its path.
    pub path: String,
    pub span: Span,
    /// Of a part of a tick of [`FlowInfo::late`], what it reads of events
    /// where it is written (`plan`'s `events::saved`, S-1249).
    pub saved: Vec<ExprId>,
}

/// What chooses the branch of a part of [`FlowInfo::free_parts`] that the
/// stage does not decide: the condition of an `if`, the scrutinee of a
/// `match`, or a guard of it, at `P`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Choosing<P> {
    If,
    Match,
    Guard(P),
}

/// How a hoisted field is written at its stage ([`Hoist::written`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Written {
    /// At each run of its stage, whatever the conditions on its path.
    Always,
    /// Under the conditions on its path (S-1157), of no arm.
    Guarded,
    /// When the patterns of its arms match their scrutinees (S-1247).
    Arm,
}

impl Hoist {
    /// How it is written at its stage: of `arms` not empty by them, else by
    /// `guarded`. The one test of it (D-15), which the writes under
    /// conditions ([`FlowInfo::writes_under`]), the record of `init`
    /// ([`FlowInfo::init_by`]) and the Core's walk of the work read.
    pub fn written(&self) -> Written {
        match (self.arms.is_empty(), self.guarded) {
            (false, _) => Written::Arm,
            (true, true) => Written::Guarded,
            (true, false) => Written::Always,
        }
    }
}

/// Where the marking evaluates an expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) enum Place {
    /// §11.3. Projected at each use, with no separate write.
    Alias,
    /// In a field written at this stage.
    Hoist(ClockStage),
    /// In a field written at each tick of this stage whatever the conditions
    /// on its path: a field read of a name ([`Choose::of_name`], S-1197), the
    /// output of a node (§11.5).
    Field(ClockStage),
    /// Such a field read of a binding of a `match` arm, written at the
    /// ticks the patterns that bind it match, whatever the other
    /// conditions on its path (S-1247).
    Arm(ClockStage),
    /// A computed constant expression in a conditional position whose
    /// conditions are decided at this stage, before the stage that reads
    /// it: evaluated there too when they hold, for its panic (S-888 (c′)),
    /// with no field.
    Check(ClockStage),
    /// A computed constant expression. Under a condition it is still
    /// evaluated where it is read (§11.3).
    Const,
    /// Where it is read.
    Here,
    /// A computed part or a node of the tick `stage`, slower than the stage
    /// that reads it, in a conditional position a condition decided at
    /// another stage selects (§11.3, S-1158 (c)): E0815, with no field.
    Refuse(ClockStage),
    /// Such a part of a type that is not Copy (S-1195): E0200, with no
    /// field.
    NotCopy(ClockStage),
}

/// What the choice reads of a flow body.
pub(super) struct Choose<'a> {
    pub(super) a: &'a Analysis,
    pub(super) ast: &'a Ast,
    pub(super) body: &'a BodyInfo,
    pub(super) clocks: &'a ClockInfo,
    /// The calls of the delays and the instances, and of the modifiers of
    /// their chains with their receivers ([`FlowCx::node_exprs`]).
    pub(super) nodes: &'a HashMap<ExprId, Option<ExprId>>,
    pub(super) sample_rate: &'a HashSet<ExprId>,
    pub(super) sample_tick: &'a HashSet<ExprId>,
}

impl Choose<'_> {
    /// Where `e`, read at the stage `at` under the conditions `g`, is
    /// evaluated (§11.3, S-1157): at its stage ([`ClockInfo::stage`],
    /// S-1196) and that of `g`, the later, in a field when that is `init` or
    /// `param` and before `at`, `g` is not `Late` and it may have one
    /// ([`Choose::hoistable`]); else where it is read. The marking reads the
    /// parts of a hoisted one at its stage, so the first met from the root
    /// is the largest, and a slower part in it is hoisted again (`make(a)`
    /// in `level * make(a)`). A computed part or a node of a tick slower
    /// than `at` ([`Choose::tick_field`]) is in a field written at the tick,
    /// guarded under conditions of constants, `init` and that tick; under one
    /// decided at another stage it is refused (S-1158 (c)), but for a field
    /// read of a name, which does not panic (S-1197). A node is in a field
    /// whatever the conditions: its ticks come while its branch is chosen only
    /// (§11.5).
    pub(super) fn place(&self, e: ExprId, at: ClockStage, g: Cond) -> Place {
        let d = match self.clocks.stage(e) {
            Some(Clock::Init) => ClockStage::Init,
            Some(Clock::Param) => ClockStage::Param,
            Some(Clock::Const) if self.computed(e) && (g != Cond::None || !self.body.neg_literals.contains(&e)) => {
                return g.stage().filter(|&s| s < at).map_or(Place::Const, Place::Check);
            }
            Some(c @ (Clock::Tick(_) | Clock::Event(_))) => {
                let slow = c.stage().filter(|&d| d.stored_slower_than(at) && self.tick_field(e));
                let Some(d) = slow else { return Place::Here };
                // S-1195: of a type that is not Copy, E0200.
                return match g.admits(d) {
                    _ if self.nodes.contains_key(&e) => Place::Field(d),
                    _ if !self.copy(e) => Place::NotCopy(d),
                    _ if self.of_name(e).is_some() => Place::Field(d),
                    true => Place::Hoist(d),
                    false => Place::Refuse(d),
                };
            }
            _ => return Place::Here,
        };
        let Some(s) = g.tickless(d) else { return Place::Here };
        if s >= at || !self.hoistable(e) {
            return Place::Here;
        }
        Place::Hoist(s)
    }

    /// The stage at which the condition `c` (an `if`, the left of `&&` /
    /// `||`, a guard, the scrutinee of a `match`), read at `at`, is decided
    /// (§11.3, S-1166): the faster of its stage and that of its clock, `at`
    /// counted, which is its clock (a stage is never faster than its
    /// clock); of a value that is not Copy, which is not hoisted (S-1046
    /// (a)), `at`.
    pub(super) fn cond_stage(&self, c: ExprId, at: ClockStage) -> Cond {
        if !self.copy(c) {
            return Cond::of(at);
        }
        match self.clocks.exprs.get(&c) {
            Some(Clock::Const) => Cond::Const,
            Some(k) => k.stage().map_or(Cond::Late, Cond::of),
            None => Cond::Late,
        }
    }

    /// Whether `e` may have a field: a [`Choose::part`] whose type is Copy
    /// (S-1046 (a)).
    fn hoistable(&self, e: ExprId) -> bool {
        self.part(e) && self.copy(e)
    }

    /// Whether `e`, of a tick slower than the stage that reads it, has a
    /// field written at the tick: a [`Choose::part`], a node, or
    /// `sample_tick()` under the `at` of the tick or an event value with it,
    /// which keeps the value at the tick as a `let` of it would (S-1210,
    /// §11.11), whose value is kept there with no name (§11.3, §11.6).
    // S-1231: an event value with the `at` of a slower tick stands in a
    // conditional position as `sample_tick()` with it does.
    fn tick_field(&self, e: ExprId) -> bool {
        let event = |x: ExprId| matches!(self.clocks.stage(x), Some(Clock::Event(_)));
        match &self.ast.expr(e).kind {
            ExprKind::At { expr, .. } => event(*expr),
            _ => self.part(e) || self.nodes.contains_key(&e) || self.sample_tick.contains(&e),
        }
    }

    /// The name `e` is or reads a field or an element of (of a field of it,
    /// and so on), past parentheses.
    pub(super) fn of_name(&self, e: ExprId) -> Option<ExprId> {
        match &self.ast.expr(e).kind {
            ExprKind::Field { base: x, .. } | ExprKind::TupleIndex { base: x, .. } if !self.local(e) => {
                self.of_name(*x)
            }
            _ => self.local(e).then_some(e),
        }
    }

    fn local(&self, e: ExprId) -> bool {
        matches!(self.body.targets.get(&e), Some(Target::Local(_)))
    }

    /// Whether `e` is a computed part: none of a name (an input, a `let`,
    /// the index of a `par`, a binding of an arm, `^y`), `sample_rate()`,
    /// `sample_tick()` (of a slower tick, [`Choose::tick_field`]) and a
    /// node (§11.3), nor parentheses or `at`, whose operand is the
    /// same value (§11.3: `at` changes no value), nor a
    /// block of a value only, whose value the lowering makes of its tail in
    /// place: the operand or the tail is chosen instead.
    fn part(&self, e: ExprId) -> bool {
        let kind = &self.ast.expr(e).kind;
        !(self.local(e)
            || matches!(kind, ExprKind::At { .. } | ExprKind::Par { .. } | ExprKind::Block(_))
            || self.nodes.contains_key(&e)
            || self.sample_rate.contains(&e)
            || self.sample_tick.contains(&e))
    }

    /// A constant expression that is computed: one [`Choose::hoistable`]
    /// would take, not a literal or the name of a constant, nor a field of
    /// one, past parentheses and a block of a value only (`{ (PAIR.1) }`,
    /// `{ None }`): what may panic (S-888 (c′)).
    fn computed(&self, e: ExprId) -> bool {
        let mut x = e;
        loop {
            match &self.ast.expr(x).kind {
                ExprKind::Field { base: y, .. } | ExprKind::TupleIndex { base: y, .. } => x = *y,
                ExprKind::Lit(_) | ExprKind::Path(_) => return false,
                k => match value_of(k) {
                    Some(y) => x = y,
                    None => return self.hoistable(e),
                },
            }
        }
    }

    /// Whether the type of `e` is Copy: one that is not is not hoisted
    /// (S-1046 (a)).
    pub(super) fn copy(&self, e: ExprId) -> bool {
        self.body.expr_types.get(&e).is_some_and(|&ty| crate::kind::not_copy(self.a, ty).is_none())
    }
}

/// What parentheses or a block of a value only (`{ b * 2.0 }`) hold: the
/// same value, made in place.
pub(super) fn value_of(kind: &ExprKind) -> Option<ExprId> {
    match kind {
        ExprKind::Block(Block { stmts, tail: Some(y) }) if stmts.is_empty() => Some(*y),
        _ => None,
    }
}

/// A subexpression the marking hoisted: its stage, its owner, whether it is
/// guarded, and the arms of [`Hoist::arms`].
pub(super) type Marked = (ExprId, ClockStage, Owner, bool, Vec<(ExprId, u32)>);

/// S-1587: numbering and paths share a qualifier. A named `par` keeps
/// the field in the replica but takes the name of its enclosing `let`.
fn qualifier(info: &FlowInfo, e: ExprId, owner: Owner) -> Owner {
    let binding = info.innermost_let(e);
    if let Owner::Par(p) = owner {
        let node = info.node(p);
        if binding == info.innermost_let(node.expr) {
            return if node.whole { node.owner } else { owner };
        }
    }
    binding.map_or(Owner::Output, |k| Owner::Let(k as u32))
}

/// The table of the hoisted subexpressions of `info` the marking chose
/// (`marked`, [`Marked`]),
/// made with the plan:
/// numbered per qualifier from 0 in the order of the starts of the
/// subexpressions, named `_hoist_<n>` after the qualifier (§11.6),
/// in the order of their fields (§12.4: the `let`s in their order, then the
/// output, then the body of each `par`, whose replica holds them).
// S-1164: two hoisted subexpressions of one owner that start at one
// place (`make(a) * level`, `level` at `param`, and its `make(a)` at
// `init`) are numbered the outer first, in the order of the walk.
pub(super) fn table(info: &mut FlowInfo, ast: &Ast, mut marked: Vec<Marked>) {
    if !marked.is_empty() && !info.gone.is_empty() {
        // S-1589. Only the remaining hoisted fields are numbered, without gaps.
        let removed = info.gone_arguments(ast);
        marked.retain(|(e, ..)| !removed.contains(e));
    }
    // SPEC-GAP(S-1637): preorder within each struct, with the output
    // before its own nested bindings, after all direct statements.
    let rank = |h: &Hoist| {
        let replica = match h.owner {
            Owner::Par(p) => Some(p.0),
            _ => None,
        };
        let k = info.innermost_let(h.expr);
        let output = k.is_none_or(|k| info.work_root(k) == info.output_index());
        (replica, output, k)
    };
    marked.sort_by_key(|&(e, ..)| ast.expr(e).span.start);
    let mut hoists = Vec::with_capacity(marked.len());
    let mut next = HashMap::default();
    for (expr, stage, owner, guarded, arms) in marked {
        let span = ast.expr(expr).span;
        let n = next.entry(qualifier(info, expr, owner)).or_insert(0);
        let name = names::local(HOIST, *n);
        *n += 1;
        let path = String::new();
        hoists.push(Hoist { expr, stage, guarded, owner, name, path, span, saved: Vec::new(), arms });
    }
    hoists.sort_by_key(rank);
    info.hoisted = hoists.iter().enumerate().map(|(i, h)| (h.expr, HoistId(i as u32))).collect();
    for i in 0..hoists.len() {
        let Some(&(m, _)) = hoists[i].arms.first() else { continue };
        let ExprKind::Match { scrutinee, .. } = &ast.expr(m).kind else { continue };
        let first = info.hoisted.get(scrutinee).map(|h| &hoists[h.0 as usize]);
        hoists[i].guarded = first.is_some_and(|f| f.stage == hoists[i].stage && f.guarded);
    }
    info.hoists = hoists;
}

/// Resolve qualifiers after nested bindings have their final names.
pub(super) fn qualify(info: &mut FlowInfo) {
    if info.hoists.is_empty() {
        return;
    }
    let scopes = info.let_scopes();
    for i in 0..info.hoists.len() {
        let h = &info.hoists[i];
        let scope = match qualifier(info, h.expr, h.owner) {
            Owner::Let(k) => &scopes[k as usize],
            Owner::Par(p) => &info.nodes[p.0 as usize].path,
            Owner::Output => OUTPUT_SCOPE,
        };
        info.hoists[i].path = names::qualify(scope, &h.name);
    }
}

impl FlowInfo {
    /// The field of the hoisted subexpression `e`, if it is one.
    pub fn hoist_of(&self, e: ExprId) -> Option<HoistId> {
        self.hoisted.get(&e).copied()
    }

    pub fn hoist(&self, h: HoistId) -> &Hoist {
        &self.hoists[h.0 as usize]
    }

    /// The stage at which the computed constant expression `e` in a
    /// conditional position is evaluated for its panic, if it is one
    /// ([`Place::Check`]).
    pub fn check_of(&self, e: ExprId) -> Option<ClockStage> {
        self.checks.get(&e).copied()
    }

    /// Whether `e` holds a guarded field (of no arm, S-1157), a check or
    /// the work of a part in a branch ([`FlowInfo::part_under`]) of the
    /// stage `s`, of the work of [`FlowInfo::late`] or not (`late`): the
    /// writes under a conditional position the lowering puts under its
    /// conditions ([`writes`], made of the body in `ast` when first asked).
    pub fn writes_under(&self, ast: &Ast, e: ExprId, s: ClockStage, late: bool) -> bool {
        self.writes.get_or_init(|| writes(self, ast)).0.contains(&(e, s, late))
    }

    /// Whether `e` holds the work of the stage `s` of a part in a branch of
    /// `if` / `match` (§11.5), which runs while its branch is chosen: a write
    /// under the conditions on its path, at a tick, and at `init` and
    /// `param` where they decide the outermost branch around it
    /// ([`part_write`]), never of [`FlowInfo::late`].
    pub fn part_under(&self, ast: &Ast, e: ExprId, s: ClockStage) -> bool {
        self.writes.get_or_init(|| writes(self, ast)).1.contains(&(e, s))
    }

    /// Whether the walk of `s` passes through the branch holding `x` without
    /// testing its condition (§11.5). At `init` or `param`, from the first
    /// branch `s` does not decide. At an event, only while every enclosing
    /// branch contains the call that makes it ([`Guards::at_event`]), except
    /// at an arm whose bindings it needs ([`FlowInfo::event_arms`]).
    pub fn see_through(&self, ast: &Ast, x: ExprId, s: ClockStage) -> bool {
        self.writes.get_or_init(|| writes(self, ast)).3.contains_key(&(x, s))
    }

    /// The instances whose own work of `init` or `param` runs whatever a branch
    /// around them chooses ([`FlowInfo::see_through`]): each with the stage, the
    /// choosing expression of the outermost such branch, the condition of an `if` or
    /// the scrutinee of a `match`, and the first part of its choosing side the stage
    /// does not decide ([`undecided`]), of which `onsa test` notes a panic there
    /// (§11.5, S-1570).
    pub fn free_parts(&self, ast: &Ast) -> Vec<(ExprId, ClockStage, ExprId, Choosing<ExprId>)> {
        let seen = &self.writes.get_or_init(|| writes(self, ast)).3;
        let parts = self.nodes.iter().filter(|n| matches!(n.kind, PlanKind::Instance { .. }));
        let parts = parts.filter(|n| !self.gone(self.node_of[&n.expr]));
        let at =
            parts.flat_map(|n| GUARDED.into_iter().filter_map(move |s| Some((n.expr, s, *seen.get(&(n.expr, s))?))));
        let free = at.filter_map(|(e, s, step)| {
            let ((head, _), (x, guard)) = (side_parts(ast, step).next()?, undecided(&self.decided, ast, step, s)?);
            let kind = match (step, guard) {
                (_, Some(_)) => Choosing::Guard(x),
                (FlowStep::Test { .. }, None) => Choosing::If,
                (FlowStep::Arm { .. }, None) => Choosing::Match,
            };
            Some((e, s, head, kind))
        });
        free.collect()
    }

    /// Whether the instance at `e` runs its own work of the stage `s` under
    /// the conditions of a branch ([`part_write`]): of [`FlowInfo::part_under`]
    /// not those of the parts in its arguments.
    pub fn part_at(&self, ast: &Ast, e: ExprId, s: ClockStage) -> bool {
        self.writes.get_or_init(|| writes(self, ast)).4.contains(&(e, s))
    }

    /// The loops in which only the first replica writes this field (S-1582).
    pub fn first_only(&self, ast: &Ast, h: HoistId) -> Vec<NodeId> {
        let h = self.hoist(h);
        let mut inner = self.par_around(ast, h.expr);
        let mut skipped = Vec::new();
        while let Owner::Par(p) = inner {
            if inner == h.owner {
                break;
            }
            skipped.push(p);
            inner = self.par_around(ast, self.node(p).expr);
        }
        skipped
    }

    /// The innermost `par` around `e`, none of one in no `par`
    /// (`Owner::Output`).
    pub fn par_around(&self, ast: &Ast, e: ExprId) -> Owner {
        let at = self.writes.get_or_init(|| writes(self, ast)).2.get(&e);
        at.copied().unwrap_or(Owner::Output)
    }
}

/// [`FlowInfo::writes`].
pub(crate) type Writes = (
    HashSet<(ExprId, ClockStage, bool)>,
    HashSet<(ExprId, ClockStage)>,
    HashMap<ExprId, Owner>,
    HashMap<(ExprId, ClockStage), FlowStep>,
    HashSet<(ExprId, ClockStage)>,
);

/// The stages whose work in a branch runs whatever is chosen where they do
/// not decide it (§11.5).
pub(super) const GUARDED: [ClockStage; 2] = [ClockStage::Init, ClockStage::Param];

/// [`FlowInfo::writes`]: from the `let`s and the output, after the
/// expression, the stages of the writes in its subtree, its own ([`write`],
/// of a part in a branch of `if` / `match` its stages, [`part_write`]) and
/// its parts'; the innermost `par` around it, `par`; the expressions in the
/// branches the walk of `init`, `param` and the events goes through
/// ([`FlowInfo::see_through`]); and the own stages of each part
/// ([`FlowInfo::part_at`]), of the branches that guard it ([`Guards`]) on the
/// path the marking takes (`reads`'s `mark_positions` and `mark_arg`).
/// Per expression and stage, an event also looks up its source and walks
/// at most the depth of the branches around the expression.
fn writes(info: &FlowInfo, ast: &Ast) -> Writes {
    let reads = info.nodes.iter().flat_map(|n| &n.args);
    let args = reads.filter_map(|r| Some((r.expr, r.stage.or_else(|| super::reads::read_stage(r.at))?)));
    let args = args.filter(|(_, s)| GUARDED.contains(s)).collect();
    let mut w = Walk { info, ast, args, path: Vec::new(), out: Writes::default() };
    for e in info.direct_lets().map(|(_, l)| l.init).chain(info.output) {
        w.under(e, Owner::Output);
    }
    w.out
}

/// The stages of the writes and of the parts in a subtree ([`writes`]).
type Here = (Vec<(ClockStage, bool)>, Vec<ClockStage>);

/// The walk of [`writes`]: the arguments read at `init` and `param`, and
/// the guards of each step on the path to the expression walked now.
struct Walk<'a> {
    info: &'a FlowInfo,
    ast: &'a Ast,
    args: HashMap<ExprId, ClockStage>,
    path: Vec<(Guards, (FlowStep, ExprId))>,
    out: Writes,
}

impl Walk<'_> {
    fn under(&mut self, e: ExprId, par: Owner) -> Here {
        let (info, ast) = (self.info, self.ast);
        let g = self.guards();
        let mut here: Vec<_> = write(info, e).into_iter().collect();
        #[cfg(test)]
        tests::walked(info, ast, e, g);
        let mut parts = if g.top[0].is_some() { part_write(info, e, g) } else { Vec::new() };
        self.out.4.extend(parts.iter().map(|&s| (e, s)));
        // The event of a call in a branch already implies that branch.
        if !self.path.is_empty()
            && let Some(s @ ClockStage::Event(_)) = info.inner_stage(e)
        {
            parts.push(s);
        }
        self.out.3.extend(GUARDED.into_iter().filter_map(|s| Some(((e, s), g.cut(s)?))));
        if par != Owner::Output {
            self.out.2.insert(e, par);
        }
        let kind = &ast.expr(e).kind;
        let par = match (kind, info.node_of.get(&e)) {
            (ExprKind::Par { .. }, Some(&p)) => Owner::Par(p),
            _ => par,
        };
        // The steps to its parts, as the marking takes them ([`super::branching::steps`]).
        let (start, mut kids) = (self.path.len(), Vec::new());
        for s in super::branching::steps(ast, e) {
            if s.fresh {
                self.path.truncate(start);
            }
            kids.push((s.x, self.child(s.x, par, s.to)));
            s.keep.into_iter().for_each(|k| self.push(k, s.x));
        }
        self.path.truncate(start);
        for (_, (w, p)) in kids {
            here.extend(w);
            parts.extend(p);
        }
        self.record(e, (here, parts))
    }

    /// The walk of `x`, a part of the expression walked now, after `step`: of an
    /// argument read at `init` or `param`, under the branches around that decide
    /// it alone, as the marking reads it (`reads`'s `mark_arg`).
    fn child(&mut self, x: ExprId, par: Owner, step: Option<FlowStep>) -> Here {
        let g = self.guards();
        let cut = self.args.get(&x).map(|&s| self.path.split_off(g.reach(s)));
        let depth = self.path.len();
        step.into_iter().for_each(|s| self.push(s, x));
        let here = self.under(x, par);
        self.path.truncate(depth);
        self.path.extend(cut.into_iter().flatten());
        here
    }

    fn guards(&self) -> Guards {
        self.path.last().map(|p| p.0).unwrap_or_default()
    }

    fn push(&mut self, step: FlowStep, x: ExprId) {
        let g = self.guards().then(&self.info.decided, self.ast, step);
        self.path.push((g, (step, x)));
    }

    /// The writes and the parts of `e`, with those of the work of its parts.
    fn record(&mut self, e: ExprId, (mut here, mut parts): Here) -> Here {
        here.extend(parts.iter().map(|&s| (s, false)));
        here.sort_unstable();
        here.dedup();
        parts.sort_unstable();
        parts.dedup();
        if let Some(&(_, (step, _))) = self.path.last() {
            for &s in &parts {
                if let ClockStage::Event(src) = s
                    && !self.info.event_arms.contains(&(e, s))
                    && Guards::at_event(self.info, self.ast, src, self.path.iter().map(|p| p.1)).is_none()
                {
                    self.out.3.insert((e, s), step);
                }
            }
        }
        self.out.0.extend(here.iter().map(|&(s, late)| (e, s, late)));
        self.out.1.extend(parts.iter().map(|&s| (e, s)));
        (here, parts)
    }
}

/// The branches that guard the work of `init` and `param` of an expression
/// (§11.5), of the steps to it, outermost first: from the outermost, those
/// whose whole choosing sides ([`side`]) the stage decides, to the first it
/// does not decide.
/// The one judgment of the arguments a part reads at `init` and `param`
/// (`reads`'s `mark_arg`, and so E0815) and of the writes ([`writes`]).
/// Of each stage of [`GUARDED`]: `reach`, the steps to the first branch it does not
/// decide; `cut`, the step to that branch; `top`, whether it decides the outermost
/// branch, none of no branch.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Guards {
    len: usize,
    reach: [usize; 2],
    cut: [Option<FlowStep>; 2],
    top: [Option<bool>; 2],
}

impl Guards {
    /// Of the steps `path`.
    pub(super) fn of(decided: &HashMap<ExprId, Cond>, ast: &Ast, path: &[(FlowStep, ExprId)]) -> Guards {
        path.iter().fold(Guards::default(), |g, &(step, _)| g.then(decided, ast, step))
    }

    /// The first step guarding this event (§11.5). Branches containing its
    /// maker form a prefix: the event already stops when any of them stops.
    /// E0815 1 checks that the remaining choices can be read at this event.
    pub(super) fn at_event(
        info: &FlowInfo,
        ast: &Ast,
        src: crate::clock::EventSrc,
        mut path: impl Iterator<Item = (FlowStep, ExprId)>,
    ) -> Option<usize> {
        let made = info.event(src).and_then(|p| match p.from {
            EventFrom::Call(id) => Some(ast.expr(info.node(id).expr).span),
            EventFrom::Input(_) => None,
        });
        path.position(|(_, body)| !branching::made_in(ast, body, made))
    }

    /// Of these steps, then `step`.
    fn then(mut self, decided: &HashMap<ExprId, Cond>, ast: &Ast, step: FlowStep) -> Guards {
        for (i, s) in GUARDED.into_iter().enumerate() {
            let guards = Some(side(decided, ast, step).decided_by(s));
            if self.reach[i] == self.len && guards == Some(false) {
                self.cut[i] = Some(step);
            }
            self.reach[i] += usize::from(self.reach[i] == self.len && guards != Some(false));
            self.top[i] = self.top[i].or(guards);
        }
        self.len += 1;
        self
    }

    /// The steps from the outermost to the first branch the stage `s`
    /// (`init` or `param`) does not decide.
    pub(super) fn reach(self, s: ClockStage) -> usize {
        self.reach[usize::from(s != ClockStage::Init)]
    }

    /// The step to the first branch the stage `s` does not decide, none if it decides
    /// them all.
    fn cut(self, s: ClockStage) -> Option<FlowStep> {
        self.cut[usize::from(s != ClockStage::Init)]
    }

    /// Whether the stage `s` decides the outermost branch, none of no branch.
    pub(super) fn top(self, s: ClockStage) -> Option<bool> {
        self.top[usize::from(s != ClockStage::Init)]
    }
}

/// The parts of the choosing side of the branch at `step` (§11.5), each guard
/// with its arm: of an `if` its condition, of an arm the scrutinee and the
/// guards to it ([`super::branching::selection`]); of a guard, those before
/// it, which its own value does not choose (as the marking reads it under them).
fn side_parts(ast: &Ast, step: FlowStep) -> impl Iterator<Item = (ExprId, Option<usize>)> + '_ {
    let (test, arm, own) = match step {
        FlowStep::Test { cond, .. } => (Some((cond, None)), None, None),
        FlowStep::Arm { head, index, guard } => {
            (None, super::branching::selection(ast, head, index), guard.then_some(index))
        }
    };
    test.into_iter().chain(arm.into_iter().flatten()).filter(move |&(_, a)| own.is_none() || a != own)
}

/// The stage a part of a choosing side is decided at (`decided`,
/// [`FlowInfo::decided`]): of one the marking did not reach, `Late`.
fn decided_at(decided: &HashMap<ExprId, Cond>, c: ExprId) -> Cond {
    decided.get(&c).copied().unwrap_or(Cond::Late)
}

/// The choosing side of the branch at `step` (§11.5), by the stages its parts
/// ([`side_parts`]) are decided at, joined; of no part, `Late`.
fn side(decided: &HashMap<ExprId, Cond>, ast: &Ast, step: FlowStep) -> Cond {
    side_parts(ast, step).map(|(c, _)| decided_at(decided, c)).reduce(Cond::join).unwrap_or(Cond::Late)
}

/// The first part of the choosing side of the branch at `step` that the stage
/// `s` does not decide, with its arm of a guard: there is one where [`side`]
/// is not decided by `s`.
fn undecided(
    decided: &HashMap<ExprId, Cond>,
    ast: &Ast,
    step: FlowStep,
    s: ClockStage,
) -> Option<(ExprId, Option<usize>)> {
    side_parts(ast, step).find(|&(c, _)| !decided_at(decided, c).decided_by(s))
}

/// The stages of the work of the instance at `e`, in a branch (§11.5) whose
/// outermost branch around `g` tells of (its `top`): its entries of ticks,
/// and `init` and `param` where they decide it; none of another expression.
fn part_write(info: &FlowInfo, e: ExprId, g: Guards) -> Vec<ClockStage> {
    let Some(n) = info.node_of.get(&e).map(|&id| info.node(id)) else { return Vec::new() };
    if !matches!(n.kind, PlanKind::Instance { .. }) {
        return Vec::new();
    }
    let ticks = n.entries.iter().map(|x| x.caller).filter(|s| !GUARDED.contains(s));
    let guarded = GUARDED.into_iter().zip(g.top).filter(|&(_, t)| t == Some(true)).map(|(s, _)| s);
    guarded.chain(ticks).collect()
}

/// The write of `e` under its conditions: of a guarded field of no arm
/// (S-1157) its stage, else of a check (S-888 (c′)); and whether it is of
/// [`FlowInfo::late`].
fn write(info: &FlowInfo, e: ExprId) -> Option<(ClockStage, bool)> {
    if let Some(s) = info.inner_stage(e) {
        return Some((s, false));
    }
    let guarded = info.hoist_of(e).map(|h| info.hoist(h)).filter(|h| h.written() == Written::Guarded);
    guarded.map(|h| h.stage).or(info.check_of(e)).map(|s| (s, info.late.contains(&e)))
}
