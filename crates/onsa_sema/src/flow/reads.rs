//! The state marking (S-05): the stages at which each local is read
//! (`FlowInfo::read_at`), the stages it evaluates at and those of
//! `sample_tick()` (`FlowInfo::eval_at`, `FlowInfo::time_at`) and the
//! stage at which `sample_rate()` is read,
//! from the clocks of the walk ([`FlowInfo`], the `let`s), which tell what
//! the state keeps ([`FlowInfo::stored`]); and, in the same walk, the
//! subexpressions hoisted to a slower stage, whose parts are read there
//! ([`super::hoist`], §11.3). The lowering reads these and does not walk
//! the body again (R-91 (1), D-15).

use onsa_diag::hash::HashSet;
use onsa_syntax::ast::Ast;

use super::hoist::{Choose, Cond, Guards, Place};
use super::special::{Inputs, Missing};
use super::*;
use crate::body::LocalKind;
use crate::names::body::Binding;
use crate::signal::SlowField;

#[cfg(test)]
mod tests;

/// The evaluation of an inner initializer (§11.3). Only the use at
/// its written position is supported until argument uses (§11.5).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub(super) enum UseId {
    Position,
    Part(ExprId),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct Position {
    pub(super) place: Place,
    pub(super) guard: Cond,
    arg: UseId,
    saving: Option<ExprId>,
    path: Vec<(FlowStep, ExprId)>,
    pub(super) pars: Vec<NodeId>,
    pub(super) at: ClockStage,
    pub(super) root: usize,
    indices: Vec<NodeId>,
}

// A second visit leaves no unique evaluation.
pub(super) type Positions = HashMap<(ExprId, UseId), Option<Position>>;

fn position(rows: &Positions, init: ExprId) -> Option<&Position> {
    rows.get(&(init, UseId::Position))?.as_ref()
}

/// At or before this stage (§11.3). Distinct event sources have no order.
pub(super) fn by(s: ClockStage, at: ClockStage) -> bool {
    match s {
        ClockStage::Init | ClockStage::Param => s <= at,
        _ => s == at || s.stored_slower_than(at),
    }
}

impl Position {
    fn cut(&self, arg: lets::Argument) -> bool {
        self.arg != UseId::Part(arg.expr) && arg.reach < self.path.len()
    }

    fn runs(&self) -> bool {
        self.place != Place::Alias && !(self.place == Place::Const && self.guard.compile_time())
    }
}

impl FlowInfo {
    pub(super) fn position(&self, init: ExprId) -> Option<&Position> {
        position(&self.positions, init)
    }

    /// The stage function that binds this inner statement (§11.3).
    pub fn inner_stage(&self, init: ExprId) -> Option<ClockStage> {
        self.position(init).filter(|p| p.runs()).map(|p| self.run_stage(p.at))
    }

    /// A statement in the stored value is bound by the store (§11.3).
    pub fn inner_saved(&self, init: ExprId) -> bool {
        self.position(init).is_some_and(|p| p.saving.is_some())
    }

    /// Replicas at the definition, not the (possibly deeper) delay.
    pub fn saved_pars(&self, l: LocalId, stage: ClockStage) -> Option<&[NodeId]> {
        if !self.saved.contains(&(l, stage)) {
            return None;
        }
        let init = self.let_at(self.let_of_local()[&l]).init;
        Some(&self.position(init).expect("saved binding").pars)
    }

    pub fn guarded_constant(&self, init: ExprId) -> bool {
        self.position(init).is_some_and(|p| p.place == Place::Const && !p.pars.is_empty() && p.guard != Cond::None)
    }

    pub fn inner_alias(&self, init: ExprId) -> bool {
        self.position(init).is_some_and(|p| p.place == Place::Alias)
    }

    pub fn replica_of_let(&self, k: usize) -> Option<NodeId> {
        self.position(self.let_at(k).init)?.pars.last().copied()
    }

    pub fn contains_statement(&self, span: Span) -> bool {
        self.first_statement(span).is_some()
    }

    fn first_statement(&self, span: Span) -> Option<&FlowLet> {
        let lets = self.all_lets();
        let next = lets.partition_point(|l| l.span.start < span.start);
        lets.get(next).filter(|l| span.contains(l.span.start))
    }

    pub fn has_inner_lets(&self) -> bool {
        !self.positions.is_empty()
    }
}

/// Why an inner statement still waits (§11.3). Only Unplaced denotes
/// an inconsistency rather than a known limitation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Reason {
    Feedback,
    SavedPart,
    SavedStage,
    Revisited,
    ArmReread,
    OutOfScope,
    GuardedField,
    Later,
    TwoEvaluations,
    UnmarkedRead,
    ConstantBlock,
    UnsupportedStage,
    Unplaced,
}

/// The cause can be after the first statement of the blocked root.
#[derive(Clone, Copy)]
pub(super) struct Cause {
    pub(super) reason: Reason,
    span: Span,
    early: Option<ClockStage>,
}

impl Reason {
    pub(super) fn at(self, span: Span) -> Cause {
        Cause { reason: self, span, early: None }
    }

    fn argument(self, ast: &Ast, arg: lets::Argument) -> Cause {
        let early = (arg.at <= ClockStage::Param).then_some(arg.at);
        Cause { reason: self, span: ast.expr(arg.expr).span, early }
    }
}

impl Cause {
    // The saved locals and checks come from unordered tables.
    pub(super) fn keep_first(self, blocked: &mut HashMap<usize, Self>, root: usize) {
        let old = blocked.entry(root).or_insert(self);
        if old.reason == self.reason && self.span.start < old.span.start {
            *old = self;
        }
    }

    pub(super) fn diagnostic(self, span: Span) -> Diagnostic {
        use Reason::*;
        let d = Feature::InnerLet.diagnostic(Stage::Flow, span, &[]);
        if let (OutOfScope | TwoEvaluations, Some(at)) = (self.reason, self.early) {
            let at = at.shown(self.span);
            let msg = format!(
                "the part reads this argument at `{at}` before the branch is decided, even for a `sample` input. Write the expression in the argument or move the `let` outside the branch"
            );
            return d.with_note(self.span, msg);
        }
        let note = match self.reason {
            OutOfScope | TwoEvaluations | UnsupportedStage => "write it directly or move the `let` outside the block",
            UnmarkedRead => {
                "write the computation inside the argument that reads it. If a non-`rt` call would give E0815 there, move that call outside the branch"
            }
            Later => {
                "this statement must run at or before the stage of the enclosing value. Move it outside the block and keep its condition"
            }
            SavedPart => {
                "a part or a condition reads this value before the delay saves it. Write the expression where it is read or move the `let` before the delay"
            }
            SavedStage => {
                "this statement runs at a different stage from the delay. Write the expression directly or move the `let` before the delay"
            }
            ConstantBlock => {
                "a block inside a constant expression must have no statements. Write the value directly or move the `let` before the expression"
            }
            GuardedField | ArmReread | Revisited => {
                "this choice would require reading a local value again. Move the calculation outside the choice or write it where it is read"
            }
            Feedback => "move this `let` outside the block or put it before the delay and omit `^`",
            Unplaced => return d,
        };
        d.with_note(self.span, note)
    }
}

/// What the marking gives.
pub(super) struct Marked {
    pub(super) initial: Vec<ExprId>,
    pub(super) positions: Positions,
    pub(super) saved: HashSet<(LocalId, ClockStage)>,
    pub(super) aliases: HashMap<LocalId, (ExprId, Vec<Proj>)>,
    /// Direct roots requiring nonlocal evaluation or a save at stage end.
    pub(super) blocked: HashMap<usize, Cause>,
    pub(super) statements: HashMap<ExprId, Reason>,
    pub(super) later: Option<Span>,
    pub(super) read_at: HashMap<LocalId, BTreeSet<ClockStage>>,
    pub(super) sample_rate_at: Option<ClockStage>,
    /// `FlowInfo::eval_at`, `FlowInfo::time_at`, `FlowInfo::work` (of the
    /// hoisted fields and the checks), `FlowInfo::late` and `FlowInfo::back`.
    pub(super) eval_at: BTreeSet<ClockStage>,
    pub(super) time_at: BTreeSet<ClockStage>,
    pub(super) work: HashSet<(u32, ClockStage)>,
    pub(super) late: HashSet<ExprId>,
    pub(super) back: HashSet<ExprId>,
    /// The first non-`rt` call with a nonconstant argument selected by a
    /// condition decided after `init`, in file order (E0815, §11.5).
    pub(super) diag: Option<Diagnostic>,
    /// The hoisted subexpressions in the order of the walk, with their
    /// stages, owners, whether they are guarded and their arms, of which the
    /// plan makes its table.
    pub(super) hoisted: Vec<super::hoist::Marked>,
    pub(super) fallen: Vec<(Span, ClockStage, &'static str)>,
    /// `FlowInfo::checks` and `FlowInfo::konsts`.
    pub(super) checks: HashMap<ExprId, ClockStage>,
    pub(super) konsts: Vec<FlowConst>,
    /// `FlowInfo::decided`.
    pub(super) decided: HashMap<ExprId, Cond>,
    /// `FlowInfo::event_arms`.
    pub(super) event_arms: HashSet<(ExprId, ClockStage)>,
}

impl FlowInfo {
    /// A shared prefix ends at its last test, before any tests or
    /// expressions specific to its first reader.
    pub fn prefix_pars(&self, ast: &Ast, k: &FlowConst, head: ExprId, index: usize) -> Vec<NodeId> {
        if k.pars.is_empty() {
            return Vec::new();
        }
        let (last, _) = branching::selection(ast, head, index - 1).unwrap().last().unwrap();
        let end = k.selectors.iter().position(|&c| c == last).unwrap();
        self.replicas(ast, &k.pars, k.selectors[..=end].iter().copied())
    }

    /// Project the surrounding replicas onto the indices read by the expression
    /// and all the conditions selecting it (including runtime conditions, §12.5).
    pub fn replicas(&self, ast: &Ast, pars: &[NodeId], roots: impl Iterator<Item = ExprId>) -> Vec<NodeId> {
        self.used_indices(ast, pars, roots, &self.positions)
    }

    fn used_indices(
        &self,
        ast: &Ast,
        pars: &[NodeId],
        roots: impl Iterator<Item = ExprId>,
        rows: &Positions,
    ) -> Vec<NodeId> {
        if pars.is_empty() {
            return Vec::new();
        }
        let reads = local_reads(&self.body, roots, |x| ast.value_exprs(x));
        // The value of an earlier binding already includes its selectors.
        let mut inherited = HashSet::default();
        for v in &reads {
            if let Some(&k) = self.let_of_local().get(v)
                && let Some(p) = position(rows, self.let_at(k).init)
            {
                inherited.extend(p.indices.iter().copied());
            }
        }
        pars.iter()
            .copied()
            .filter(|&p| {
                inherited.contains(&p) || matches!(self.node(p).kind, PlanKind::Par { var, .. } if reads.contains(&var))
            })
            .collect()
    }
}

pub(super) fn locals(body: &BodyInfo, ast: &Ast, roots: impl Iterator<Item = ExprId>) -> HashSet<LocalId> {
    local_reads(body, roots, |x| ast.work_exprs(x))
}

fn local_reads(
    body: &BodyInfo,
    roots: impl Iterator<Item = ExprId>,
    children: impl Fn(ExprId) -> Vec<ExprId>,
) -> HashSet<LocalId> {
    let mut todo: Vec<_> = roots.collect();
    let mut reads = HashSet::default();
    while let Some(x) = todo.pop() {
        if let Some(&Target::Local(l)) = body.targets.get(&x) {
            reads.insert(l);
        }
        todo.extend(children(x));
    }
    reads
}

/// Expression making the value and its evaluation stage. A compile-time
/// value (None) precedes even init.
type ValueUnit = (ExprId, Option<ClockStage>);

struct Marker<'a> {
    ast: &'a Ast,
    text: &'a str,
    body: &'a BodyInfo,
    info: &'a FlowInfo,
    choose: Choose<'a>,
    /// The walk had a diagnostic: it did not record the nodes it did not
    /// reach (in a branch).
    missing: Option<&'a Missing>,
    flow: DefId,
    non_rt: &'a HashSet<ExprId>,
    /// The `let` whose initializer is marked now (its index), or the output.
    consumer: usize,
    unit: Option<ValueUnit>,
    units: HashMap<ExprId, ValueUnit>,
    /// The conditions on the path to the expression marked now, each with
    /// the conditions on its own path (§11.3: of an `if`, the left of `&&` /
    /// `||`, the scrutinee and the guards before of a `match`).
    conds: Vec<Condition>,
    /// Each step with the expression it enters. Unlike conds, one per match.
    path: Vec<(FlowStep, ExprId)>,
    /// The conditions read at a stage, for a guarded part there.
    cond_read: HashSet<(ExprId, ClockStage)>,
    /// Subexpressions already in the hoist or constant table.
    seen: HashSet<ExprId>,
    /// The parts of a constant expression are marked (their reads only).
    konst: bool,
    /// Even a literal initial value has a shared entry for init and reset.
    initializers: HashSet<ExprId>,
    /// The `par`s of the walk by their expressions, and those whose bodies
    /// hold the expression marked now, the innermost last.
    par_of: HashMap<ExprId, NodeId>,
    pars: Vec<NodeId>,
    firsts: HashSet<ExprId>,
    past: HashSet<LocalId>,
    /// The `match` and arm of each pattern binding ([`Marker::chain`]).
    arm_of: HashMap<LocalId, (ExprId, u32)>,
    /// The arguments of a part under a condition (in a branch, §11.5) are
    /// marked now, of the flow `def` ([`Marker::refuse`]).
    branch_arg: bool,
    /// The arguments a part reads at `init`, `param` or an event marked now, outermost
    /// first: the number of conditions kept by [`Marker::mark_arg`] for
    /// each ([`Marker::konst_cond`]).
    args: Vec<ArgumentPath>,
    part_bindings: Vec<Option<ClockStage>>,
    /// Root par index of a chain of earlier names, or None for a failed chain.
    par_roots: HashMap<LocalId, Option<ExprId>>,
    /// Arguments evaluated separately, and refusals at an inner initializer's position.
    part_args: HashMap<ExprId, lets::Argument>,
    arg: UseId,
    saving: Option<(ExprId, ClockStage)>,
    early: HashSet<ExprId>,
    local_reads: HashSet<ExprId>,
    conditional: Vec<(usize, Diagnostic)>,
    def: DefId,
    out: Marked,
}

/// The suffix of choices ignored by a part, still guarding statements
/// the argument value does not read (§11.5).
struct ArgumentPath {
    at: ClockStage,
    expr: ExprId,
    kept: usize,
    depth: usize,
    conds: Vec<Condition>,
    path: Vec<(FlowStep, ExprId)>,
}

#[derive(Clone, Copy)]
struct Condition {
    expr: ExprId,
    outer: Cond,
    depth: usize,
    /// The step to the guard it is, of its arm.
    guard: Option<FlowStep>,
    /// The stage it is decided at, of itself (`FlowInfo::decided`).
    own: Cond,
}

/// The rule of an E0815 of a part of a tick refused in an argument of a part
/// in a branch, whose two fixes differ (§11.5, S-1556).
const TWO_FIXES: &str = "the two fixes differ: `at` on the names it reads keeps it in the branch, computed where it is reached, and the flow runs as before; a `let` before the condition takes it out of the branch, so the parts in it run always, and a value it reads of a call in the branch differs right after the branch is chosen again (§11.5)";

/// Why [`Choose::place`] refused a part of a tick ([`Marker::refuse`]).
enum Why {
    /// A condition decided at this stage selects it.
    Cond(ClockStage),
    NotCopy,
}

/// The stage a read at the clock `c` is at: a constant at `init`, the first
/// stage; none of a clock
/// in error, which comes with a diagnostic of the callee and is not lowered.
pub(super) fn read_stage(c: Clock) -> Option<ClockStage> {
    match c {
        Clock::Const => Some(ClockStage::Init),
        c => c.stage(),
    }
}

impl ArgRead {
    pub(super) fn read_stage(&self) -> Option<ClockStage> {
        self.stage.or_else(|| read_stage(self.at))
    }
}

/// The stages each local is read at and the stage at which `sample_rate()`
/// is read (S-05), in the module of `ast` and `text`, from the recorded body, also
/// one with a diagnostic, of the output the body writes at `out_stage` (§11.9: the
/// tick of an output at `sample / N`). A `let` in error is not marked.
pub(super) fn mark_all(
    (a, id): (&Analysis, DefId),
    (ast, text): (&Ast, &str),
    info: &FlowInfo,
    inputs: &Inputs,
    missing: Option<&Missing>,
) -> Marked {
    let walk = |readers| mark_pass((a, id), (ast, text), info, inputs, missing, readers);
    let mut m = walk(info.uses.part_bindings(ast, info, None));
    // Only a failed placement needs a second walk. The first has found
    // the actual argument stages and ordinary event reads for all chains.
    if m.out.blocked.values().any(|r| r.reason == Reason::OutOfScope) {
        let readers = info.uses.part_bindings(ast, info, Some((&m.part_args, &m.out)));
        if readers != m.part_bindings {
            m = walk(readers);
        }
    }
    m.check_conditional();
    m.out.konsts.sort_by_key(|k| ast.expr(k.expr).span.start);
    m.out
}

fn mark_pass<'a>(
    (a, id): (&'a Analysis, DefId),
    (ast, text): (&'a Ast, &'a str),
    info: &'a FlowInfo,
    inputs: &'a Inputs,
    missing: Option<&'a Missing>,
    part_bindings: Vec<Option<ClockStage>>,
) -> Marker<'a> {
    let body = &info.body;
    let Inputs { nodes, sample_rate, sample_tick } = inputs;
    let choose = Choose { a, ast, body, clocks: &info.clocks, nodes, sample_rate, sample_tick };
    let par_of = info.nodes.iter().enumerate().filter(|(_, r)| matches!(r.kind, PlanKind::Par { .. }));
    let par_of = par_of.map(|(i, r)| (r.expr, NodeId(i as u32))).collect();
    let firsts = info.nodes.iter().filter_map(|r| r.kind.stored()).collect();
    let mut m = Marker {
        ast,
        text,
        body,
        info,
        choose,
        missing,
        flow: id,
        non_rt: &info.non_rt,
        consumer: info.output_index(),
        unit: None,
        units: HashMap::default(),
        conds: Vec::new(),
        path: Vec::new(),
        cond_read: HashSet::default(),
        seen: HashSet::default(),
        konst: false,
        initializers: info
            .nodes
            .iter()
            .filter_map(|r| match r.kind {
                PlanKind::Prev { init: InitArg::Const(e), .. }
                | PlanKind::Delay { init: InitArg::Const(e), .. }
                | PlanKind::Vdelay { init: InitArg::Const(e), .. } => Some(e),
                _ => None,
            })
            .collect(),
        par_of,
        pars: Vec::new(),
        firsts,
        past: info
            .all_lets()
            .iter()
            .filter(|l| a.names.get(&id).is_some_and(|n| n.past_lets.contains(&l.stmt)))
            .flat_map(|l| l.locals.iter().copied())
            .collect(),
        arm_of: HashMap::default(),
        branch_arg: false,
        args: Vec::new(),
        part_bindings,
        par_roots: HashMap::default(),
        part_args: HashMap::default(),
        arg: UseId::Position,
        saving: None,
        early: HashSet::default(),
        local_reads: HashSet::default(),
        conditional: Vec::new(),
        def: id,
        out: Marked {
            initial: Vec::new(),
            positions: Positions::default(),
            saved: HashSet::default(),
            aliases: HashMap::default(),
            blocked: HashMap::default(),
            statements: HashMap::default(),
            later: None,
            read_at: HashMap::default(),
            sample_rate_at: None,
            eval_at: BTreeSet::new(),
            time_at: BTreeSet::new(),
            work: HashSet::default(),
            late: HashSet::default(),
            back: HashSet::default(),
            diag: None,
            hoisted: Vec::new(),
            fallen: Vec::new(),
            checks: HashMap::default(),
            konsts: Vec::new(),
            decided: HashMap::default(),
            event_arms: HashSet::default(),
        },
    };
    // The `let`s and the output are evaluated at their stages whether and
    // where they are read (§11.3, S-1093, S-1196): roots under no condition.
    for (k, l) in info.direct_lets() {
        if let Some(s) = read_stage(l.stage) {
            m.consumer = k;
            m.mark(l.init, s, Cond::None);
        }
    }
    if let Some(e) = info.output {
        m.consumer = info.output_index();
        m.mark(e, info.out_stage.expect("output of the walk"), Cond::None);
    }
    m
}

/// The locals of the `let`s the initializer of each `let` reads (by its
/// index; the last, the output), `^y` too, of the edges of the plan
/// ([`FlowInfo::edges`]): a read by a node is of the nearest `let` or the
/// output that holds it. One pass of the nodes (a `par` comes before the
/// nodes of its body) and one of the edges.
pub(super) fn deps(info: &FlowInfo, let_of_local: &HashMap<LocalId, usize>) -> Vec<HashSet<LocalId>> {
    let (out, owners) = (info.output_index(), info.node_owners());
    let mut deps = vec![HashSet::default(); out + 1];
    for e in info.edges.iter() {
        let Vertex::Local(v) = e.from else { continue };
        let k = match e.to {
            _ if !let_of_local.contains_key(&v) => continue,
            Vertex::Let(k) => k as usize,
            Vertex::Output => out,
            Vertex::Node(id) => owners.get(id.0 as usize).copied().unwrap_or(usize::MAX),
            Vertex::Local(_) => usize::MAX,
        };
        let Some(d) = deps.get_mut(k) else {
            onsa_diag::internal::bug(None, format!("an edge read by no `let` and not by the output: {e:?}"))
        };
        d.insert(v);
    }
    deps
}

/// The locals of the `let`s reached from the output and from the `let`s
/// that bind no name (§5.1, S-727), through the reads `deps` ([`deps`]):
/// each `let` is visited once, so the walk is linear in the `let`s and their
/// reads, and ends.
pub(super) fn reached(
    info: &FlowInfo,
    deps: &[HashSet<LocalId>],
    let_of_local: &HashMap<LocalId, usize>,
) -> HashSet<LocalId> {
    // SPEC-GAP(S-1633): a nested discard is a root only when its enclosing
    // initializer (or the output) is reached.
    let mut discards = HashMap::<usize, Vec<usize>>::default();
    for (k, l) in info.all_lets().iter().enumerate().filter(|(_, l)| l.binds_none()) {
        discards.entry(l.parent.unwrap_or(info.output_index())).or_default().push(k);
    }
    let mut todo = vec![info.output_index()];
    let mut seen = vec![false; deps.len()];
    let mut out = HashSet::default();
    while let Some(k) = todo.pop() {
        todo.extend(discards.remove(&k).into_iter().flatten());
        for &id in &deps[k] {
            out.insert(id);
            let j = let_of_local[&id];
            if !std::mem::replace(&mut seen[j], true) {
                todo.push(j);
            }
        }
    }
    out
}

/// The E0309 of the bindings of the complete flow `id` that are not used
/// (§5.1, S-129, S-1146), of the names stage's record: a `let` not
/// [`reached`], whose notes show the `let`s that read it, and a binding of
/// an arm by its reads; the first, which the unit reports. Reported of the
/// last stage (S-726).
pub(super) fn unused(a: &Analysis, id: DefId, ast: &Ast, info: &FlowInfo) -> Option<Diagnostic> {
    let names = a.names.get(&id).filter(|n| n.complete)?;
    let locals = info.let_of_local();
    let deps = &deps(info, locals);
    let reached = reached(info, deps, locals);
    let mut readers: HashMap<LocalId, Vec<Span>> = HashMap::default();
    for (l, d) in info.all_lets().iter().zip(deps) {
        d.iter().for_each(|&v| readers.entry(v).or_default().push(ast.pat(l.pat).span));
    }
    let unreached = |b: &Binding| {
        let Some(&v) = b.sites.first().and_then(|p| info.body.pat_locals.get(p)) else {
            onsa_diag::internal::bug(Some(b.span), "a `let` of a flow with no local")
        };
        (!reached.contains(&v)).then(|| readers.get(&v).cloned().unwrap_or_default())
    };
    use crate::names::body::{unused, unused_binding};
    #[cfg(test)]
    tests::record(names, &unreached, ast);
    let first = unused(names, &unreached)
        .reduce(|x, y| if Diagnostic::place_before(y.0.span, x.0.span, ast.bare()) { y } else { x });
    first.map(|(b, readers)| unused_binding(b, ast, readers))
}

impl Marker<'_> {
    /// The innermost replica the value or its selection depends on (§11.3).
    /// Tick fields stay in every replica. Delay internals are node fields.
    fn hoist_par(&self, e: ExprId, s: ClockStage) -> Option<NodeId> {
        if self.pars.is_empty() || !matches!(s, ClockStage::Init | ClockStage::Param) {
            return self.pars.last().copied();
        }
        let roots = std::iter::once(e).chain(self.conds.iter().map(|c| c.expr));
        let reads = locals(self.body, self.ast, roots);
        // S-1592. Bindings introduced inside the subexpression do not count as `par` body bindings.
        let at = self.ast.expr(e).span;
        self.pars.iter().rev().copied().find(|&p| {
            let par = self.ast.expr(self.info.node(p).expr).span;
            reads.iter().any(|l| {
                let pos = self.body.locals[l.0 as usize].span.start;
                par.contains(pos) && !at.contains(pos)
            })
        })
    }

    /// Record the actual evaluation, including a discard, before checking its uses.
    fn evaluation(&self, block: ExprId, at: ClockStage, place: Place, guard: Cond) -> Option<Position> {
        self.info.clocks.stage(block)?;
        let at = match place {
            Place::Here | Place::Const | Place::Alias => at,
            Place::Hoist(s) | Place::Field(s) | Place::Arm(s) | Place::Check(s) => s,
            Place::Refuse(_) | Place::NotCopy(_) => return None,
        };
        Some(Position {
            place,
            guard,
            at,
            arg: self.arg,
            saving: self.saving.map(|(x, _)| x),
            path: self.path.clone(),
            pars: self.pars.clone(),
            root: self.consumer,
            indices: Vec::new(),
        })
    }

    /// Marks `e`, read at the stage `at` under the conditions `g` on its
    /// path: hoisted ([`Choose::place`]), it is evaluated, and its parts
    /// read, at its own stage; guarded, the conditions on its path are read
    /// there too. Record a computed constant once. Keep its parts marked
    /// at runtime stages for state layout and the flow graph.
    fn mark(&mut self, e: ExprId, at: ClockStage, g: Cond) {
        // The tail alone determines a block's value. Start each statement
        // at its own stage before choosing fields for its subexpressions.
        let binding = self.info.innermost_let(e).filter(|&k| self.info.let_at(k).init == e);
        let outer = (self.konst, self.unit);
        let unit = *self.unit.get_or_insert((e, Some(at)));
        // Keep the first value walk, before restoring the choices of a
        // discard in an argument. A guard can be read again at another stage.
        if let Some(k) = binding
            && !self.info.scopes.direct(self.info.let_at(k).block)
        {
            self.units.entry(e).or_insert(unit);
        }
        if binding.is_some() {
            self.konst = false;
        }
        if let Some(k) = binding
            && let Some(a) = self.args.last()
            && self.ast.expr(a.expr).span.contains(self.ast.expr(e).span.start)
            && self.part_bindings[k].is_none()
        {
            let a = self.args.pop().unwrap();
            let arg = std::mem::replace(&mut self.arg, UseId::Position);
            let inside = self.conds.split_off(a.kept);
            self.conds.extend_from_slice(&a.conds);
            let outer_guard = self.joined(self.conds.len());
            for mut c in inside.iter().copied() {
                c.depth += a.path.len();
                c.outer = outer_guard.join(c.outer);
                self.conds.push(c);
            }
            self.path.splice(a.depth..a.depth, a.path.iter().copied());
            let guard = self.joined(self.conds.len());
            // Reaching the statement can require the argument's own
            // choices again, after the stage that made its value.
            if guard == Cond::Late && !inside.is_empty() {
                self.read_range(a.at, a.depth + a.path.len(), self.path.len());
            }
            self.mark_value(e, a.at, guard, binding);
            self.path.drain(a.depth..a.depth + a.path.len());
            self.conds.truncate(a.kept);
            self.conds.extend(inside);
            self.arg = arg;
            self.args.push(a);
        } else {
            self.mark_value(e, at, g, binding);
        }
        (self.konst, self.unit) = outer;
    }

    fn mark_value(&mut self, e: ExprId, at: ClockStage, g: Cond, binding: Option<usize>) {
        let inner = binding.map(|k| self.info.let_at(k)).filter(|l| !self.info.scopes.direct(l.block));
        let constant = binding.filter(|&k| self.info.let_at(k).stage == Clock::Const);
        let mut at = at;
        let mut alias = false;
        if let Some(l) = inner
            && let Some(s) = read_stage(l.stage)
        {
            // SPEC-GAP(S-1641): only extend extraction aliases to init/param
            // for a dropped choice or a read before the statement runs.
            let cut = binding.and_then(|k| self.part_bindings[k]).is_some_and(|stage| {
                s <= ClockStage::Param
                    && match stage {
                        ClockStage::Event(_) => stage < at && g.tickless(s).is_none(),
                        ClockStage::Tick(_) => false,
                        _ => Guards::of(&self.out.decided, self.ast, &self.path).reach(stage) < self.path.len(),
                    }
            });
            if constant.is_some() {
                // Keep the replica indices of the binding for constant expressions.
                if cut {
                    self.alias(l, s, cut);
                }
            } else if (self.saving.is_some() || s.slow_tick() || matches!(s, ClockStage::Event(_)) || cut)
                && self.alias(l, s, cut)
            {
                alias = true;
                at = s;
            } else if matches!(s, ClockStage::Init | ClockStage::Param) {
                at = g.tickless(s).unwrap_or(at);
            } else if g.admits(s)
                || s == ClockStage::SAMPLE
                || matches!(s, ClockStage::Event(_)) && self.choose.nodes.contains_key(&e)
            {
                at = s;
            }
        }
        let (place, g) = match self.konst {
            true => (Place::Here, g),
            false if constant.is_some() => {
                let g = self.konst_cond(g);
                at = if g.compile_time() { ClockStage::Init } else { g.decided(at) };
                (Place::Const, g)
            }
            false => match self.place(e, at, g) {
                Place::Check(_) | Place::Const => (self.place(e, at, self.konst_cond(g)), self.konst_cond(g)),
                place => (place, g),
            },
        };
        if let Some(l) = inner {
            let row = self.evaluation(l.block, at, if alias { Place::Alias } else { place }, g);
            if let Some(p) = position(&self.out.positions, e)
                && row.as_ref().is_some_and(|r| r.at == p.at && r.arg == p.arg && r.path == p.path && r.pars == p.pars)
            {
                return;
            }
            if let Some((_, stage)) = self.saving
                && row.as_ref().is_some_and(|p| p.runs() && p.at != stage)
            {
                self.out.statements.entry(e).or_insert(Reason::SavedStage);
            }
            self.out
                .positions
                .entry((e, UseId::Position))
                .and_modify(|p| {
                    *p = None;
                    self.out.statements.entry(e).or_insert(Reason::Revisited);
                })
                .or_insert(row);
            if alias {
                return;
            }
            if let ClockStage::Event(src) = at {
                self.read_range(at, self.event_start(src), self.path.len());
            } else if g != Cond::None && g != Cond::Late && !self.konst {
                self.read_conds(at, usize::MAX);
            }
        }
        if binding.is_some() {
            self.unit = Some((e, Some(at)));
        }
        let at = match place {
            Place::Hoist(s) | Place::Field(s) | Place::Arm(s) => {
                self.unit = Some((e, Some(s)));
                // A part of a condition read again (`read_conds`) is in the
                // table once.
                if !self.seen.insert(e) {
                    return;
                }
                // S-1582. Outside all replicas the containing binding is
                // the one around the outermost par, not a binding in its body.
                let owner = match self.hoist_par(e, s) {
                    Some(p) => Owner::Par(p),
                    None => {
                        let site = self.pars.first().map_or(e, |&p| self.info.node(p).expr);
                        self.info.innermost_let(site).map_or(Owner::Output, |k| Owner::Let(k as u32))
                    }
                };
                let guarded = g != Cond::None && matches!(place, Place::Hoist(_));
                let arms = if matches!(place, Place::Arm(_)) { self.chain(e, s) } else { Vec::new() };
                self.out.hoisted.push((e, s, owner, guarded, arms));
                self.out.work.insert((self.consumer as u32, s));
                self.mark_late(e);
                if guarded {
                    if let ClockStage::Event(src) = s
                        && !self.out.positions.is_empty()
                    {
                        self.read_range(s, self.event_start(src), self.path.len());
                    } else {
                        self.read_conds(s, usize::MAX);
                    }
                }
                if s.stored_slower_than(at) {
                    self.no_default((e, e), s, SlowField::Part);
                }
                s
            }
            Place::Check(_) | Place::Const => {
                self.unit = Some((e, (!g.compile_time()).then(|| g.decided(at))));
                let first = self.seen.insert(e);
                if !g.compile_time() && constant.is_none() {
                    if let Place::Check(s) = place {
                        self.out.checks.insert(e, s);
                        self.out.work.insert((self.consumer as u32, s));
                        self.mark_late(e);
                        self.read_conds(s, usize::MAX);
                        self.konst_parts(e, s, g);
                    }
                    self.konst_parts(e, at, g);
                } else if first && !self.info.uses.is_empty() {
                    self.konst_parts(e, at, g);
                }
                if first {
                    // S-1513, R-717. Only the tail supplies the value of a
                    // whole block. Statements inside that value would run
                    // before even its leftmost operand.
                    let mut value = e;
                    while let ExprKind::Block(b) = &self.ast.expr(value).kind
                        && let Some(tail) = b.tail
                    {
                        value = tail;
                    }
                    if let Some(l) = self.info.first_statement(self.ast.expr(value).span) {
                        self.out.statements.entry(l.init).or_insert(Reason::ConstantBlock);
                    }
                    let expr = match &self.ast.expr(e).kind {
                        ExprKind::Block(b) if constant.is_some() && !b.stmts.is_empty() => b.tail.unwrap_or(e),
                        _ => e,
                    };
                    let mut selectors = Vec::new();
                    if !self.pars.is_empty() {
                        selectors.extend(self.conds.iter().map(|c| c.expr));
                    }
                    let roots = std::iter::once(e).chain(selectors.iter().copied());
                    let pars = self.info.used_indices(self.ast, &self.pars, roots, &self.out.positions);
                    if constant.is_some()
                        && let Some(Some(row)) = self.out.positions.get_mut(&(e, UseId::Position))
                    {
                        row.indices.clone_from(&pars);
                    }
                    self.out.konsts.push(FlowConst {
                        expr,
                        pars,
                        selectors,
                        cond: g,
                        path: self.path.iter().filter_map(|&(s, _)| self.constant_step(s, at)).collect(),
                        binding: constant,
                    });
                }
                return;
            }
            Place::Here | Place::Alias => at,
            Place::Refuse(s) => {
                // The first that refuses it: the join of two may be decided at neither's.
                let of = |c: &Condition| self.choose.cond_stage(c.expr, at);
                let c = self.conds.iter().map(of).find(|c| !c.admits(s)).unwrap_or(g);
                return self.refuse(e, s, Why::Cond(c.decided(at)));
            }
            Place::NotCopy(s) => return self.refuse(e, s, Why::NotCopy),
        };
        let fallen = &self.choose.a.inputs.fallen;
        if !fallen.is_empty()
            && let Some(&why) = fallen.get(&(self.flow, e))
        {
            self.out.fallen.push((self.ast.expr(e).span, at, why));
        }
        if !self.konst || !g.compile_time() {
            self.out.eval_at.insert(at);
        }
        let ast = self.ast;
        let expr = ast.expr(e);
        match &expr.kind {
            ExprKind::Path(_) | ExprKind::Feedback(_) | ExprKind::Field { .. } => {
                if let Some(&Target::Local(id)) = self.body.targets.get(&e) {
                    if !self.info.uses.is_empty() {
                        self.local_read(e, id, at);
                    }
                    let mut name_at = e;
                    let id = if let Some(&(root, _)) = self.out.aliases.get(&id) {
                        if let Some(s) = self.info.clocks.own_stage(id) {
                            self.out.read_at.entry(id).or_default().insert(s);
                        }
                        name_at = root;
                        let Target::Local(v) = self.body.targets[&root] else { unreachable!() };
                        v
                    } else {
                        id
                    };
                    if let Some((arg, _)) = self.saving
                        && let Some(&k) = self.info.let_of_local().get(&id)
                        && !self.info.scopes.direct(self.info.let_at(k).block)
                        && position(&self.out.positions, self.info.let_at(k).init).is_none_or(|p| p.saving != Some(arg))
                        && (self.info.let_at(k).stage != Clock::Const || matches!(expr.kind, ExprKind::Feedback(_)))
                    {
                        // An ordinary alias reads its original name. A forward
                        // reference has no position or alias yet.
                        self.out.saved.insert((id, at));
                    }
                    self.out.read_at.entry(id).or_default().insert(at);
                    self.read_event_arm(id, at);
                    let own = self.info.clocks.own_stage(id).filter(|s| s.stored_slower_than(at));
                    if let Some(s) = own.filter(|_| self.body.locals[id.0 as usize].kind != LocalKind::MatchBind) {
                        let name = self.ast.expr(name_at).span.text_in(self.text);
                        self.no_default((e, name_at), s, SlowField::Name(name));
                    }
                }
                if let ExprKind::Field { base, .. } = &expr.kind
                    && !self.body.targets.contains_key(&e)
                {
                    self.mark(*base, at, g);
                }
            }
            ExprKind::Call { callee, args, .. } => {
                // A modifier: its chain is its head's node (§11.9).
                if let Some(&Some(receiver)) = self.choose.nodes.get(&e) {
                    self.mark(receiver, at, g);
                } else if self.choose.nodes.contains_key(&e) {
                    let info = self.info;
                    let node = info.node_of.get(&e).map(|&id| info.node(id));
                    let args = match (node, self.missing) {
                        (Some(node), _) => {
                            if matches!(node.kind, PlanKind::Instance { .. }) {
                                if self.saving.is_some() {
                                    self.early.extend(node.args.iter().map(|r| r.expr));
                                    self.early.extend(self.conds.iter().map(|c| c.expr));
                                }
                                self.read_guards(node);
                            } else if self.saving.is_some() {
                                // SPEC-GAP(S-1642): K2 includes modifiers on built-in delays.
                                self.early.extend(node.chain.iter().filter_map(|m| m.cond));
                            }
                            if let PlanKind::Vdelay { d, split: VdelaySplit::Keep(s), .. } = node.kind {
                                self.out.work.insert((self.consumer as u32, s));
                                self.mark_late(d);
                            }
                            node.args.as_slice()
                        }
                        (_, Some(missing)) => missing.get(&e).map_or(&[][..], Vec::as_slice),
                        _ => onsa_diag::internal::bug(Some(expr.span), "a node the walk of the clocks did not reach"),
                    };
                    // Its arguments are roots of their own, under the body of
                    // a `par` around it and the conditions on its path.
                    let outer = std::mem::replace(&mut self.branch_arg, g != Cond::None);
                    #[cfg(test)]
                    tests::branch(self.def, e, self.branch_arg);
                    for r in args {
                        // The `init` of a delay in the first argument of another.
                        if r.at == Clock::Init && self.back(r.expr) {
                            self.out.late.insert(r.expr);
                        }
                        if let Some(s) = r.read_stage() {
                            // A periodic modifier condition in a branch is selected at
                            // the body's sample, even for a call giving an event (§11.5).
                            let cond = |n: &PlanNode| n.chain.iter().any(|m| m.cond == Some(r.expr));
                            let s = if self.branch_arg && s.slow_tick() && node.is_some_and(cond) {
                                ClockStage::SAMPLE
                            } else {
                                s
                            };
                            let (arg, saving) = (self.arg, self.saving);
                            if self.firsts.contains(&r.expr) {
                                self.saving = Some((r.expr, s));
                            }
                            if s != ClockStage::SAMPLE {
                                self.arg = UseId::Part(r.expr);
                            }
                            let distance = node.is_some_and(|n| {
                                matches!(n.kind,
                                PlanKind::Vdelay { d, split: VdelaySplit::Const, .. } if d == r.expr)
                            });
                            let unit = self.unit.replace((r.expr, (!distance).then_some(s)));
                            self.mark_arg(r.expr, s, g, at);
                            self.unit = unit;
                            (self.arg, self.saving) = (arg, saving);
                        }
                    }
                    self.branch_arg = outer;
                } else if self.choose.sample_rate.contains(&e) {
                    self.out.sample_rate_at = Some(self.out.sample_rate_at.map_or(at, |s| s.max(at)));
                } else if self.choose.sample_tick.contains(&e) {
                    self.out.time_at.insert(at);
                } else {
                    self.non_rt_here(e, *callee, at, g);
                    if let Some(base) = crate::names::body::receiver(ast, *callee)
                        && self.body.expr_types.contains_key(&base)
                    {
                        self.mark(base, at, g);
                    }
                    for x in args {
                        self.mark(x.expr, at, g);
                    }
                }
            }
            // A `par` a walk with a diagnostic did not reach has no
            // node, and a flow in error no table: its body is marked for
            // the reads and the diagnostics only.
            ExprKind::Par { body, .. } => match self.par_of.get(&e) {
                Some(&p) => {
                    self.pars.push(p);
                    self.mark(*body, at, g);
                    self.pars.pop();
                }
                None if self.missing.is_some() => self.mark(*body, at, g),
                None => onsa_diag::internal::bug(Some(expr.span), "a `par` the walk of the clocks did not reach"),
            },
            ExprKind::Match { scrutinee, arms, .. } => {
                if arms.iter().filter_map(|a| a.guard).chain([*scrutinee]).any(|x| self.back(x)) {
                    let (body, past) = (self.body, &mut self.past);
                    let mut bind = |q, _: &_| past.extend(body.pat_locals.get(&q));
                    arms.iter().for_each(|a| crate::pat::each_bind(ast, a.pat, true, &mut bind));
                }
                for (i, a) in arms.iter().enumerate() {
                    let (body, arm_of) = (self.body, &mut self.arm_of);
                    let mut bind = |q, _: &_| arm_of.extend(body.pat_locals.get(&q).map(|&l| (l, (e, i as u32))));
                    crate::pat::each_bind(ast, a.pat, true, &mut bind);
                }
                self.mark_positions(e, at, g);
            }
            _ => self.mark_positions(e, at, g),
        }
    }

    // Flatten a name and the projections of the initializer and pattern once.
    fn alias(&mut self, l: &FlowLet, s: ClockStage, cut: bool) -> bool {
        let Some(x) = self.choose.of_name(l.init) else { return false };
        let Some(names) = self.choose.a.names.get(&self.def) else { return false };
        let Some(mut path) = crate::modes::fields_of(self.ast, names, l.init) else { return false };
        let Target::Local(v) = self.body.targets[&x] else { return false };
        let mut root = if let Some((root, prefix)) = self.out.aliases.get(&v) {
            path.splice(..0, prefix.iter().cloned());
            *root
        } else {
            x
        };
        // SPEC-GAP(S-1644): C1 still covers constants evaluated where written.
        // Only extracting a par index (also clocked as constant) has no evaluation.
        if l.stage == Clock::Const {
            let mut before = l.span.start;
            let mut chain = Vec::new();
            loop {
                let Some(&Target::Local(id)) = self.body.targets.get(&root) else { return false };
                if names.bindings[id.0 as usize].kind == crate::names::body::BindingKind::ParVar {
                    break;
                }
                let Some(&k) = self.info.let_of_local().get(&id) else { return false };
                let prev = self.info.let_at(k);
                if prev.span.start >= before || prev.name.is_none() {
                    return false;
                }
                if let Some(&cached) = self.par_roots.get(&id) {
                    let Some(index) = cached else { return false };
                    root = index;
                    break;
                }
                // An early return leaves the whole chain marked as failed.
                self.par_roots.insert(id, None);
                chain.push(id);
                before = prev.span.start;
                root = prev.init;
            }
            self.par_roots.extend(chain.into_iter().map(|id| (id, Some(root))));
        }
        // A retained outer guard can move the root beyond its clock.
        // Mark the definition there and check availability at the actual use.
        let s = if cut { self.local_position(v).map_or(s, |p| p.at) } else { s };
        self.local_read(x, v, s);
        self.out.read_at.entry(v).or_default().insert(s);
        crate::modes::pattern_places(self.ast, self.body, l.pat, &mut path, &mut |id, steps, _| {
            if let Some(id) = id {
                self.out.aliases.insert(id, (root, steps.to_vec()));
            }
        });
        true
    }

    fn source(&self, e: ExprId) -> Option<ExprId> {
        let x = self.choose.of_name(e)?;
        let Target::Local(v) = self.body.targets[&x] else { return None };
        Some(self.out.aliases.get(&v).map_or(x, |a| a.0))
    }

    fn local_position(&self, id: LocalId) -> Option<&Position> {
        let &k = self.info.let_of_local().get(&id)?;
        position(&self.out.positions, self.info.let_at(k).init)
    }

    // Compare each edge once at the actual read, after mark_arg has
    // restricted the guard path. No walk back through chains of aliases.
    fn local_read(&mut self, e: ExprId, id: LocalId, at: ClockStage) {
        let Some(&k) = self.info.let_of_local().get(&id) else { return };
        if self.saving.is_some() {
            self.local_reads.insert(e);
            return;
        }
        let Some(scope) = position(&self.out.positions, self.info.let_at(k).init) else { return };
        let outside = |p: &Position| p.root != self.consumer || !self.pars.starts_with(&p.pars);
        let unavailable = |p: &Position| outside(p) || p.at > at || !self.path.starts_with(&p.path);
        let source = if !outside(scope)
            && matches!(self.info.let_at(k).stage, Clock::Const | Clock::Init | Clock::Param)
            && let Some(&(root, _)) = self.out.aliases.get(&id)
            && let Target::Local(v) = self.body.targets[&root]
        {
            self.local_position(v)
        } else {
            Some(scope)
        };
        if let Some(p) = source.filter(|p| unavailable(p)) {
            let arg = self.args.last().map(|a| self.part_args[&a.expr]);
            let cause = match arg {
                Some(a) if !outside(p) && p.cut(a) => Reason::OutOfScope.argument(self.ast, a),
                _ => Reason::OutOfScope.at(self.ast.expr(e).span),
            };
            self.out.blocked.entry(self.consumer).or_insert(cause);
        }
        self.local_reads.insert(e);
    }

    fn mark_positions(&mut self, e: ExprId, at: ClockStage, g: Cond) {
        let (depth, start, mut inner) = (self.conds.len(), self.path.len(), g);
        for s in branching::steps(self.ast, e) {
            if s.fresh {
                self.path.truncate(start);
            }
            if s.cond {
                inner = self.enter(s.x, at, inner, s.to);
            } else {
                self.path.extend(s.to.map(|t| (t, s.x)));
                self.mark(s.x, at, inner);
                self.path.truncate(self.path.len() - usize::from(s.to.is_some()));
            }
            self.path.extend(s.keep.map(|t| (t, s.x)));
        }
        self.conds.truncate(depth);
        self.path.truncate(start);
    }

    /// [`Choose::place`], but a field read of a binding with a value only
    /// where its arm is taken is [`Place::Arm`], whatever the conditions
    /// on the path (§11.3, S-1247).
    fn place(&mut self, e: ExprId, at: ClockStage, g: Cond) -> Place {
        let mut place = self.choose.place(e, at, g);
        if place == Place::Here
            && !self.out.aliases.is_empty()
            && let Some(Target::Local(v)) = self.body.targets.get(&e)
            && self.out.aliases.get(v).is_some_and(|a| !a.1.is_empty())
            && let Some(s) = self.info.clocks.own_stage(*v).filter(|&s| s.stored_slower_than(at))
        {
            place = Place::Field(s);
        }
        match place {
            Place::Here if self.initializers.contains(&e) => Place::Const,
            Place::Field(s) => {
                let Some(x) = self.source(e) else { return place };
                if self.in_arm(x) {
                    return Place::Arm(s);
                }
                // A computed inner root is bound only inside its own choices.
                if let Some(Target::Local(v)) = self.body.targets.get(&x)
                    && let Some(&k) = self.info.let_of_local().get(v)
                    && let Some(p) = position(&self.out.positions, self.info.let_at(k).init)
                    && !p.path.is_empty()
                {
                    if !g.admits(s) && !matches!(s, ClockStage::Event(src) if self.event_start(src) == self.path.len())
                    {
                        self.out.blocked.entry(self.consumer).or_insert(Reason::GuardedField.at(self.ast.expr(e).span));
                    }
                    return Place::Hoist(s);
                }
                place
            }
            place => place,
        }
    }

    // Keep the joined condition on the entry, but close its initializer
    // over just the tests and patterns decidable without runtime inputs.
    // The one step made here and not by `branching::steps`: a runtime
    // scrutinee's arm stands as the test of its constant guard.
    fn constant_step(&self, step: FlowStep, at: ClockStage) -> Option<FlowStep> {
        let constant = |e| self.choose.cond_stage(e, at).compile_time();
        match step {
            FlowStep::Test { cond, .. } => constant(cond).then_some(step),
            FlowStep::Arm { head, index, guard } => {
                let ExprKind::Match { scrutinee, arms, .. } = &self.ast.expr(head).kind else { unreachable!() };
                if constant(*scrutinee) {
                    return Some(step);
                }
                // A runtime subject cannot bind a constant. Its arm may
                // still have a constant guard independent of the pattern.
                let cond = arms[index].guard?;
                (!guard && constant(cond)).then_some(FlowStep::Test { cond, take: true })
            }
        }
    }

    /// The arms of the field read `e` of a binding of an arm (`Hoist::arms`),
    /// from its root up the scrutinees while they are such reads, the
    /// outermost first; each scrutinee read at `s`, the stage of its field,
    /// under no condition (its patterns alone guard it).
    fn chain(&mut self, e: ExprId, s: ClockStage) -> Vec<(ExprId, u32)> {
        let (mut arms, mut root) = (Vec::new(), self.source(e));
        while let Some(x) = root.filter(|&x| self.in_arm(x))
            && let Some(Target::Local(b)) = self.body.targets.get(&x)
            && let Some(&(m, i)) = self.arm_of.get(b)
            && let ExprKind::Match { scrutinee, .. } = &self.ast.expr(m).kind
        {
            arms.push((m, i));
            let conds = std::mem::take(&mut self.conds);
            let path = std::mem::take(&mut self.path);
            let blocked = self.out.blocked.contains_key(&self.consumer);
            self.mark(*scrutinee, s, Cond::None);
            // This read lost its path for the arm field, not for an argument.
            if !blocked
                && let Some(c) = self.out.blocked.get_mut(&self.consumer)
                && c.reason == Reason::OutOfScope
            {
                *c = Reason::ArmReread.at(self.ast.expr(*scrutinee).span);
            }
            self.path = path;
            self.conds = conds;
            root = self.source(*scrutinee);
        }
        arms.reverse();
        arms
    }

    /// Whether the name `x` is bound by a match arm.
    fn in_arm(&self, x: ExprId) -> bool {
        let Some(&Target::Local(b)) = self.body.targets.get(&x) else { return false };
        self.body.locals[b.0 as usize].kind == LocalKind::MatchBind
    }

    /// Whether `e` reads a `^name`, or a binding one chooses, where it is
    /// evaluated (§11.2): not in the first argument of a delay in it, read
    /// at the end of its stage.
    fn back(&self, e: ExprId) -> bool {
        let mut todo = vec![e];
        while let Some(x) = todo.pop() {
            let local = match self.body.targets.get(&x) {
                Some(Target::Local(id)) => self.past.contains(id),
                _ => false,
            };
            if local || matches!(self.ast.expr(x).kind, ExprKind::Feedback(_)) {
                return true;
            }
            todo.extend(self.ast.value_exprs(x).into_iter().filter(|y| !self.firsts.contains(y)));
        }
        false
    }

    /// The part `e` evaluated at its stage, of the end of it
    /// ([`FlowInfo::late`]) if it ([`FlowInfo::back`]) or a condition on its
    /// path reads a `^name` or a binding one chooses.
    fn mark_late(&mut self, e: ExprId) {
        let back = self.back(e);
        self.out.back.extend(back.then_some(e));
        if back || self.conds.iter().any(|c| self.back(c.expr)) {
            self.out.late.insert(e);
        }
    }

    /// The argument `x` read at `s` with its guards (§11.5): at `init`
    /// and `param`, under the conditions of the branches on its path from
    /// the outermost to the first whose choosing side is not decided by `s`
    /// ([`Guards`], that of the writes); at an event (a reset condition too),
    /// under all conditions, even those implied by the event (S-1571).
    /// Constant parts by [`Self::konst_cond`]; at a periodic tick under
    /// all enclosing conditions, even those the event skips (slower ticks, E0815).
    fn mark_arg(&mut self, x: ExprId, s: ClockStage, g: Cond, at: ClockStage) {
        let depth = match s {
            ClockStage::Tick(_) => return self.mark(x, s, g),
            ClockStage::Event(_) => self.path.len(),
            _ => Guards::of(&self.out.decided, self.ast, &self.path).reach(s),
        };
        // The conditions of a branch are entered before the step to it.
        let k = self.conds.iter().position(|c| c.depth >= depth).unwrap_or(self.conds.len());
        let inner = self.joined(k);
        #[cfg(test)]
        super::hoist::tests::marked_arg(s, inner);
        let (conds, path) = (self.conds.split_off(k), self.path.split_off(depth));
        self.part_args.insert(x, lets::Argument { at: s, reach: depth, expr: x });
        self.args.push(ArgumentPath { at, expr: x, kept: k, depth, conds, path });
        self.mark(x, s, inner);
        let ArgumentPath { conds, path, .. } = self.args.pop().unwrap();
        self.conds.extend(conds);
        self.path.extend(path);
    }

    fn event_start(&self, src: crate::clock::EventSrc) -> usize {
        Guards::at_event(self.info, self.ast, src, self.path.iter().copied()).unwrap_or(self.path.len())
    }

    /// The conditions of the branches that guard the work of `init`, `param`
    /// and the events of this part ([`Guards`], that of the writes),
    /// read at that stage, where the lowering reads them (R-686).
    fn read_guards(&mut self, node: &PlanNode) {
        let guards = Guards::of(&self.out.decided, self.ast, &self.path);
        #[cfg(test)]
        super::hoist::tests::marked(self.ast, node.expr, guards);
        for s in super::hoist::GUARDED.into_iter().filter(|&s| guards.top(s) == Some(true)) {
            self.read_conds(s, guards.reach(s));
        }
        for r in &node.args {
            if let Clock::Event(src) = r.at {
                self.read_range(ClockStage::Event(src), self.event_start(src), self.path.len());
            }
        }
    }

    /// The first `k` conditions on the path, joined.
    fn joined(&self, k: usize) -> Cond {
        self.conds[..k].iter().fold(Cond::None, |acc, c| acc.join(c.own))
    }

    /// The conditions a constant part under `g` is evaluated under: in an
    /// argument of [`Self::mark_arg`] under no condition in it but of
    /// constants, those of constants alone (§11.5: the argument is not of a
    /// conditional position of the branches around), else `g`. One marked
    /// outside the argument (a condition of a branch read again) has fewer
    /// conditions on its path than the argument.
    fn konst_cond(&self, g: Cond) -> Cond {
        let Some(base) = self.args.last().map(|a| a.kept).filter(|&b| b <= self.conds.len()) else { return g };
        if !self.conds[base..].iter().all(|c| c.own == Cond::Const) {
            return g;
        }
        if self.conds.iter().any(|c| c.own == Cond::Const) { Cond::Const } else { Cond::None }
    }

    /// The condition `c` read at `at` under `g`, entered: the conditions
    /// under it, of the stage it is decided at ([`Choose::cond_stage`]).
    fn enter(&mut self, c: ExprId, at: ClockStage, g: Cond, guard: Option<FlowStep>) -> Cond {
        let stage = self.choose.cond_stage(c, at);
        // Of the stage it is first read at (the walk of its root), once (D-15).
        let own = *self.out.decided.entry(c).or_insert(stage);
        let condition = Condition { expr: c, outer: g, depth: self.path.len(), guard, own };
        self.mark_condition(condition, at);
        self.conds.push(condition);
        g.join(stage)
    }

    /// The conditions on the path entered before the step `upto`, read at `s`
    /// (once each) by the guards of a guarded part there: each under the
    /// conditions before it.
    fn read_conds(&mut self, s: ClockStage, upto: usize) {
        self.read_range(s, 0, upto);
    }

    fn read_range(&mut self, s: ClockStage, from: usize, upto: usize) {
        for k in 0..self.conds.len() {
            let c = self.conds[k];
            if (from..upto).contains(&c.depth) && self.cond_read.insert((c.expr, s)) {
                let rest = self.conds.split_off(k);
                let path = self.path.split_off(c.depth);
                self.mark_condition(c, s);
                self.path.extend(path);
                self.conds.extend(rest);
            }
        }
    }

    /// A guard belongs to its own arm, before the test of the guard.
    fn mark_condition(&mut self, c: Condition, at: ClockStage) {
        self.path.extend(c.guard.map(|t| (t, c.expr)));
        self.mark(c.expr, at, c.outer);
        self.path.truncate(c.depth);
    }

    /// An event implies the arm around its maker, but a read of
    /// its binding still needs the match at this stage (§11.5).
    fn read_event_arm(&mut self, b: LocalId, s: ClockStage) {
        if let ClockStage::Event(src) = s
            && let Some(&(head, index)) = self.arm_of.get(&b)
            && let Some(depth) = self.path[..self.event_start(src)]
                .iter()
                .position(|&(step, _)| step == FlowStep::Arm { head, index: index as usize, guard: false })
            && self.out.event_arms.insert((self.path[depth].1, s))
        {
            self.read_range(s, depth, depth + 1);
        }
    }

    /// The part `e` of the tick `s` that `place` refused, at it: E0815 of
    /// [`Place::Refuse`] (S-1158 (c)); E0200 of [`Place::NotCopy`] (S-1195).
    fn refuse(&mut self, e: ExprId, s: ClockStage, why: Why) {
        let span = self.ast.expr(e).span;
        let d = match why {
            Why::NotCopy => Feature::NonCopyTickParts.diagnostic(Stage::Flow, span, &[&s.shown(span)]),
            Why::Cond(c) => {
                // S-1565: before the first guard of this event, the branch
                // contains its maker. Moving it out changes when it runs.
                let made = matches!(s, ClockStage::Event(src) if self.event_start(src) > 0);
                let names = !made && self.names_alone(e);
                let fix = if made {
                    ""
                } else if names {
                    "; bind it with a `let` before the condition to compute it at each tick, or write `at` on the names it reads to compute it where it is reached"
                } else {
                    "; bind it with a `let` before the condition to compute it at each tick"
                };
                let msg = format!(
                    "this value of the clock `{}` is computed at its ticks, and a condition decided at `{}` selects this place{fix} (§11.3)",
                    s.shown(span),
                    c.shown(span)
                );
                let d = Diagnostic::new(Stage::Flow, Code::E0815, span, msg);
                if made {
                    d.with_rule("wrap the call that produces the event and the computation in one flow and call it here to keep the same value (§11.5)")
                } else if self.branch_arg && names && self.liftable(e) {
                    d.with_rule(TWO_FIXES)
                } else {
                    d
                }
            }
        };
        self.conditional_error(e, d.with_found(span.text_in(self.text)));
    }

    /// Whether the values of a tick `e` reads are of names alone, which `at`
    /// on them keeps in a branch (R-681): of no output of a call (an instance,
    /// a delay, `sample_tick()`) and no `at`.
    fn names_alone(&self, e: ExprId) -> bool {
        let mut todo = vec![e];
        let mut name = false;
        while let Some(x) = todo.pop() {
            if self.choose.of_name(x).is_some() {
                name = true;
                continue;
            }
            let at = matches!(self.ast.expr(x).kind, ExprKind::At { .. });
            if at || self.choose.nodes.contains_key(&x) || self.choose.sample_tick.contains(&x) {
                return false;
            }
            todo.extend(self.ast.value_exprs(x));
        }
        name
    }

    /// Whether `e` reads nothing a `let` before its statement does not see
    /// (§11.5: the candidate that lifts a thing with state, [`lift::reads_seen`]).
    fn liftable(&self, e: ExprId) -> bool {
        let a = self.choose.a;
        let Some(names) = a.names.get(&self.def) else { return false };
        let b = super::lift::Body { a, def: self.def, ast: self.ast, text: self.text, names };
        super::lift::reads_seen(&b, e, None).is_ok()
    }

    /// The E0816 at `e` of a value of the tick `s` a faster stage reads from
    /// its field, which starts at `T.default()` (§11.3, S-1186 #14), of a
    /// type that does not satisfy `Default`.
    /// An event needs the initial value at the read, before replacing an
    /// inner alias with the name that supplies its field.
    fn no_default(&mut self, (read, e): (ExprId, ExprId), s: ClockStage, field: SlowField) {
        if matches!(s, ClockStage::Event(_)) {
            self.out.initial.push(read);
            if self.info.initial.first_default.is_some() {
                return;
            }
        }
        let Some(&ty) = self.body.expr_types.get(&e) else { return };
        let span = self.ast.expr(e).span;
        if let Some(d) = crate::signal::slow_field_default(self.choose.a, ty, span, &s.shown(span), field) {
            self.conditional_error(e, d.with_found(span.text_in(self.text)));
        }
    }

    /// The reads of the parts of the constant expression `e` at `s`.
    fn konst_parts(&mut self, e: ExprId, s: ClockStage, g: Cond) {
        let k = std::mem::replace(&mut self.konst, true);
        self.mark_value(e, s, g, None);
        self.konst = k;
    }

    /// A non-`rt` call with a value at `init` ([`FlowInfo::non_rt`]) cannot
    /// be hoisted there if a later condition selects it (R-17, S-1157).
    /// A result that is not Copy already gives E0805 or E0810 (S-1160).
    fn non_rt_here(&mut self, e: ExprId, callee: ExprId, at: ClockStage, g: Cond) {
        if at <= ClockStage::Init || g <= Cond::Init || !self.non_rt.contains(&e) || !self.choose.copy(e) {
            return;
        }
        let span = self.ast.expr(e).span;
        let found = span.text_in(self.text).to_string();
        let name = self.ast.expr(callee).span.text_in(self.text);
        let msg = format!(
            "`{name}` is not `rt`, and a condition decided after `init` selects this place, so it cannot be computed at `init`; bind it with a `let` before the condition (§11.3, §11.5)"
        );
        let mut d = Diagnostic::new(Stage::Flow, Code::E0815, span, msg);
        if let Some(why) = self.info.clocks.returned.get(&e) {
            d = d.with_rule(format!(
                "compile-time evaluation reached the {why} limit, making this an expression of `init` (§11.3)"
            ));
        }
        self.conditional_error(e, d.with_found(found));
    }

    fn conditional_error(&mut self, e: ExprId, d: Diagnostic) {
        if matches!(d.code, Code::E0815 | Code::E0816)
            && let Some(k) = self.info.uses.initializer(e)
        {
            self.conditional.push((k, d));
        } else {
            Diagnostic::keep_first(&mut self.out.diag, d, self.ast.bare());
        }
    }

    // S-1513 K2. A part reads its arguments and choices where written.
    // Follow each operand once, including reads in discarded statements
    // of the argument. A nested delay reads its stored value separately.
    fn check_saved_parts(&mut self) {
        let mut todo: Vec<_> = self.early.iter().copied().collect();
        while let Some(e) = todo.pop() {
            if let Some(Target::Local(id)) = self.body.targets.get(&e)
                && let Some(&k) = self.info.let_of_local().get(id)
            {
                let init = self.info.let_at(k).init;
                if let Some(p) = position(&self.out.positions, init)
                    && p.saving.is_some()
                {
                    if p.runs() {
                        self.out.statements.entry(init).or_insert(Reason::SavedPart);
                    }
                    if self.early.insert(init) {
                        todo.push(init);
                    }
                }
            }
            todo.extend(
                self.ast.work_exprs(e).into_iter().filter(|x| !self.firsts.contains(x) && self.early.insert(*x)),
            );
        }
    }

    fn check_conditional(&mut self) {
        self.check_saved_parts();
        // Direct bindings are still in scope. Other stages already read
        // fields. A forward alias or constant has no local to save.
        for (mut id, at) in std::mem::take(&mut self.out.saved) {
            if matches!(self.info.clocks.own_stage(id), Some(ClockStage::SAMPLE | ClockStage::Init | ClockStage::Param))
                && let Some((root, _)) = self.out.aliases.get(&id)
                && let Target::Local(v) = self.body.targets[root]
            {
                id = v;
            }
            let Some(&k) = self.info.let_of_local().get(&id) else { continue };
            let Some(p) = position(&self.out.positions, self.info.let_at(k).init) else { continue };
            if matches!(p.place, Place::Alias | Place::Const) {
                Reason::Feedback.at(self.info.let_at(k).span).keep_first(&mut self.out.blocked, p.root);
            } else if p.at == at {
                self.out.saved.insert((id, at));
            }
        }
        let uses = self.info.uses.terminals(self.ast, self.info, &self.part_args, &self.local_reads);
        for (k, end) in uses.iter().enumerate() {
            let init = self.info.let_at(k).init;
            let scope = position(&self.out.positions, init);
            // S-1513. A chain ending only in discards must run at or
            // before the stage of the unit making the value.
            if !end.value
                && self.out.later.is_none()
                && let Some(p) = scope.filter(|p| p.runs())
                && self.units[&init].1.is_none_or(|s| !by(p.at, s))
            {
                self.out.later = Some(self.info.let_at(k).span);
            }
            // The prefix ends at the argument's entry. Choices made inside
            // that same argument already belong to its evaluation.
            let cut = end.part.filter(|&arg| {
                scope.is_some_and(|p| p.cut(arg))
                    && !(arg.at <= ClockStage::Param
                        && self.info.let_at(k).locals.iter().any(|v| self.out.aliases.contains_key(v)))
            });
            let reason = if let Some(arg) = cut {
                Reason::TwoEvaluations.argument(self.ast, arg)
            } else if end.unplaced {
                Reason::UnmarkedRead.at(self.info.let_at(k).span)
            } else {
                continue;
            };
            self.out.blocked.entry(self.info.work_root(k)).or_insert(reason);
        }
        for (k, mut d) in self.conditional.drain(..) {
            // SPEC-GAP(S-1633): report the first ordinary read through inner lets.
            d.span = match uses[k] {
                // A part alone needs no field, but a conditional computation
                // still has to be legal at the argument's stage (§11.5).
                lets::Terminal { part: Some(_), ordinary: None, .. } => {
                    let init = self.info.let_at(k).init;
                    if d.code == Code::E0816
                        || position(&self.out.positions, init).is_none()
                        || self.out.statements.contains_key(&init)
                        || self.out.blocked.contains_key(&self.info.work_root(k))
                    {
                        continue;
                    }
                    d.span
                }
                _ if d.code == Code::E0816 || self.info.clocks.returned.contains_key(&self.info.let_at(k).init) => {
                    d.span
                }
                lets::Terminal { ordinary: Some(span), .. } => span,
                _ => self.ast.expr(self.info.let_at(k).init).span,
            };
            let found = d.span.text_in(self.text);
            Diagnostic::keep_first(&mut self.out.diag, d.with_found(found), self.ast.bare());
        }
    }
}
