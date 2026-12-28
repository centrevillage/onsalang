//! Flow body checking (T3-1; spec §11.2–§11.5, §4.7 last bullet). A flow body
//! is checked with the function-body inference of `body.rs` in "flow mode",
//! then the walk of the clocks ([`clocks`]) gives every expression a clock
//! of [`crate::clock`], checks the flow rules, and collects the state nodes
//! for lowering (T3-5).
//!
//! # Output tables (`Analysis::plan(FlowId)`)
//!
//! - `body: BodyInfo` — the typed body: `expr_types` (resolved), `locals`
//!   (inputs are `LocalKind::Param(Borrow)` locals in input order, `let`
//!   bindings are `LocalKind::Let`, `par` variables `LocalKind::Let`, match
//!   bindings `MatchBind`), `targets`, `pat_locals`, `instances` (generic
//!   instantiations used by the body, for monomorphization). Flow-instance
//!   calls (`saw~(f0)`), the delays `prev~` / `delay~` / `vdelay~` and
//!   `sample_rate()` have no `Target`; use `node_of` / `sample_rate_calls`.
//!   A feedback reference `^y` has the `Target::Local` of `y`.
//! - `clocks: ClockInfo` — `exprs`, the clock of every expression (§11.3),
//!   and `locals`, the clock of every local (inputs: the body's view of the
//!   declared one, [`FlowInput::body_clock`]; `let`s: the clock of the `let`; `par`
//!   variables: `Init`; match bindings: the clock of the scrutinee).
//! - `inputs: Vec<LocalId>` — locals of the inputs, in signature order.
//! - `lets: Vec<FlowLet>` — the top-level `let`s in source order. `state`
//!   is set when a local of the `let` is read at a stage that is not its own
//!   (an `Init` `let` read at `Param` / `sample`, a `Param` `let` read at
//!   `sample`; S-05, [`FlowInfo::stored`]): those become state fields.
//!   `let`s of `Clock::Const` are never state (they can be inlined).
//! - `nodes: Vec<PlanNode>` — the plan of the stateful nodes (R-91 (1),
//!   [`plan`]), flat and indexed by [`NodeId`]: the delays, the instance
//!   calls and the `par`s, each with its [`Owner`] (a `let`, the output or
//!   a `par`, by the tree of the body), its clock, the clocks its arguments
//!   are read at ([`ArgRead`]), the place of its fields, and its §11.6 names ([`plan`]'s `names`): the
//!   `let` name when the node is the whole initializer of a `let` of one
//!   name (`let y1 = prev~(^y)`, `let src = saw~(f0)`), otherwise
//!   `prev_0`, `delay_0`, `vdelay_0`, `<callee>_0`, `par_0`, numbered per
//!   kind in the `let`, the output or the `par` that holds it in the order
//!   of the text (the outer call first), and its path after the scope of
//!   that part (`a.prev_0`, `_out.lp_0`, `m.par_0.lp_0`). [`FlowInfo::roots`] gives the nodes
//!   of an owner (of a `par`, its `children`), [`FlowInfo::top`] those of
//!   the `let`s and the output. Empty when the flow is not `complete`.
//!   The walk of the table of the entries of the stages ([`plan`]'s
//!   `entries`, after every body) gives each instance its `entries` and
//!   `read` (its work in each stage of the flow: the runs of the stages of
//!   its callee, the rings it gathers and the arrays it deals at the
//!   `bounds` of its chain, and where the flow reads it; [`plan`]'s `steps`,
//!   S-1088, S-1207), each flow its `stages` (its slow ticks and those of
//!   its callees) and `time` (the words of the time each stage takes);
//!   `out_stage` is the stage that makes the output.
//! - `node_of` — a call or `par` expression → its node; `modifiers` — a
//!   modifier of a chain of a node (`.down~(4)` of `lp~(x).down~(4)`) → its receiver.
//! - `edges: Vec<Edge>` — who reads what, recorded with the nodes: a local
//!   or a node ([`Vertex`]) read by the innermost node, `let` or output
//!   around the read, `lookback` in the first argument of a delay (§11.4).
//! - `hoists: Vec<Hoist>` — the slow subexpressions read at a faster stage,
//!   evaluated at the stage of their clock into hidden fields (§11.3,
//!   [`hoist`]): chosen by the marking, which reads their parts at their
//!   stage, so `read_at` comes of the choice. [`FlowInfo::hoist_of`] gives
//!   the one of an expression. One in a conditional position whose
//!   conditions are decided at `init` or `param` is `guarded` (S-1157):
//!   the conditions on its path are read at its stage too.
//! - `konsts` — constants in source order. Under a condition, `checks`
//!   gives the stage checking for panic ([`FlowInfo::check_of`], S-888 (c′)).
//! - `fields: Vec<Field>` — the fields of the `State` in the order of §12.4
//!   (S-05, S-06, [`plan`]): `_sample_rate`, `_tick` (the counter of the
//!   phase, §11.9) and `_tick_hi` (the upper word of the time, §11.4) when
//!   kept, the inputs and the locals of the `let`s [`FlowInfo::stored`]
//!   keeps, the fields of the nodes of each `let` and of the output (of an
//!   instance, its rings and arrays after its own, S-1208), the hoisted
//!   fields, `_poisoned`, `_initialized`; a
//!   `par` with state has the fields of its replica. The lowering reads their places by what they
//!   hold ([`FlowInfo::field_at`]) and gives them their Core types.
//! - `sample_rate_at: Option<ClockStage>` — the latest stage at which
//!   `sample_rate()` is read (`None`: never; `Init`: no state field needed;
//!   `Param` / `Tick`: store it, S-05). `sample_rate_calls` lists the calls.
//! - `eval_at`, `time_at`, `work`, `late`, `back` — of the same walk: the
//!   stages it evaluates a part of the body at (the `stages` come of them),
//!   those of `sample_tick()` (the `time` comes of them), and the `let`s that
//!   hold work of a stage ([`FlowInfo::work_in`]; `late`, what is of its end,
//!   and `back`, by a `^name` of its own).
//! - `events`, `emit`, `burst`, `out_per_frame` — the event clocks (§11.11, [`plan`]'s `events`): their
//!   sources, the stage that ticks each, the one that gives the output out and the
//!   most events a run of it gives, and the coefficient of the output capacity (§14.2).
//! - `read_at: HashMap<LocalId, BTreeSet<ClockStage>>` — the stages at which
//!   each local is read (inputs, `let`s, `par` variables, match bindings;
//!   S-05): each argument of a node at the stage of its clock
//!   ([`ArgRead::at`]: of an instance, the callee input's clock or specialized stage; the first
//!   argument and the `d` of a delay, the clock of the delay; an `init`,
//!   `Init`), and the parts of a hoisted subexpression at its stage.
//!   The state keeps an input or a `let` read at a stage not its own
//!   ([`FlowInfo::stored`]). Constant `let`s have no stage.
//!
//! The lowering asks the plan what the function of each stage reads
//! ([`plan`]'s `stage`): its `let`s ([`FlowInfo::lets_at`])
//! and what it reads from the state ([`FlowInfo::from_state`]), and finds
//! a field at its place ([`FlowInfo::field_at`]).
//! - `output: ExprId` — the output expression (clock ≤ `sample`, promoted).
//! - `complete` — `false` when checking stopped at a diagnostic (tables partial).
//!
//! The parts are in a module each: `check` (the flow mode of the checker),
//! `consts` (the constant expressions), `clocks` (the walk of the clocks and
//! the checks of the flow rules), `hoist` (hoisting), `loops` (the loops of
//! the `let`s), `nodes` (the record of the nodes), `plan` (the table of the
//! nodes) and `reads` (the state marking). The tables are here.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use onsa_diag::hash::{HashMap, HashSet};
use onsa_diag::unsupported::Feature;
use onsa_diag::{Code, Diagnostic, Edit, Fix, Span, Stage};
use onsa_syntax::ast::{Arg, CallKind, ExprId, ExprKind, Ident, PatId, PatKind, RangeEnd, RangeHead, StmtId, StmtKind};
use serde::{Deserialize, Serialize};

use crate::body::{BodyInfo, Checker, Frame, LocalId, R, Target};
use crate::clock::{Clock, ClockStage, Ratio};
use crate::def::{FlowDef, FlowInput};
use crate::ty::{FloatKind, IntKind, Ty, TyId};
use crate::{Analysis, DefId, Module, Package};

use crate::flow_names::Delay;
mod branching;
mod check;
mod clocks;
mod consts;
mod hoist;
mod lift;
mod loops;
mod never;
mod nodes;
mod plan;
mod reads;
mod special;
#[doc(hidden)]
pub use special::Specialization;
pub use special::{FlowBody, FlowId, Flows};
#[cfg(test)]
mod tests;

pub use branching::{Chain, Link, Pos, Positions, chain, positions};
pub use hoist::{Choosing, Cond, Hoist, HoistId, Written};
pub use never::{Folds, Never};
pub use plan::{
    CondRead, Edge, Entry, EventFrom, EventPlan, Feed, Field, FieldOf, Kept, NodeId, NodeShape, Op, Out, Owner, Part,
    PlanBound, PlanGuard, PlanKind, PlanModifier, PlanNode, Port, Read, To, VdelaySplit, Vertex,
};
pub use plan::{Counter, FieldInit, FieldTy, Signal, Words};

pub(crate) use clocks::finish_flow;
pub(crate) use special::walk_entries;

/// Whether the graph of let reads contains a cycle, including a self-read.
pub fn has_read_cycle(deps: &[Vec<usize>]) -> bool {
    loops::components(deps).iter().any(|c| c.looped)
}
pub use special::{INSTANCE_LIMIT, instance_limit_diagnostic};

/// The places of `@mem` (§12.4). Only a flow needs the call of the initializer.
pub(crate) enum MemSite {
    Const,
    OutsideFlow,
    FlowLet { delay_line: bool },
}

impl MemSite {
    pub(crate) fn error(self, attr: &onsa_syntax::ast::Attr, text: &str) -> Option<Diagnostic> {
        use onsa_syntax::ast::AttrArg;
        use onsa_syntax::attrs::{BULK, HOT, MEM};

        let (stage, allowed) = match self {
            Self::Const => (Stage::Names, Some(HOT)),
            Self::OutsideFlow => (Stage::Names, None),
            Self::FlowLet { delay_line } => (Stage::Flow, delay_line.then_some(BULK)),
        };
        if allowed.is_some_and(|v| attr.is(MEM, v)) {
            return None;
        }
        let message = match allowed {
            Some(v) => format!("the storage here can only be `@mem({v})` (§12.4)"),
            None => {
                "`@mem` on a `let` requires a call of `delay~` or `vdelay~` as its whole value in a flow (§12.4)".into()
            }
        };
        let mut d = Diagnostic::new(stage, Code::E0818, attr.span, message).with_found(attr.span.text_in(text));
        // S-1378: a name out of the list has the value of its place as a candidate.
        if let Some(v) = allowed
            && let [AttrArg::Path(p)] = attr.args.as_slice()
            && let [name] = p.segments.as_slice()
            && !matches!(name.name.as_str(), BULK | HOT)
        {
            d = d.with_fix(Fix::replace(format!("write `@mem({v})`"), name.span, v));
        }
        Some(d)
    }
}

/// One step to a computed part, outermost first. A match arm stands
/// for the preceding arms as well. A body of match~ needs its bindings
/// but is unconditional (§11.5).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum FlowStep {
    Test { cond: ExprId, take: bool },
    Arm { head: ExprId, index: usize, guard: bool },
}

/// One constant initializer or computed part (§11.3), in source order.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[cfg_attr(test, derive(PartialEq))]
pub struct FlowConst {
    pub expr: ExprId,
    /// All conditions, including runtime ones. The path keeps only the
    /// steps needed by the initializer.
    pub cond: Cond,
    pub path: Vec<FlowStep>,
    /// Index in `FlowInfo::lets` for an initializer.
    pub binding: Option<usize>,
    /// One shared choice after its scrutinee (`expr`): the `match~`, how
    /// many arms to test and the bindings read by constant expressions.
    pub choice: Option<(ExprId, usize, BTreeSet<LocalId>)>,
}

impl FlowStep {
    /// A match~ body gets bindings from its choice, without testing any arm.
    fn unconditional(self, ast: &onsa_syntax::ast::Ast) -> bool {
        matches!(self, Self::Arm { head, guard: false, .. }
            if matches!(ast.expr(head).kind, ExprKind::Match { tilde: Some(_), .. }))
    }
}

impl FlowConst {
    /// Keep the original depth for the shared arm prefixes.
    pub fn conditions(&self, ast: &onsa_syntax::ast::Ast) -> impl Iterator<Item = (usize, FlowStep)> {
        self.path.iter().copied().enumerate().filter(|(_, step)| !step.unconditional(ast))
    }
}

impl Cond {
    /// Whether all the conditions are decided at compile time (§11.3).
    pub fn compile_time(self) -> bool {
        matches!(self, Cond::None | Cond::Const)
    }
}

/// A top-level `let` of a flow body.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[cfg_attr(test, derive(PartialEq))]
pub struct FlowLet {
    pub pat: PatId,
    /// Locals bound by the pattern (one for `let y = ...`).
    pub locals: Vec<LocalId>,
    /// `Some` when the pattern is a single name.
    pub name: Option<String>,
    /// Type of the initializer (resolved).
    pub ty: TyId,
    pub clock: Clock,
    /// The stage it is evaluated at, as a clock (§11.3, S-1196): its clock,
    /// but of a tickless value alone, theirs (`let m = p at
    /// (sample / 4)`, `p` at `param`, is of `param`).
    pub stage: Clock,
    pub init: ExprId,
    pub span: Span,
    /// A local of it is read at a stage that is not its own: its locals
    /// become state fields ([`FlowInfo::stored`], S-05).
    pub state: bool,
}

impl FlowLet {
    /// The `let` binds no name (`let _ = e`, `let Pair { l: _, r: _ } = e`):
    /// a root of what is reached (§5.1, S-727), and the scope `_<m>` of its
    /// nodes (§11.6). The one test of it ([`binds_none`]).
    pub fn binds_none(&self) -> bool {
        binds_none(&self.locals)
    }
}

/// A `let` of the locals `locals` binds no name ([`FlowLet::binds_none`]).
fn binds_none(locals: &[LocalId]) -> bool {
    locals.is_empty()
}

/// The `init` argument of `prev~` / `delay~` / `vdelay~` (§11.4), or the
/// value of an omitted one (`nodes::default_init`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[cfg_attr(test, derive(PartialEq))]
pub enum InitArg {
    /// A compile-time constant: no storage needed.
    Const(ExprId),
    /// An `Init`-rate expression: stored in the state as `<name>.init` (S-06).
    Init(ExprId),
    /// The omitted `init` of a value type that satisfies `Default`:
    /// `T.default()` (§11.4, S-29), a constant made at `init` and at `reset`
    /// with no storage. Core gives its value, the one place of it.
    Default,
}

/// The clocks of the expressions and the locals of a flow body (§11.3).
/// The clocks of the nodes are in the plan ([`PlanNode`]).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[cfg_attr(test, derive(PartialEq))]
pub struct ClockInfo {
    pub exprs: Arc<HashMap<ExprId, Clock>>,
    pub locals: Arc<HashMap<LocalId, Clock>>,
    /// The stages of the expressions and the locals that differ from their
    /// clocks ([`ClockInfo::stage`]).
    pub stages: HashMap<ExprId, Clock>,
    pub local_stages: HashMap<LocalId, Clock>,
}

impl ClockInfo {
    /// A guard is Bool (Copy). Its clock includes an explicit `at`.
    pub fn constant_guard(&self, g: ExprId) -> bool {
        self.exprs.get(&g) == Some(&Clock::Const)
    }

    /// The stage `e` is evaluated at, as a clock (§11.3, S-1196): of an
    /// expression decided by tickless values alone, theirs,
    /// whatever clock an `at` gives it (`(n at sample) / m`, `m` and `n` at
    /// `param`, is of `param`); of one that reads a tick, its clock. Made
    /// once by the walk (`clocks::stages`).
    pub fn stage(&self, e: ExprId) -> Option<Clock> {
        self.stages.get(&e).or(self.exprs.get(&e)).copied()
    }

    /// The stage of the local `l` ([`ClockInfo::stage`]): of a local of a
    /// `let`, that of the `let`; of a specialized input, its argument stage; else its clock.
    pub fn local_stage(&self, l: LocalId) -> Option<Clock> {
        self.local_stages.get(&l).or(self.locals.get(&l)).copied()
    }

    /// The stage of the local `l` ([`ClockInfo::local_stage`]); `None` of
    /// a constant or a local the walk gave no clock. The one place of the
    /// stage of a local ([`FlowInfo::own_stage`]).
    pub fn own_stage(&self, l: LocalId) -> Option<ClockStage> {
        self.local_stage(l).and_then(Clock::stage)
    }
}

/// The clock of a delay or an instance call the walk of the clocks gives,
/// the clocks its arguments are read at, and of the head of a chain the
/// stage the condition of each `.reset_if~` resets at by its place in the
/// chain ([`PlanModifier::reset`], the one writer of it).
#[derive(Debug, Clone)]
pub(super) struct NodeClock {
    pub(super) clock: Clock,
    pub(super) args: Vec<ArgRead>,
    pub(super) resets: Vec<(u32, ClockStage)>,
    pub(super) ports: Vec<(u32, crate::clock::Ratio)>,
}

/// An argument of a node and the clock of the place it is read at (§11.3,
/// §11.4): the first argument and the `d` of a delay at the clock of the
/// delay, an `init` at `init`, an argument of an instance at the clock of
/// its input or its specialized stage (then `stage` is `None`). Which reads are a tick later is of [`FlowInfo::edges`]
/// (RF-8 (C)).
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
#[cfg_attr(test, derive(PartialEq))]
pub struct ArgRead {
    pub expr: ExprId,
    pub at: Clock,
    /// The stage of the caller that reads it where that is not the stage of
    /// `at` (§11.10, S-1209): of an input of the head of a chain and of a
    /// condition a `.when~` moves to its W, or the distance of a variable
    /// delay split at init or param (§11.4). `at` stays the clock of the
    /// port, the root of `sample_tick()` (of a condition of it alone, W:
    /// S-1230) and the judgement of a burst.
    pub stage: Option<ClockStage>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct FlowInfo {
    pub(crate) decl: Arc<FlowBody>,
    pub clocks: ClockInfo,
    /// Nonconstant calls of non-`rt` functions at `init` (E0815).
    pub(crate) non_rt: HashSet<ExprId>,
    pub inputs: Vec<LocalId>,
    pub lets: Vec<FlowLet>,
    pub nodes: Vec<PlanNode>,
    pub node_of: HashMap<ExprId, NodeId>,
    /// The calls of the modifiers of a chain whose head is a node, each with
    /// its receiver (§11.9: the value of the chain is the output of its
    /// head), of `FlowCx`'s `node_exprs`: the Core lowers one as its receiver.
    pub modifiers: HashMap<ExprId, ExprId>,
    /// Who reads what (R-91 (1), RF-8 (C)): the edges of the reads of the
    /// body, each once, in the order of the text (a node before its
    /// arguments'); empty when the flow is not `complete`. `onsa graph` and
    /// the E0309 of a `let` not reached read them.
    pub edges: Arc<Vec<Edge>>,
    pub(crate) roots: plan::Roots,
    /// The hoisted subexpressions (§11.3), in the order of their fields
    /// ([`hoist`]'s `table`); [`FlowInfo::hoist_of`] finds the one of an
    /// expression.
    pub hoists: Vec<Hoist>,
    pub(crate) hoisted: HashMap<ExprId, HoistId>,
    /// The computed constant expressions in a conditional position that
    /// the stage of their conditions evaluates for their panic (S-888
    /// (c′), [`FlowInfo::check_of`]).
    pub(crate) checks: HashMap<ExprId, ClockStage>,
    /// Of each condition of a choice of the body (an `if`, a scrutinee, a
    /// guard, the left of `&&` / `||`), the stage it is decided at, of
    /// itself (§11.3, §11.5): of the stage it is first read at by the
    /// marking, which the arguments of the parts under it read too (D-15).
    pub(crate) decided: HashMap<ExprId, Cond>,
    /// Arm bodies an event would skip over but whose bindings it reads (§11.5).
    pub(crate) event_arms: HashSet<(ExprId, ClockStage)>,
    /// The constant `let`s and largest computed constant parts outside them.
    pub konsts: Vec<FlowConst>,
    /// Whether the branches around the parts are never taken (§11.5, [`never`]).
    pub folds: Folds,
    /// Of each expression, the stages of the guarded fields and the checks
    /// in it, by whether they are of `late` ([`FlowInfo::writes_under`]),
    /// the work of the parts in a branch counted; and the stages of that work
    /// alone ([`FlowInfo::part_under`]); and the innermost `par` around each
    /// expression in one ([`FlowInfo::par_around`]): made when first asked, by
    /// the lowering of a choice in the work of a stage alone.
    #[serde(skip)]
    pub(crate) writes: std::sync::OnceLock<hoist::Writes>,
    pub fields: Vec<Field>,
    /// The place of each field in the struct that holds it, made once with
    /// the fields ([`FlowInfo::field_at`]).
    pub(crate) places: HashMap<FieldOf, u32>,
    /// The `par`s whose replica holds a field that starts at `T.default()`,
    /// in a replica inside it too, made once with the fields
    /// ([`FlowInfo::starts_default_in`]).
    pub(crate) default_pars: HashSet<NodeId>,
    /// The first port of the flow of a derived clock (§11.9,
    /// [`crate::def::FlowDef::derived_port`]): the Core makes no `process`,
    /// `process_inplace` and `render` of it. Using the flow at the outer
    /// boundary is E0810.
    pub derived_port: Option<Span>,
    pub sample_rate_at: Option<ClockStage>,
    pub sample_rate_calls: Vec<ExprId>,
    /// The calls of `sample_tick()` (§11.4), which the Core reads from the
    /// time its function takes ([`FlowInfo::time`]).
    pub sample_tick_calls: Vec<ExprId>,
    /// The stages the marking evaluates a part of the body at (S-05): of
    /// the `let`s, the output, the arguments of the nodes and the hoisted
    /// fields, the one record of the stages where an evaluation starts
    /// (`reads`, D-15).
    pub eval_at: BTreeSet<ClockStage>,
    /// The stages the marking evaluates a `sample_tick()` at (§11.4): those
    /// whose functions read the time ([`FlowInfo::time`]).
    pub time_at: BTreeSet<ClockStage>,
    /// The `let`s (by index, the output by `lets.len()`) that hold a hoisted
    /// field or a check of a stage, or a node with work of it (`plan`'s
    /// `entries`), with that stage ([`FlowInfo::work_in`]).
    pub(crate) work: HashSet<(u32, ClockStage)>,
    /// What is evaluated at the end of its stage and not where it is written
    /// (§11.3, S-1244), with what the delays store, since it reads a `^name`
    /// of a `let` below or a binding one chooses: the hoisted fields and the
    /// checks, the `init` of a delay, and the `match~` of such bindings, of
    /// which the choice alone is there (S-1245).
    pub late: HashSet<ExprId>,
    /// Of the hoisted fields and the checks of `late`, those that read a
    /// `^name` or a binding one chooses themselves, and not by the conditions
    /// on their path alone.
    pub(crate) back: HashSet<ExprId>,
    /// The ticks of the body slower than its `sample` (§11.9), slowest
    /// first: of its inputs, its output and those the marking evaluates at
    /// ([`FlowInfo::eval_at`]), and the slow stages its instances run the
    /// stages of their callees in ([`PlanNode::entries`], S-1088). The Core
    /// makes a function of each ([`FlowInfo::run_stage`]).
    pub stages: Vec<ClockStage>,
    /// The words of the time the function of each stage that reads it or
    /// runs a callee that does takes (§11.4, §12.4, S-1217, S-1211), made
    /// by the walk of the table ([`plan`]'s `entries`, [`FlowInfo::time_words`]).
    pub time: BTreeMap<ClockStage, Words>,
    /// The stage of the body that makes the output ([`FlowInfo::run_stage`]
    /// of [`crate::def::FlowDef::body_out_clock`], `sample` of one of no
    /// tick); none of a flow with no table.
    pub out_stage: Option<ClockStage>,
    pub read_at: HashMap<LocalId, BTreeSet<ClockStage>>,
    /// The stages each binding of an arm of `match~` is read at in a body,
    /// not its guard (S-1131): where it has a place, which its arm chosen
    /// there writes.
    pub bound_at: HashMap<LocalId, BTreeSet<ClockStage>>,
    /// The `match~`s of the body (§11.5, S-1131), whose arms the lowering
    /// chooses at each stage their bindings are read at (`bound_at`).
    pub tilde_matches: BTreeMap<ExprId, TildeMatch>,
    /// The bindings of a `match~` read in the first argument of a delay,
    /// which the end of `tick` reads (§11.4): of each replica of the `par`s
    /// around it.
    pub store_bindings: HashSet<LocalId>,
    pub output: Option<ExprId>,
    /// The event clocks of the body and the stage of each (§11.11), in the
    /// order of their sources ([`FlowInfo::event`]).
    pub events: Vec<EventPlan>,
    /// Of a flow with an event output, the stage of the body whose function
    /// gives the events out to the caller (§11.11): a tick, or the clock of an
    /// event input; none of another flow, and of events that come of a call
    /// of a callee with no table.
    pub emit: Option<ClockStage>,
    /// The most events one run of the function of [`FlowInfo::emit`] gives out
    /// (§11.9, §11.11), 1 but of an `.up~` on the way to it: that many
    /// `Option`s, of a tick alone (an event ticks a stage once).
    pub burst: u32,
    /// A of §14.2: product of the up ratios to the periodic event source, zero otherwise.
    pub out_per_frame: u32,
    /// The tables are not made: of calls that nothing outside them ticks, an
    /// E0815 (§11.11, S-1237; `plan`'s `events`). [`FlowInfo::planned`].
    pub(crate) unticked: bool,
    /// Of the parts in a branch of `if` / `match` whose chains this version
    /// lowers (§11.5, [`clocks::Walk::branch_line`]), the head and the span of
    /// the part, for the check of their callees in the walk of the tables.
    #[serde(skip)]
    pub(crate) branch_parts: Vec<(ExprId, Span)>,
    pub complete: bool,
}

/// A `match~` of a flow body (§11.5): the bindings of each arm in the order
/// of the text, and the part of the body it is in, of the `par`s around it
/// ([`FlowInfo::around`]).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TildeMatch {
    pub arms: Vec<Vec<LocalId>>,
    pub owner: Owner,
}

// ---------------------------------------------------------------- checker side

/// A `let` of the body, pre-declared before checking (so that `prev~(^y)`
/// can name a later `let`, §11.2).
#[derive(Debug, Clone)]
struct PendingLet {
    stmt: StmtId,
    pat: PatId,
    init: ExprId,
    locals: Vec<LocalId>,
    name: Option<String>,
    /// The value type written on the `let` (`let s: St = …`), lowered when
    /// the `let` is pre-declared: a `^s` above it has that type (§4.7).
    annotation: Option<TyId>,
    span: Span,
}

#[derive(Debug, Clone)]
enum NodeKind {
    /// A built-in delay and its length (`N` of `delay~`, `MAX` of `vdelay~`,
    /// 0 for `prev~`), `None` when the check does not compute it (held).
    Delay(Delay, Option<u32>),
    Instance(DefId),
}

#[derive(Debug, Clone)]
struct NodeCall {
    expr: ExprId,
    kind: NodeKind,
    args: Vec<ExprId>,
    /// The written `init` of a delay, if any.
    init_expr: Option<ExprId>,
    ty: TyId,
}

impl NodeCall {
    /// The parts of a delay (§11.4) the walk and the plan read: its first
    /// argument, the `d` of a `vdelay~` (its second) and the written `init`.
    /// The one place of them.
    fn delay_parts(&self) -> (ExprId, Option<ExprId>, Option<ExprId>) {
        let Some(&first) = self.args.get(Delay::SAVED) else {
            onsa_diag::internal::bug(None, "a delay with no argument")
        };
        let d = match self.kind {
            NodeKind::Delay(d, _) => d.d_index().and_then(|k| self.args.get(k)).copied(),
            NodeKind::Instance(_) => None,
        };
        (first, d, self.init_expr)
    }
}

/// Flow-mode state of the [`Checker`].
#[derive(Debug, Default)]
pub(crate) struct FlowCx {
    /// Block nesting: `let` is allowed at depth 1 only.
    pub(crate) depth: u32,
    inputs: Vec<LocalId>,
    pending: Vec<PendingLet>,
    let_of_local: HashMap<LocalId, usize>,
    calls: Vec<NodeCall>,
    /// `par` expression → (variable, its first value, the number of the
    /// instances, the end of its range), §11.5.
    pars: HashMap<ExprId, (LocalId, u32, u32, RangeEnd)>,
    sample_rate_calls: Vec<ExprId>,
    sample_tick_calls: Vec<ExprId>,
    /// The clock of each `e at k` (§11.3), the N of a derived clock
    /// evaluated: what the walk of the clocks reads.
    at_clocks: HashMap<ExprId, Clock>,
    output: Option<ExprId>,
    /// The first error of the flow stage the check of the types found
    /// (§18.1): held, not reported, while the types are checked on, since a
    /// type error anywhere in the body comes first (R-329). The walk of the
    /// clocks compares it with its own by position (R-495).
    held: Option<Diagnostic>,
    /// The number of the diagnostics before the body was checked: more after
    /// it, and the check of the types reported an error of the body.
    diags_before: usize,
    /// A constant expression read a constant whose unit failed (§18.1,
    /// R-499), or an instance of a flow whose heading a syntax error cut
    /// (S-59): no plan is made, with no diagnostic, and a clock may be in
    /// error with none.
    unread: bool,
    /// The chains of modifiers by their heads ([`ModifierChain`]).
    chains: HashMap<ExprId, ModifierChain>,
}

/// A chain of modifiers (§11.9) as the check of the types read it, by the
/// call of its head (`ModifierCall::head`): the one record of its rate and
/// its modifiers, which the walk, the marking and the plan read (D-15).
#[derive(Debug)]
pub(crate) struct ModifierChain {
    /// The sum of the ratios of its `.down~(N)` and `.up~(N)`, the frame its
    /// head runs in; none when an N is in error (§18.1: its rate is not
    /// known, so what reads it reports nothing).
    ratio: Option<Ratio>,
    /// The sum of the exponents of the N of its `.down~(N)` and `.up~(N)`,
    /// either way (§11.9, S-1089): counted once, here, and kept in the plan
    /// ([`NodeShape::size`]).
    size: u32,
    /// Its modifiers in the order they are written (the check reads the
    /// receiver first).
    mods: Vec<ChainModifier>,
}

/// A modifier of a [`ModifierChain`]: its call, its receiver, and what the
/// plan keeps of it.
#[derive(Debug)]
pub(crate) struct ChainModifier {
    call: ExprId,
    receiver: ExprId,
    plan: PlanModifier,
}

impl FlowCx {
    /// The unannotated `let` that binds a matching local after `at` or
    /// around it: a `^` reads it above the `let` or in its own value, before
    /// the value gives it a type (§4.7, S-395).
    pub(crate) fn unannotated_let_below(&self, at: Span, matches: impl Fn(LocalId) -> bool) -> Option<Span> {
        self.pending
            .iter()
            .filter(|p| p.annotation.is_none() && p.span.end > at.start)
            .find(|p| p.locals.iter().copied().any(&matches))
            .map(|p| p.span)
    }

    /// The calls of the nodes, and the calls of the modifiers of a chain
    /// whose head is one, each with its receiver (§11.9: the value of the
    /// chain is the output of its head, a node): the one set of the
    /// expressions that are nodes (D-15), which the marking and the
    /// hoisting read.
    fn node_exprs(&self) -> HashMap<ExprId, Option<ExprId>> {
        let mut out: HashMap<ExprId, Option<ExprId>> = self.calls.iter().map(|c| (c.expr, None)).collect();
        let chains = self.chains.iter().filter(|(h, _)| out.contains_key(h)).flat_map(|(_, c)| &c.mods);
        let mods: Vec<_> = chains.map(|m| (m.call, Some(m.receiver))).collect();
        out.extend(mods);
        out
    }
}
