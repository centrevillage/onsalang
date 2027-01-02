//! Flow lowering (T3-5; D-03 and `design/05-flow-lowering.md`; spec
//! §11.4–§11.6, §12.4). A flow becomes a `State` struct and the functions
//!
//! | function | contents |
//! |---|---|
//! | `init([cfg], sample_rate) -> State` | `_tick = 0` and the fields of a tick read faster at `T.default()`, `Init`-rate `let`s in order (state ones stored) and the `Init` hoisted fields (below), node initialisation, sub `init`s, `_poisoned = false`, `_initialized = true` last |
//! | `reset(inout s)` | `_tick = 0` and the fields of a tick read faster at `T.default()`, `prev` / `delay` / `vdelay` back to their `init` values, `w = 0`, sub `reset`s, `_poisoned = false` |
//! | `reset_kept(inout s)` | of a flow a `.reset_if~` resets (§11.10): keeps counters, `_poisoned`, slow values, arrays being dealt and conditions and counts of `.when~`, sub `reset_kept`s |
//! | `ctl(inout s, [p: Params])` | `Ctl`-rate `let`s in order (those read at `Sig` stored) and the `Ctl` hoisted fields, sub `ctl`s with the sub's `Params` |
//! | `tick(inout s, [t], <Sig inputs>) -> out` | `Sig`-rate `let`s in order, the output, the stages of the callees run there ([`chain::entry`], [`phases::call_stage`]), then the stores of §11.4 in node order, the counter of a grid advanced last; the time `t` (and `t_hi`) of a stage that takes it (`FlowInfo::time_words`) |
//! | `tick_<N>(inout s, [t], <its inputs>)` | of each tick `sample / N` of the body (`FlowInfo::stages`, those of its callees too): as `tick`, the output of an output at `sample / N` (§11.9) |
//! | `ev_<k>(inout s, [t], <its event>) -> [Option]` | of each source of events of the body (`FlowInfo::events`, §11.11), an input at `event` or a call that gives one: as `tick`, run once for each event, by the caller or after the run of the call that gives it ([`chain`]); the event of the output or none, of those on the way to it (`FlowInfo::gives`) |
//! | `process(inout s, [p], [input], inout output)` | none of a port of a derived clock; `input` and `output` one `Span` (planar `[Span; N]`) or the `In` and `Out` of more (§11.6); length check, `ctl` once, per sample: the time `t = s._tick` (and `t_hi`), the slower ticks due ([`phases::drive`]), read all inputs, `tick`, the time advanced ([`phases::advance`]), write all outputs |
//! | `process_inplace(inout s, [p], inout output)` | `process` with the input made of the signals of `output` (they pair up) |
//! | `render` | `init`, output buffers, one `process`, `Rendered` (interpreter only, D-08) |
//! | `params_default() -> Params` | the `@param` and `@host` defaults, of the C API alone (§11.6, S-625) |
//!
//! The functions not of §11.6 are named `<flow>.__<name>` ([`generated_name`]).
//!
//! # State fields (S-05, S-06)
//!
//! The plan names and orders them (`FlowInfo::fields`). In order:
//! `_sample_rate: F32` (when `sample_rate()` is read at `Ctl` or `Sig`),
//! `_tick: U32` (the counter of the phase, of a flow that counts the time,
//! `FlowInfo::counts_time`), inputs read above their own rate (by input
//! name), then for each top-level `let` in source order its own field
//! (when read above its rate) followed by the stateful nodes inside its
//! initializer in source order,
//! then the nodes of the output expression, then the hoisted fields
//! (`a._hoist_0: T`, §11.3, §12.4; of the `let`s in order, then of the
//! output, including those shared across all replicas), then
//! `_poisoned: Bool` and `_initialized: Bool` (both export-boundary marks,
//! spec §14.2 / S-27). A
//! node of the path `p` (§11.6: `a.prev_0`, `_out.lp_0`, or the name of the
//! `let` whose whole value it is) contributes `p: T` (`prev`), `p.buf: [T;
//! N]` + `p.w: U32` (`delay`; `[T; MAX + 1]` for `vdelay`, with `p.k: U32` and
//! `p.f: T` for a distance of `init` or `param`), plus `p.init: T`
//! when its `init` argument is an `Init`-rate expression; an instance
//! contributes `p: Callee.State` unless removed (§11.5); a `par` with remaining nodes or hoisted
//! fields contributes `p: [Flow.p.State; N]`, whose replica names its nodes
//! and fields without the scope (`saw_0`, `_hoist_0`). The
//! `State` made here is the whole value; a target with a bulk region (§12.4)
//! splits it later ([`crate::bulk`]).
//!
//! # Where a value lives
//!
//! A local (input or `let`) read in a later phase than its own is a state field there
//! (`local_override`); `Ctl` inputs are read from `p` in `ctl`, `Init`
//! inputs from `cfg` in `init`. Constant `let`s and unconditional computed
//! constants are shared by all phases ([`constants`]). A subexpression the plan hoisted
//! (`FlowInfo::hoist_of`, §11.3) is written to its field by the phase of
//! its stage ([`hoist::work`]: at its place in the faster `let` or the output
//! that holds it, S-1159; one with a `^name` at the end, S-1244), and read from the field by the
//! later phases ([`lower_flow_expr`]); one under a condition decided at
//! `init` or `param` is written under it (S-1157); one in the body of a
//! `par` once per owning scope, at its first replica (S-1582).
//! A stateful node is lowered on demand
//! when the expression containing it is lowered ([`lower_flow_expr`]), into a
//! temporary that is memoised in `expr_override` so the end-of-tick stores
//! see the same value. `prev` reads its stored value where it appears and
//! stores its argument at the end of `tick` (§11.4); `delay` / `vdelay`
//! read where they appear and store + advance at the end, in node order.
//!
//! # Modules
//!
//! This module holds the shared types and [`lower_flow`]; [`state`] the
//! nodes and their state fields, [`generated`] the builder of a generated
//! function, [`phases`] `init` / `reset` / `ctl` / `tick`, [`nodes`] the
//! stateful nodes inside an expression, [`hoist`] the stores of the hoisted
//! fields, [`boundary`] `process` /
//! `process_inplace` / `render` / `params_default`.

use std::collections::{BTreeSet, HashMap, HashSet};

use onsa_diag::Span;
use onsa_sema::clock::{Clock, ClockStage, Ratio};
use onsa_sema::def::{DefKind, Fields, FlowDef, FlowFn, FlowInput, FlowTy, InputMeta};
use onsa_sema::flow::{Counter, EventFrom, FieldInit, VdelaySplit};
use onsa_sema::flow::{
    Feed, Field, FieldOf, FlowInfo, InitArg, Kept, NodeId, Op, Out, Owner, Part, PlanKind, PlanNode, Port, Read, To,
};
use onsa_sema::ty::{BuiltinTy, ConstArg, Ty as STy};
use onsa_sema::{DefId, FlowId};
use onsa_syntax::ast::ExprId;

use super::body::{Binding, FnCx, Ret, bind_let, bind_tys, lower_expr, of_type, span_of};
use super::build::{
    after, assign, borrow, call, checked_binary, cmp, expr_stmt, field, float_lit, index, index_as, inout, lit,
    local_expr, materialize, payload, place_of, stmt, u32_lit, wrapping_binary,
};
use super::{GenericArg, Lowerer, R, Stop, core_mode, internal, stopped};
use crate::ir::*;
use crate::params::{ParamInputMeta, Params};
use crate::prim::Prim;

mod boundary;
mod branches;
mod chain;
pub(super) mod constants;
mod generated;
mod hoist;
mod never;
mod nodes;
mod phases;
mod replicas;
mod state;
#[cfg(test)]
mod tests;

use boundary::{gen_params_default, gen_process, gen_process_inplace, gen_render};
pub(crate) use generated::burst_ty;
use generated::{Gen, Replicas, around, init_value, replicas_place, ring_len, sfield, spread};
pub(crate) use hoist::HoistUses;
pub(super) use hoist::walk as walk_work;
pub(crate) use nodes::{lower_flow_expr, made_in, save_inner};
use phases::{StageRun, call_stage, drive, gen_ctl, gen_init, gen_reset, gen_stage};
use state::state_fields;
pub(crate) use state::{Probes, States};

/// Length of a buffer, gather ring or deal array inside a replica for
/// `interface`. Its enclosing State has already been lowered and placed.
pub fn replica_array_len(node: &PlanNode, part: Part) -> u32 {
    array_len(node, part, node.span).unwrap_or_else(|e| onsa_diag::internal::bug(Some(e.span), e.msg))
}

fn array_len(node: &PlanNode, part: Part, span: Span) -> R<u32> {
    match part {
        Part::Buf => ring_len(&node.kind, span),
        _ => chain::len(node, part, span),
    }
}

/// A record of [`FlowFns::ranges`]: the parameter `param` of `fn_` is
/// given from `from`, `count` values (not 0), those of the replicas of a `par`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Given {
    pub fn_: FnId,
    pub param: LocalId,
    pub from: u32,
    pub count: u32,
}

/// The Core items generated for one flow.
#[derive(Debug, Clone)]
pub struct FlowFns {
    pub flow: FlowId,
    pub state: TypeId,
    pub config: Option<TypeId>,
    pub params: Option<TypeId>,
    pub out: TypeId,
    pub init: FnId,
    pub reset: FnId,
    pub ctl: FnId,
    pub tick: FnId,
    /// The function of each tick of the body slower than its `sample`
    /// (`FlowInfo::stages`), slowest first.
    pub stages: Vec<(ClockStage, FnId)>,
    /// The function of the stage of each source of an event clock of the
    /// body (§11.11, `FlowInfo::events`), in their order.
    pub events: Vec<(ClockStage, FnId)>,
    /// Of the function of each stage of an event of a call in a `par`:
    /// the parameter of the variable of each `par` around the call
    /// (`generated::around`), the values its callers give it (V-37).
    pub ranges: Vec<Given>,
    /// One Event constructor per event input, in declaration order (§11.6).
    pub constructors: Vec<FnId>,
    /// `process`, `process_inplace` and `render`: none of a flow with a
    /// port of a derived clock (`FlowInfo::derived_port`), which runs as an
    /// instance only (§11.9).
    pub process: Option<FnId>,
    /// The event boundary after the Onsa preconditions, also callable by the host (§14.2).
    pub process_body: Option<FnId>,
    /// Only for an exported event output (§14.2).
    pub c_output: Option<EventOutput>,
    pub process_inplace: Option<FnId>,
    pub render: Option<FnId>,
    pub params_default: Option<FnId>,
    /// `<flow>.__reset_kept(inout s)`, the reset of a `.reset_if~` (§11.10):
    /// made when a caller first lowers one of an instance of the flow
    /// ([`phases::ensure_reset_kept`]), not an entry.
    pub reset_kept: Option<FnId>,
}

#[derive(Debug, Clone, Copy)]
pub struct EventOutput {
    pub body: FnId,
    pub element: TypeId,
    pub value: CTy,
    pub per_frame: u32,
}

impl FlowFns {
    /// Roots for copy counts, per invocation. Reset runs at the initial clock.
    pub fn move_roots(&self) -> impl Iterator<Item = (ClockStage, FnId)> + '_ {
        [
            (ClockStage::Init, self.init),
            (ClockStage::Init, self.reset),
            (ClockStage::Param, self.ctl),
            (ClockStage::SAMPLE, self.tick),
        ]
        .into_iter()
        .chain(self.stages.iter().chain(&self.events).copied())
    }

    /// Interpreter entries for an exported flow under `test --flows` (§15.2).
    pub fn test_entries(&self) -> impl Iterator<Item = FnId> {
        std::iter::once(self.init).chain(self.process).chain(self.render).chain(self.constructors.iter().copied())
    }

    /// The generated `process` of the flow: `process`, `process_body` and the body of an event
    /// output.
    pub fn processes(&self) -> impl Iterator<Item = FnId> {
        self.process.into_iter().chain(self.process_body).chain(self.c_output.map(|o| o.body))
    }

    pub fn c_process(&self) -> Option<FnId> {
        self.c_output.map(|o| o.body).or(self.process_body).or(self.process)
    }

    /// Every function generated for the flow.
    pub fn generated(&self) -> impl Iterator<Item = FnId> {
        [self.init, self.reset, self.ctl, self.tick]
            .into_iter()
            .chain(self.process)
            .chain(self.process_body)
            .chain(self.c_output.map(|o| o.body))
            .chain(self.reset_kept)
            .chain(self.render)
            .chain(self.stages.iter().chain(&self.events).map(|s| s.1))
            .chain(self.constructors.iter().copied())
            .chain(self.process_inplace)
            .chain(self.params_default)
    }

    /// The functions a host calls to run an instance of the flow (spec
    /// §11.6, §15.2): `init`, `reset`, `ctl`, `tick` and those of the
    /// slower ticks, `process` and the default of its parameters. The
    /// entries of a run of the flow for the reach ([`crate::reach`]): the
    /// interpreter that runs a flow outside `onsa test`. `render` and
    /// `process_inplace` are not among them: the C unit does not give them
    /// (`render` needs `Buf`, D-08), and Onsa code that calls them reaches
    /// them as any call.
    pub fn entries(&self) -> impl Iterator<Item = FnId> {
        self.entries_with(self.process)
    }

    pub(crate) fn entries_with(&self, process: Option<FnId>) -> impl Iterator<Item = FnId> {
        let ticks = self.stages.iter().map(|s| s.1);
        let fns = [self.init, self.reset, self.ctl, self.tick].into_iter().chain(process);
        fns.chain(ticks).chain(self.params_default)
    }

    /// The function of the stage `s`: `tick` of the `sample` of the body,
    /// that of a slower tick, or that of a source of events.
    pub(crate) fn stage_fn(&self, s: ClockStage) -> Option<FnId> {
        if s == ClockStage::SAMPLE {
            return Some(self.tick);
        }
        self.stages.iter().chain(&self.events).find(|x| x.0 == s).map(|x| x.1)
    }
}

/// A `param` input of a flow: its name, its Core type and its input metadata (§11.7).
pub type ParamInput = (String, CTy, Option<ParamInputMeta<Params>>);
/// A `Sig` input of a flow: its name and its Core type.
pub type SigInput = (String, CTy);

/// One signal parameter of `process`, with the view of each signal in order.
#[derive(Debug, Clone)]
pub struct ProcessView {
    pub mode: Mode,
    pub ty: CTy,
    pub signals: Vec<CTy>,
}

impl ProcessView {
    pub(crate) fn struct_ty(&self, tys: &Types) -> Option<CTy> {
        matches!(tys.kind(self.ty), TyKind::Struct(_)).then_some(self.ty)
    }
}

/// Per-flow metadata kept on the [`Module`] for `onsa interface`, the
/// backends and the conformance tools.
#[derive(Debug, Clone)]
pub struct FlowMeta {
    /// Branch folds of instance calls only (§11.5).
    pub never: Vec<(ExprId, ConstId)>,
    pub fallen: Vec<(Span, ClockStage, &'static str)>,
    /// The flow’s own annotation, also set on all its generated functions (§15.5).
    pub fp_relaxed: bool,
    /// Qualified flow name (`voice.voice`).
    pub name: String,
    pub fns: FlowFns,
    /// Input locals, names and function stages in declaration order (V-16).
    pub inputs: Vec<(LocalId, String, ClockStage)>,
    pub init: Vec<(String, CTy)>,
    /// The input (if any) and output views of `process` (§11.6).
    pub process_views: Option<(Option<ProcessView>, ProcessView)>,
    /// Event output capacity per frame, excluding the input event count (§11.6).
    pub out_per_frame: Option<u32>,
    /// `param` inputs with their metadata, in input order.
    pub params: Vec<ParamInput>,
    pub latency: Option<onsa_sema::def::LatencyMeta>,
    /// `Sig` inputs: name and value type.
    pub sig_inputs: Vec<SigInput>,
    /// Outputs: name, element type, planar channel count (§11.6).
    pub outputs: Vec<(String, CTy, Option<u32>)>,
    /// The flow's name in its heading: where a diagnostic of its API goes.
    pub name_span: Span,
    /// Of each type of its state (`State`, the replica of a `par`), what
    /// is known of each of its fields, in their order.
    pub states: States,
    /// Signals with (value field, computed field, burst), or the reason for omission.
    pub probes: Vec<state::Probe>,
    /// The parts whose work of `init` or `param` runs whatever a branch
    /// around them chooses (`FlowInfo::free_parts`): `onsa test` notes a
    /// panic there (§11.5, S-1570). No backend reads it.
    pub free: Vec<FreeStage>,
}

/// A part of [`FlowMeta::free`]: its call, the stage, and the choosing
/// expression of the outermost branch that stage does not decide, the
/// condition of an `if` or the scrutinee of a `match`, with what of it the
/// stage does not decide (`FlowInfo::free_parts`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FreeStage {
    pub call: Span,
    pub stage: ClockStage,
    pub head: Span,
    pub kind: onsa_sema::flow::Choosing<Span>,
}

/// What is known of a field of a type of the state of a flow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StateField {
    pub fixed: Option<crate::FixedField>,
    /// An aggregate field marked `@mem(bulk)` (§12.4).
    pub bulk: bool,
    /// Of the write position of a delay, the length `N` of its ring: every
    /// value of the field is below it (the stage of the bounds reads it, V-26).
    pub below: Option<u32>,
    /// Of a field of `U8`, `U16` or `U32` of no `below`, the length the
    /// stage of the bounds inferred of its writes in its first pass, or
    /// guessed and proved in its later pass (`bounds/guess.rs`): every value
    /// of the field is below it (the later pass reads it, V-26).
    pub inferred: Option<u32>,
    /// What `init` writes of it, as the plan records (`FlowInfo::init_by`, V-17).
    pub init: FieldInit,
}

/// An input of the flow as its functions read it (§11.2, §11.6): its local,
/// its declaration, the stage of the function that reads it as the plan
/// says (`FlowInfo::run_stage`, R-91 (1)) and its place among the inputs of
/// that stage (its field of `Config` or `Params`).
#[derive(Debug, Clone)]
struct Input {
    local: onsa_sema::LocalId,
    decl: FlowInput,
    stage: ClockStage,
    at: u32,
}

/// The inputs of the flow `fd` of the plan `info`: the one place the
/// lowering reads their stages and their places. An input at `sample / N`
/// (a port of a derived clock, §11.9) is of the function of its tick; one
/// of no stage is an internal error.
fn inputs(info: &FlowInfo, fd: &FlowDef, span: Span) -> R<Vec<Input>> {
    if info.inputs.len() != fd.inputs.len() {
        return Err(internal(span, "a plan of another number of inputs than its flow"));
    }
    let mut count: HashMap<ClockStage, u32> = HashMap::new();
    let one = |(&local, decl): (&onsa_sema::LocalId, &FlowInput)| {
        let own = info.own_stage(local).ok_or_else(|| internal(decl.span, "an input of no stage"))?;
        let stage = info.run_stage(own);
        let next = count.entry(stage).or_default();
        let at = *next;
        *next += 1;
        Ok(Input { local, decl: decl.clone(), stage, at })
    };
    info.inputs.iter().zip(&fd.inputs).map(one).collect()
}

/// Every stage of the plan is of a function: those its locals are read at
/// and those of what the state keeps, of the hoisted fields and of the time
/// (the functions of the phases ask the plan of no other) are of `init`,
/// `ctl`, `tick`, a slower tick of `FlowInfo::stages` or a source of
/// `FlowInfo::events`. Another is an internal error.
fn check_stages(info: &FlowInfo, span: Span) -> R<()> {
    let kept = info.fields.iter().filter_map(|f| match f.of {
        FieldOf::Input(l) | FieldOf::Let(l) => Some(info.own_stage(l)),
        _ => None,
    });
    let hoisted = info.hoists.iter().map(|h| Some(h.stage));
    let time = info.time.keys().map(|&s| Some(s));
    let stages: BTreeSet<Option<ClockStage>> =
        kept.chain(hoisted).chain(time).chain(info.read_stages().map(Some)).collect();
    for s in stages {
        let s = info.run_stage(s.ok_or_else(|| internal(span, "a stored local with no stage"))?);
        let event = matches!(s, ClockStage::Event(src) if info.event(src).is_none());
        if event || s.slow_tick() && !info.stages.contains(&s) {
            return Err(internal(span, format!("no function of the stage {s:?}")));
        }
    }
    Ok(())
}

/// A replica scope: the state place the nodes of this scope live in.
#[derive(Debug, Clone)]
struct Scope {
    state: Expr,
}

/// Flow-mode state of a [`FnCx`] (one per generated function).
#[derive(Debug)]
pub struct FlowLowerCx<'b> {
    pub(crate) info: &'b FlowInfo,
    /// The calls of `sample_rate()` (`FlowInfo::sample_rate_calls`), each found at once (R-498).
    sample_rate_calls: HashSet<ExprId>,
    /// The calls of `sample_tick()` (`FlowInfo::sample_tick_calls`).
    sample_tick_calls: HashSet<ExprId>,
    /// The functions of the stages of its events ([`FlowFns::events`]).
    events: Vec<(ClockStage, FnId)>,
    pub(crate) now: StageCx,
}

impl FlowLowerCx<'_> {
    fn own_let_field(&self, l: onsa_sema::LocalId) -> bool {
        self.info.own_stage(l) == Some(self.now.stage) && self.info.kept_field(l) == Some(FieldOf::Let(l))
    }

    pub(crate) fn local_read(&self, l: onsa_sema::LocalId, span: Span) -> Option<Expr> {
        if self.now.saving
            && let Some(v) = self.now.saved.get(&l.0)
        {
            return Some(v.clone());
        }
        self.field_read(l, span)
    }

    fn field_read(&self, l: onsa_sema::LocalId, span: Span) -> Option<Expr> {
        let mut v = self.now.local_override.get(&l.0)?.clone();
        // A field built by let_field replaces a local read. Keep its use site for §12.5 and §12.7.
        if self.own_let_field(l) {
            v.span = span;
        }
        Some(v)
    }
}

/// What a [`FlowLowerCx`] holds of the stage whose values it makes: that of
/// its function.
#[derive(Debug)]
pub(crate) struct StageCx {
    pub(super) stage: ClockStage,
    /// Sema local index → the expression to read instead (`s.r`, `p.fc`, `cfg.time`).
    local_override: HashMap<u32, Expr>,
    /// Unlike a state override, this survives leaving the replica loop.
    saved: HashMap<u32, Expr>,
    /// Node expression → its value once computed (a temporary).
    expr_override: HashMap<ExprId, Expr>,
    /// The instances whose work in the function is lowered (§11.3, S-1233),
    /// each once, with its value (of one read in it, [`nodes::instance`]).
    done: HashMap<NodeId, Option<Expr>>,
    /// The end of the stage is lowered (§11.3): what the delays store and
    /// the work of `FlowInfo::late` alone. Its readers ([`hoist::work`],
    /// [`nodes::delay_work`], [`phases::init_delay`], [`lower_flow_expr`]) rest
    /// on three things. What is late is in the first argument of a delay (a
    /// `^name` is nowhere else, E0801), which [`phases::end`] comes to with
    /// each node. The walk of the end goes down into the first argument of a
    /// delay inside, where it has the bindings of the arms around it, and the
    /// delay's own store does not walk it again (`walked`). No
    /// instance runs at the end: its arguments and conditions read no `^name`
    /// and no binding one chooses (E0801, S-1245), so it is in `done`.
    saving: bool,
    /// The delays whose first argument the walk of the end went down into
    /// ([`nodes::delay_work`]), its work done once (R-595).
    walked: HashSet<NodeId>,
    /// The work of a conditional position ([`hoist::placed`]).
    guards: Option<bool>,
    /// The locals at the head of the function ([`nodes::keep`]).
    heads: Vec<Stmt>,
    /// `sample_rate()`: the parameter in `init`, the state field elsewhere.
    sample_rate: Expr,
    /// The event of the function of the stage of a call, its parameter: the
    /// value of that call there ([`nodes::instance`]).
    source: Option<Expr>,
    /// Of that function, the `par`s around the call (§11.11): it is of the
    /// replica that gave the event, takes their variables and makes no loop of them.
    pinned: Vec<NodeId>,
    /// Of a function that gives the event of the output of the flow or none
    /// and does not make it (`FlowInfo::gives`), where it puts what the stage
    /// it ticks gives it ([`chain`]).
    gave: Option<Gave>,
    /// The time of the function (§11.4, S-1129 (1), S-1217): its parameters
    /// `t` and `t_hi` of a stage that takes them (`FlowInfo::time_words`),
    /// the count of the outermost `sample` from `process`, which a caller
    /// passes to its callees ([`chain::child_time`]); empty elsewhere.
    time: Vec<Expr>,
    /// Innermost scope last.
    scopes: Vec<Scope>,
}

/// The local `__out` of the event a function gives (an `Option`, `None` at
/// its head), or of several (`FlowInfo::burst`: an array of them) with the
/// local of the place of the `next`, up after each the stage it ticks gave.
#[derive(Debug, Clone)]
struct Gave {
    out: Expr,
    next: Option<Expr>,
}

impl Gave {
    /// Where the next is put: past the array of no run, as it has one of
    /// each ([`FlowInfo::burst`]). Of an array of 2^k, at `next & (2^k − 1)`,
    /// the same (the lowering counts below the length), which the stage of the
    /// bounds proves in range (§9.2, S-1298); of another length, checked.
    fn place(&self, tys: &Types) -> R<Expr> {
        let Some(n) = &self.next else { return Ok(self.out.clone()) };
        let at = match *tys.kind(self.out.ty) {
            TyKind::Array(_, len) if len.is_power_of_two() => {
                checked_binary(BinOp::BitAnd, n.clone(), u32_lit(n.span, len - 1))
            }
            _ => n.clone(),
        };
        index(self.out.clone(), at, tys)
    }
}

impl FlowLowerCx<'_> {
    fn push_scope(&mut self, state: Expr) {
        self.now.scopes.push(Scope { state });
    }
}

/// What all generated functions of one flow share.
struct FlowShape {
    id: FlowId,
    span: Span,
    flow: FlowDef,
    inputs: Vec<Input>,
    state_ty: TypeId,
    params_ty: Option<TypeId>,
    out_ty: TypeId,
    /// Core type of the value the body makes for the output: the `Option` of an event (§11.11).
    out_val: CTy,
    /// Boundary outputs: name, element type, planar count (§11.6).
    outputs: Vec<(String, CTy, Option<u32>)>,
    out_is_struct: bool,
}

impl<'a> Lowerer<'a> {
    /// Lower a flow once; its functions are reachable through the member
    /// defs (`fn_id`) and through [`Module::flows`]. A flow a type stops,
    /// and one that makes an instance of it, is reported once (S-67), and
    /// each use is [`super::FailKind::Stopped`].
    pub(crate) fn ensure_flow(&mut self, flow: FlowId) -> R<FlowFns> {
        self.available(flow.flow, self.a.def(flow.flow).span)?;
        if let Some(f) = self.flow_fns.get(&flow) {
            return Ok(f.clone());
        }
        if self.stopped.contains(&Stop::Flow(flow.flow)) {
            return Err(stopped(self.a.def(flow.flow).span));
        }
        let def = self.a.def(flow.flow).clone();
        let DefKind::Flow(fd) = &def.kind else { return Err(internal(def.span, "not a flow")) };
        if !self.flows_in_progress.insert(flow) {
            // The names stage reports the cycle (E0817, §11.5), which stops lowering.
            return Err(internal(def.span, "a flow that instantiates itself"));
        }
        let r = lower_flow(self, flow, fd.clone(), def.span);
        self.flows_in_progress.remove(&flow);
        let fns = r.map_err(|f| self.stop_unit(Stop::Flow(flow.flow), def.span, f))?;
        self.flow_fns.insert(flow, fns.clone());
        Ok(fns)
    }
}

/// The `sample_rate()` the callee of the node `n` reads from the rate `sr`
/// of its caller (§11.9: 1/N in the body of `.down~(N)`, N times in that of
/// `.up~(N)`): divided or multiplied at each boundary, the outermost first,
/// as each part runs the one it wraps, so that a rate below the normal
/// floats rounds at each (once by the product it would not). The one place
/// of it.
fn child_rate(sr: &Expr, n: &PlanNode, span: Span, tys: &Types) -> R<Expr> {
    let mut rate = sr.clone();
    for b in n.bounds.iter().rev() {
        let Some(big) = b.ratio.n() else {
            return Err(internal(span, format!("the rate of a callee under a boundary of the ratio {:?}", b.ratio)));
        };
        let op = if b.ratio.slower_than_body() { BinOp::Div } else { BinOp::Mul };
        rate = checked_binary(op, rate, float_lit(sr.ty, big as f64, span, tys)?);
    }
    Ok(rate)
}

/// The function `f` by role, including the defs kept for a conversion flow (§11.9).
fn generated_fn(a: &onsa_sema::Analysis, fd: &FlowDef, f: FlowFn) -> Option<DefId> {
    let mut ds = fd.members.iter().chain(&fd.absent).map(|&(_, d)| d);
    ds.find(|&d| matches!(&a.def(d).kind, DefKind::Fn(x) if x.flow_fn == Some(f)))
}

/// The type `t` by role, including `Rendered` for the outputs of a conversion flow.
fn generated_type(a: &onsa_sema::Analysis, fd: &FlowDef, t: FlowTy) -> Option<DefId> {
    let mut ds = fd.members.iter().chain(&fd.absent).map(|&(_, d)| d);
    ds.find(|&d| matches!(&a.def(d).kind, DefKind::Struct(s) if s.flow_ty == Some(t)))
}

impl Lowerer<'_> {
    /// A State needs only the plan and its types. Never lower a body
    /// here: it can read the constant whose initializer asks for the State.
    pub(super) fn flow_state(&mut self, flow: FlowId) -> R<TypeId> {
        let def = self.a.def(flow.flow);
        let span = def.span;
        if self.stopped.contains(&Stop::Flow(flow.flow)) {
            return Err(stopped(span));
        }
        let id = self.state_id(flow, span)?;
        // A row with no types: its fields are being written. They convert
        // types alone, which read no facts of it.
        if matches!(self.m.ty(id).kind, TypeDefKind::Opaque) && !self.flow_states.contains_key(&flow) {
            self.flow_states.insert(flow, States::new());
            if let Err(f) = self.write_state(flow, id, span) {
                self.flow_states.remove(&flow);
                return Err(self.stop_unit(Stop::Flow(flow.flow), span, f));
            }
        }
        Ok(id)
    }

    fn write_state(&mut self, flow: FlowId, id: TypeId, span: Span) -> R<()> {
        let fd = self.a.def(flow.flow).as_flow().ok_or_else(|| internal(span, "not a flow"))?;
        let info = self.a.plan(flow).ok_or_else(|| internal(span, "flow body was not checked"))?;
        if !self.flows_in_progress.contains(&flow) {
            bind_flow(self, info, fd, span)?;
        }
        let decls = state::decls(info, &inputs(info, fd, span)?);
        let mut states = Vec::new();
        let fields = state_fields(self, (flow, &mut states), &decls, info, id)?;
        let (fields, known) = fields.into_iter().map(|(name, t, f)| ((name, t), f)).unzip();
        states.push((id, known));
        self.set_state_fields(id, fields, span)?;
        self.flow_states.insert(flow, states);
        Ok(())
    }

    /// The sole write after type_id, before facts.
    fn set_state_fields(&mut self, id: TypeId, fields: Vec<(String, CTy)>, span: Span) -> R<()> {
        if self.m.has_facts(&TyKind::Struct(id)) {
            return Err(internal(span, format!("the fields of `{}` after its facts", self.m.ty(id).name)));
        }
        self.m.types[id.0 as usize].kind = TypeDefKind::Struct { fields };
        Ok(())
    }

    fn plan_name(&self, flow: FlowId) -> String {
        self.a.plan_name(flow, &self.qual_name(flow.flow))
    }

    fn state_id(&mut self, id: FlowId, span: Span) -> R<TypeId> {
        let flow = id.flow;
        let t = FlowTy::State;
        let Some(fd) = self.a.def(flow).as_flow() else { return Err(internal(span, "not a flow")) };
        let d = generated_type(self.a, fd, t).ok_or_else(|| internal(span, format!("flow without `{}`", t.name())))?;
        if !id.is_decl() {
            if let Some(&ty) = self.special_states.get(&id) {
                return Ok(ty);
            }
            let name = format!("{}.{}", self.plan_name(id), t.name());
            let ty = self.new_type(name, TypeDefKind::Opaque, false);
            // The bulk split needs the source State. The type itself is
            // internal, so it is not a named declaration for ensure_states.
            self.m.type_decls.insert(ty, d);
            self.special_states.insert(id, ty);
            return Ok(ty);
        }
        self.bare_ty(d, Vec::new(), span)
    }
}

/// The binding stage (S-67) precedes both reading the fields and lowering the body.
fn bind_flow(lw: &mut Lowerer, info: &FlowInfo, fd: &FlowDef, span: Span) -> R<()> {
    if !info.planned() {
        return Err(internal(span, "flow body has errors"));
    }
    let locals = info.body.locals.iter().map(|l| Binding { ty: l.ty, at: l.span, decl: l.span });
    bind_tys(lw, std::iter::once(Binding { ty: fd.out, at: span, decl: span }).chain(locals), &[], span)?;
    Ok(())
}

/// The Core items of the flow `flow` (§11.4–§11.6): its types, the ids of
/// its functions in their one order ([`flow_fns`], then `params_default`), the
/// functions ([`generate`]), and its [`FlowMeta`].
fn lower_flow<'b>(lw: &mut Lowerer<'b>, flow: FlowId, fd: FlowDef, span: Span) -> R<FlowFns> {
    let a: &'b onsa_sema::Analysis = lw.a;
    let Some(info) = a.plan(flow) else { return Err(internal(span, "flow body was not checked")) };
    bind_flow(lw, info, &fd, span)?;
    let state_ty = lw.state_id(flow, span)?;
    let inputs = inputs(info, &fd, span)?;
    let base = lw.plan_name(flow);
    let declared = flow.is_decl();
    let mut optional = |ty: FlowTy, stage| -> R<_> {
        if declared {
            return generated_type(a, &fd, ty).map(|d| lw.bare_ty(d, Vec::new(), span)).transpose();
        }
        let mut fields = Vec::new();
        for i in inputs.iter().filter(|i| i.stage == stage) {
            let d = &i.decl;
            fields.push((d.name.clone(), lw.core_ty(d.ty, &[], d.span)?));
        }
        Ok((!fields.is_empty())
            .then(|| lw.new_type(format!("{base}.{}", ty.name()), TypeDefKind::Struct { fields }, true)))
    };
    let config_ty = optional(FlowTy::Config, ClockStage::Init)?;
    let params_ty = optional(FlowTy::Params, ClockStage::Param)?;
    let out_def = generated_type(a, &fd, FlowTy::Rendered).ok_or_else(|| internal(span, "flow without `Rendered`"))?;
    let out_ty = lw.bare_ty(out_def, Vec::new(), span)?;
    // The body makes an output at `sample * N` in an array of N (§11.9), one at `event` in an `Option` (§11.11).
    let out_val = lw.core_ty(fd.out, &[], span)?;
    let out_val = match (fd.out_len(), info.emit) {
        (Some(n), _) => lw.ty(TyKind::Array(out_val, n)),
        (None, Some(_)) => {
            let option = lw.named_ty(event_option(a, span)?.def, vec![GenericArg::Ty(out_val)], span)?;
            lw.ty(TyKind::Enum(option))
        }
        (None, None) => out_val,
    };
    let outputs = rendered_outputs(lw, out_def, span)?;
    let out_is_struct = matches!(lw.m.tys.kind(out_val), TyKind::Struct(_));

    check_stages(info, span)?;
    // Plan nodes follow the order of the instance fields, including
    // inside replicas. Keep the function ids in that order even if a
    // constant has already asked for the fields.
    for n in &info.nodes {
        if let PlanKind::Instance { callee, .. } = n.kind {
            lw.ensure_flow(callee)?;
        }
    }
    lw.flow_state(flow)?;

    let shape = FlowShape {
        id: flow,
        span,
        flow: fd.clone(),
        inputs,
        state_ty,
        params_ty,
        out_ty,
        out_val,
        outputs,
        out_is_struct,
    };
    let never = constants::lower(lw, flow.flow, info, &lw.qual_name(flow.flow))?;
    let mut fns = flow_fns(lw, &shape, info, config_ty, &base)?;
    let (params, sig_inputs) = param_values(lw, &shape)?;
    // Of the C API alone, when every `param` input has a `default` (§11.7, §14.2, S-625).
    // A group may keep all defaulted param inputs while specializing another input to init.
    let defaults: Option<Vec<_>> =
        params_ty.filter(|_| declared).and_then(|_| params.iter().map(|(_, t, p)| Some((*t, p.as_ref()?))).collect());
    fns.params_default = defaults.is_some().then(|| push_fn(lw, generated_name(&base, "params_default"), false, span));
    let process_views = generate(lw, &shape, info, &fns, &sig_inputs, defaults)?;
    let init = config_ty.map(|id| lw.struct_fields(id).to_vec()).unwrap_or_default();
    let def = a.def(flow.flow);
    let ast = &a.ast(lw.pkg, def.module).ok_or_else(|| internal(def.span, "module source not found"))?.parsed.ast;
    let at = |e| ast.expr(e).span;
    let free = info.free_parts(ast).into_iter();
    let free = free.map(|(e, stage, head, kind)| {
        use onsa_sema::flow::Choosing::{Guard, If, Match};
        let kind = match kind {
            If => If,
            Match => Match,
            Guard(g) => Guard(at(g)),
        };
        FreeStage { call: at(e), stage, head: at(head), kind }
    });
    let free = free.collect();
    if fd.fp_relaxed {
        for id in fns.generated() {
            lw.m.fns[id.0 as usize].fp_relaxed = true;
        }
    }
    lw.m.flows.push(FlowMeta {
        never,
        fallen: info.fallen.clone(),
        fp_relaxed: fd.fp_relaxed,
        name: base,
        fns: fns.clone(),
        inputs: shape.inputs.iter().map(|i| (LocalId(i.local.0), i.decl.name.clone(), i.stage)).collect(),
        init,
        process_views,
        out_per_frame: info.emit.map(|_| info.out_per_frame),
        params,
        latency: shape.flow.latency,
        sig_inputs,
        outputs: shape.outputs,
        name_span: a.def(flow.flow).name_span,
        probes: lw.probes.remove(&state_ty).map_or_else(Vec::new, |p| p.signals),
        states: lw.flow_states.remove(&flow).ok_or_else(|| internal(span, "flow without its state fields"))?,
        free,
    });
    Ok(fns)
}

/// The boundary outputs of a flow, of the fields of its `Rendered` struct
/// `out_def` (`Buf[T]` / `[Buf[T]; N]`, §11.6): name, element type, planar count.
fn rendered_outputs(lw: &mut Lowerer, out_def: DefId, span: Span) -> R<Vec<(String, CTy, Option<u32>)>> {
    let a = lw.a;
    let mut outputs = Vec::new();
    if let DefKind::Struct(s) = &a.def(out_def).kind
        && let Fields::Named(fs) = &s.fields
    {
        for f in fs {
            let (elem, n) = match a.types.get(f.ty).clone() {
                STy::Builtin(BuiltinTy::Buf, args) => (args[0], None),
                STy::Array(buf, len) => match a.types.const_arg(len) {
                    Some(ConstArg::Value(n)) => match a.types.get(buf) {
                        STy::Builtin(BuiltinTy::Buf, args) => (args[0], Some(n)),
                        _ => return Err(internal(span, "Rendered field shape")),
                    },
                    Some(
                        ConstArg::Poly(_) | ConstArg::Over(_) | ConstArg::Param(_) | ConstArg::Var(_) | ConstArg::Error,
                    )
                    | None => {
                        return Err(internal(span, "Rendered field shape"));
                    }
                },
                _ => return Err(internal(span, "Rendered field shape")),
            };
            outputs.push((f.name.clone(), lw.core_ty(elem, &[], span)?, n));
        }
    }
    Ok(outputs)
}

/// The ids of the functions of the flow of `shape` (§11.6) in the order
/// they are made, the order of the Core and of the C (`ctl`, `tick`, those
/// of the slower ticks and of the events, then those of the members), in its
/// [`FlowFns`], of the names after `base`: `params_default` made after
/// the values of [`param_values`], no `reset_kept` yet.
fn flow_fns(lw: &mut Lowerer, shape: &FlowShape, info: &FlowInfo, config_ty: Option<TypeId>, base: &str) -> R<FlowFns> {
    let (a, fd, span) = (lw.a, &shape.flow, shape.span);
    let need = |f: FlowFn| generated_fn(a, fd, f).ok_or_else(|| internal(span, format!("flow without {f:?}")));
    let ctl = push_fn(lw, generated_name(base, "ctl"), true, span);
    let tick = push_fn(lw, generated_name(base, "tick"), true, span);
    let mut stages = Vec::new();
    for &s in &info.stages {
        let n = match s {
            ClockStage::Tick(k) => k.n(),
            ClockStage::Init | ClockStage::Param | ClockStage::Event(_) => None,
        };
        let n = n.ok_or_else(|| internal(span, format!("a slower tick of the stage {s:?}")))?;
        stages.push((s, push_fn(lw, generated_name(base, &format!("tick_{n}")), true, span)));
    }
    let events = info.events.iter().enumerate();
    let events = events
        .map(|(k, p)| (ClockStage::Event(p.src), push_fn(lw, generated_name(base, &format!("ev_{k}")), true, span)));
    let events: Vec<_> = events.collect();
    let mut ranges = Vec::new();
    for (p, &(_, f)) in info.events.iter().zip(&events) {
        let EventFrom::Call(id) = p.from else { continue };
        let vars = around(info, info.node(id).owner, span)?.into_iter().filter(|(_, (.., count))| *count > 0);
        ranges.extend(vars.map(|(_, (var, from, count))| Given { fn_: f, param: LocalId(var.0), from, count }));
    }
    let declared = shape.id.is_decl();
    let member = |lw: &mut Lowerer, role, rt| {
        let d = need(role)?;
        if declared {
            lw.fn_id(d, Vec::new(), span)
        } else {
            Ok(push_fn(lw, generated_name(base, &a.def(d).name), rt, span))
        }
    };
    let init = member(lw, FlowFn::Init, false)?;
    if !a.modules.is_std(a.def(shape.id.flow).module) {
        for f in [init, ctl, tick].into_iter().chain(stages.iter().chain(&events).map(|s| s.1)) {
            lw.m.written.insert(f, WrittenFn::default());
        }
    }
    let reset = member(lw, FlowFn::Reset, true)?;
    // None of a flow with a port of a derived clock: their uses are E0810.
    let made = |f: FlowFn| {
        let d = need(f)?;
        Ok((declared && info.derived_port.is_none()).then_some(d))
    };
    let mut id = |d: Option<DefId>| d.map(|d| lw.fn_id(d, Vec::new(), span)).transpose();
    let process = id(made(FlowFn::Process)?)?;
    let process_inplace = id(generated_fn(a, fd, FlowFn::ProcessInplace).filter(|_| process.is_some()))?;
    let render = id(made(FlowFn::Render)?)?;
    // Groups keep the event inputs, but their public constructors belong to the declaration alone.
    let constructors = if declared { event_constructors(lw, fd)? } else { Vec::new() };
    let process_body = (process.is_some() && (info.emit.is_some() || !constructors.is_empty()))
        .then(|| push_fn(lw, generated_name(base, "process_body"), true, span));
    let c_output = if declared && info.emit.is_some() && super::entries(a, &lw.entry).contains(&shape.id.flow) {
        let value = lw.core_ty(fd.out, &[], span)?;
        let mut fields = vec![("pos".into(), Types::U32)];
        if value != Types::UNIT {
            fields.push(("value".into(), lw.m.event_storage(value)));
        }
        let element = lw.new_type(generated_name(base, "out_event"), TypeDefKind::Struct { fields }, true);
        let body = push_fn(lw, generated_name(base, "process_c"), true, span);
        Some(EventOutput { body, element, value, per_frame: info.out_per_frame })
    } else {
        None
    };
    Ok(FlowFns {
        flow: shape.id,
        state: shape.state_ty,
        config: config_ty,
        params: shape.params_ty,
        out: shape.out_ty,
        init,
        reset,
        ctl,
        tick,
        stages,
        events,
        ranges,
        constructors,
        process,
        process_body,
        c_output,
        process_inplace,
        render,
        params_default: None,
        reset_kept: None,
    })
}

/// Match constructors by their index among all inputs, then lower them
/// in event input order (§14.2).
fn event_constructors(lw: &mut Lowerer, fd: &FlowDef) -> R<Vec<FnId>> {
    let mut constructors = HashMap::new();
    for &(_, d) in &fd.members {
        let def = lw.a.def(d);
        if let Some(f) = def.as_fn()
            && let Some(FlowFn::Event(k)) = f.flow_fn
        {
            constructors.insert(k, (d, f, def.span));
        }
    }
    let mut ids = Vec::new();
    for (k, input, i) in fd.event_inputs() {
        let &(d, f, span) = constructors.get(&k).ok_or_else(|| internal(i.span, "event input without constructor"))?;
        let id = lw.fn_id(d, Vec::new(), span)?;
        let ret = lw.core_ty(f.ret, &[], span)?;
        let mut params = Vec::new();
        let mut locals = Vec::new();
        for p in &f.params {
            let ty = lw.core_ty(p.ty, &[], p.span)?;
            params.push(Param { local: LocalId(locals.len() as u32), mode: core_mode(p.mode), ty });
            locals.push(Local::value(&p.name, ty));
        }
        let arg = |p: &Param| Expr::new(p.ty, span, ExprKind::Local(p.local));
        let fields = [arg(&params[0]), event_value(lw, arg(&params[1]))?];
        let event = ExprKind::Event { input, fields: Box::new(fields) };
        let body = Block { stmts: Vec::new(), value: Some(Box::new(Expr::new(ret, span, event))) };
        lw.fill_fn(id, params, ret, f.rt, locals, Some(body));
        ids.push(id);
    }
    Ok(ids)
}

/// Only the word of a std event crosses the boundary (§11.11).
fn event_value(lw: &Lowerer, v: Expr) -> R<Expr> {
    if lw.m.std_event(v.ty).is_some() { field(lw, v, 0) } else { Ok(v) }
}

/// The `param` inputs of the flow of `shape` with their metadata,
/// and its `Sig` inputs, by name and Core type, made after the ids of
/// [`flow_fns`] ([`FlowMeta`]).
fn param_values(lw: &mut Lowerer, shape: &FlowShape) -> R<(Vec<ParamInput>, Vec<SigInput>)> {
    let (mut params, mut sig_inputs) = (Vec::new(), Vec::new());
    for Input { decl: i, stage, .. } in &shape.inputs {
        let ty = lw.core_ty(i.ty, &[], i.span)?;
        match stage {
            ClockStage::Param => {
                let meta = match &i.meta {
                    Some(InputMeta::Param(p))
                        if matches!(lw.a.knobs[&i.ty].as_ref().unwrap().kind, onsa_sema::def::KnobKind::Leaf(_)) =>
                    {
                        Some(ParamInputMeta::Param(crate::params::bind(p, |d| {
                            lw.const_id(d, Vec::new(), lw.a.def(d).span).map(Some)
                        })?))
                    }
                    Some(InputMeta::Host(k)) => Some(ParamInputMeta::Host(*k)),
                    Some(InputMeta::Param(_)) | None => None,
                };
                params.push((i.name.clone(), ty, meta));
            }
            &ClockStage::SAMPLE => sig_inputs.push((i.name.clone(), ty)),
            ClockStage::Init | ClockStage::Event(_) | ClockStage::Tick(_) => {}
        }
    }
    Ok((params, sig_inputs))
}

/// The functions of the flow of `shape` (§11.4, §11.6): those of the phases
/// and the stages, with the check of the hoisted fields they write and read
/// ([`hoist::checked`]); `process`, `process_inplace` and `render`; and
/// `params_default` of `defaults`.
fn generate<'b>(
    lw: &mut Lowerer<'b>,
    shape: &FlowShape,
    info: &'b FlowInfo,
    fns: &FlowFns,
    sig_inputs: &[SigInput],
    defaults: Option<Vec<(CTy, &ParamInputMeta<Params>)>>,
) -> R<Option<(Option<ProcessView>, ProcessView)>> {
    hoist::checked(lw, info, |lw| {
        gen_init(lw, shape, info, fns)?;
        gen_reset(lw, shape, info, fns)?;
        gen_ctl(lw, shape, info, fns)?;
        let events = info.events.iter().map(|p| ClockStage::Event(p.src));
        for s in [ClockStage::SAMPLE].into_iter().chain(info.stages.iter().copied()).chain(events) {
            gen_stage(lw, shape, info, fns, s)?;
        }
        Ok(())
    })?;
    let views = if fns.process.is_some() {
        let views = gen_process(lw, shape, info, fns, sig_inputs)?;
        gen_process_inplace(lw, shape, info, fns)?;
        gen_render(lw, shape, info, fns)?;
        Some(views)
    } else {
        None
    };
    gen_params_default(lw, shape, info, fns, defaults)?;
    Ok(views)
}

/// The `Option` of an event given out or none (§11.11).
fn event_option(a: &onsa_sema::Analysis, span: Span) -> R<onsa_sema::lang::LangEnum> {
    let l = &a.modules.lang;
    l.option().and_then(|d| l.of(d)).ok_or_else(|| internal(span, "an event with no `Option`"))
}

/// The name of an item the lowering of the flow `base` makes that is no
/// name of §11.6 (`ctl`, `tick`, `tick_<n>`, `ev_<k>`, `params_default`,
/// `reset_kept`, the `State` of the replicas of a `par`): `<base>.__<part>`,
/// of a part no name written has (§2.3: no `_` first, no `__`).
pub(crate) fn generated_name(base: &str, part: &str) -> String {
    format!("{base}.{}{part}", crate::names::GEN)
}

fn push_fn(lw: &mut Lowerer, name: String, rt: bool, span: Span) -> FnId {
    let id = FnId(lw.m.fns.len() as u32);
    lw.m.fns.push(FnDef {
        name,
        params: Vec::new(),
        ret: Types::UNIT,
        sret: false,
        rt,
        locals: Vec::new(),
        body: None,
        span,
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        env: 0,
        wrapper: false,
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    id
}
