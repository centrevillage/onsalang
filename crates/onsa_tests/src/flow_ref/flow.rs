//! One instance of a flow (§11.2, §11.3, §11.6): the clock of each `let`, and the two entries `init` and `process`.
//! The clock of a `let` says when its value is made again: a `let` of a constant or of `init` once, at `init`; of `param`
//! once for each `process` call, a call of 0 frames too; of `sample` for each frame. A `let` of a faster clock reads the
//! latest value of a slower one. The `let`s of a stage run in the order they are written (§11.2), the stages of a frame
//! in the order of the clocks, and `e at k` has the clock `k` but not another value (§11.3). S-1196: a tickless value
//! alone is made at the stage its values decide, `at` seen through, and the clock `k` is what a condition on it is decided by (S-1166);
//! a value of a tick keeps the clock `k`. The parts of a `let` that are of a slower clock than the `let` are made by the
//! slower stage (`hoist.rs`, §11.3: "各式を、部分式も含めて、その値と評価されるかどうかが決まる最も遅い段で評価する"), whether the value is
//! read or not, so a panic of a `param` part is a panic of the `param` stage of a call of 0 frames too. The delays (`state.rs`) are in the `sample` stage, and
//! the second phase of each frame stores what they save, after the stage and before `tick` goes up. The instances of
//! flows (`Inst`), `reset` (`Instance::reset`) and `render` are here too. A panic of a value of the clock
//! of a constant is E0419 in the spec (compile time, §11.3): the evaluator makes it at `init` and gives the panic of
//! `init`; the entry of the comparison (W7-19) reads it as an error of the compile time. The index of a `par` is of that
//! clock too. The evaluator counts no steps of the compile time (`never.rs`).

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use onsa_diag::Span;
use onsa_sema::def::FlowDef;
use onsa_sema::flow_names::{Delay, FlowBuiltin};
use onsa_sema::{DefId, LocalId, Target};
use onsa_syntax::ast::{CallKind, ExprId, ExprKind, PatId, StmtKind};

use super::chain::Gate;
use super::expr::{Frame, Hoisted, Stop};
use super::hoist::{pre, run_plan, source_clock};
use super::host::FnHost;
use super::rate::{Conds, Level, chain_of, components, derived, levels, on_tick, ring_clock, slow_ticks};
use super::reread::Stages;
use super::scalar::{Fault, PanicKind};
use super::sema_view::{Body, Called, Stage, View, clock_stage, input_clock, inputs_at, inputs_in, output_stage};
use super::stage::{block_lets, has_state, holds_lets, kids_in, seen_of, stage_of, with_index};
use super::state::{InstState, Run};
use super::value::Value;

/// When a value is made: once for good (a constant), at `init`, for each `process` call (`param`), for each tick of a ratio `2^r` of the `sample` of the
/// body (`Tick(0)` is `sample`, `Tick(-2)` is `sample / 4`, §11.9). The order is that of §11.3 (a constant < `init` < `param` < `sample / N` <
/// `sample` < `sample * N`): the order of the derive is that of the variants, and of `r`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Clock {
    Const,
    Init,
    Param,
    /// The events of a source (§11.11, W7-11 U2): below every tick, above `param`. Two sources are not ordered (E0815): the number says which, not when.
    Event(u32),
    Tick(i32),
}

impl Clock {
    /// The `sample` of the body: a const of the type (as [`Stage::Sample`]).
    #[allow(non_upper_case_globals)]
    pub const Sample: Clock = Clock::Tick(0);
    /// The clock of `sample_tick()` (§11.4): that of the place that reads it, so it is below every tick, and a `let` of it alone is rooted at `sample`.
    pub(super) const AMBIENT: Clock = Clock::Tick(i32::MIN);

    /// The clock of a `let`, or of the output, whose expression has this one (§11.4: the lower bound of a tick is the `sample` of the body).
    pub(super) fn rooted(self) -> Clock {
        if self == Clock::AMBIENT { Clock::Sample } else { self }
    }
}

/// What a name stands for in the clocks (S-1196, §11.3): the *stage* its value is made in (a tickless value alone is made
/// at the stage its values decide, whatever clock `at` gave it) and the clock it is *read* at (the clock `at` gave it, which a condition
/// on it is decided by, S-1166). The read clock is `None` for a derived clock (`p at (sample / 4)`), which this evaluator has not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Seen {
    pub stage: Clock,
    pub read: Option<Clock>,
    /// An input that its call reads at a slower stage than it is declared at (S-1286, `reread::stages_of`).
    pub rewritten: bool,
    /// The name of a let of a nested block (`stage::block_lets`): it has a value where its block is evaluated, not in the stages before.
    pub in_block: bool,
}

impl Seen {
    /// A name whose stage and clock are the same.
    pub(super) fn both(c: Clock) -> Seen {
        Seen { stage: c, read: Some(c), rewritten: false, in_block: false }
    }

    /// The clock the name is read at; a derived clock is one the evaluator has not.
    pub(super) fn read_at(self) -> Result<Clock, Fault> {
        self.read.ok_or(Fault::Unavailable("a clock the evaluator has not"))
    }
}

pub(super) type Known = HashMap<LocalId, Seen>;

/// The clock of an expression of two operands: the faster, as §11.3 has it. The events of two sources have no order (E0815 of the check,
/// §11.11, so the evaluator is never given an expression that holds both), and the larger source stands for them; the result is `Some` always.
pub fn join(a: Clock, b: Clock) -> Option<Clock> {
    Some(match (a, b) {
        // `sample_tick()` has the clock of the place that reads it (§11.4): with an event it is that event's (§11.11).
        (Clock::AMBIENT, e @ Clock::Event(_)) | (e @ Clock::Event(_), Clock::AMBIENT) => e,
        _ => a.max(b),
    })
}

impl From<Stage> for Clock {
    fn from(s: Stage) -> Clock {
        match s {
            Stage::Init => Clock::Init,
            Stage::Param => Clock::Param,
            Stage::Event(k) => Clock::Event(k),
            Stage::Tick(r) => Clock::Tick(r),
        }
    }
}

impl Clock {
    /// Is a value of this clock made in `stage` of a call (the one place that says which stage runs which clock)? The `sample` stage makes the
    /// values of `sample * N` too: they are read there (§11.9).
    pub fn runs_at(self, stage: Stage) -> bool {
        match (stage, self) {
            (Stage::Init, _) => self <= Clock::Init,
            (Stage::Param, _) => self == Clock::Param,
            (Stage::Event(k), _) => self == Clock::Event(k),
            (Stage::Sample, Clock::Tick(r)) => r >= 0,
            (Stage::Tick(r), _) => self == Clock::Tick(r),
        }
    }
}

/// The time an instance runs in: its sample rate, the frames of the outermost instance since `init` as its rate counts them (the time of §11.4 that
/// `sample_tick()` reads, which goes round at 2^32), and the counter of its grid (§11.9: the frames it has run, which a `when~` counts apart from the time).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Ctx {
    pub sample_rate: f32,
    pub tick: u32,
    /// The digits over the counter: how many times it has gone round (§11.4 keeps them for `.down~(N)`, whose counter is 1/N of its caller's whole one).
    pub rounds: u32,
    /// The counter of the grid, which the ticks slower than `sample` are on (`rate::on_tick`): the time but in a `when~`, where it counts the frames the part ran (§11.9, §11.10, S-1129 (1), S-1217).
    pub grid: u64,
}

impl Ctx {
    /// The time at the sample rate `sample_rate` and the counter `total`, the digits over the `U32` included, and the grid of the same count.
    pub(super) fn at(sample_rate: f32, total: u64) -> Ctx {
        Ctx { sample_rate, tick: total as u32, rounds: (total >> 32) as u32, grid: total }
    }

    /// The same time on the grid of the count `grid`.
    pub(super) fn with_grid(self, grid: u64) -> Ctx {
        Ctx { grid, ..self }
    }

    /// The counter with the digits over it.
    pub(super) fn total(self) -> u64 {
        u64::from(self.rounds) << 32 | u64::from(self.tick)
    }
}

/// What the local `l` has in the clocks where a name or a `^name` of it is read: the one judgment of `clock_of`, `stage::stage_of` and `rate::entering` (D-15). A `^name` has what the `let` it reads has (§11.3, S-1249: "`^名前` で読む `let` …
/// のクロックは、読む側の式のクロックを決める"), so a name and a `^name` of a local are the same here, and one that has a stage and no clock to read at (a derived clock, `Seen::read`) is `Unavailable` to both.
/// `known` has every `let` and input (`Inst::steps` clocks the `let`s that a step reads, a `^name` too, before it; `ring_clock` puts the names of a loop in `known` with `Const` while it clocks the loop: they enter nothing). What it lacks is the binding of an
/// arm inside `root` when `root` is clocked whole (its clock is that of the object and the guards, which `root` holds as operands, so it adds nothing to the join; a part of `root` that is clocked on its own gets the clock of the binding from
/// `kids`, as `reads_of_events` does, and so do the arms of a `match` that `clock_of` clocks). Any other local without a clock is an internal error.
pub(super) fn seen_local(body: &Body, known: &Known, root: ExprId, l: LocalId) -> Result<Seen, Fault> {
    match known.get(&l) {
        Some(seen) => Ok(*seen),
        None if body.bound_within(l, root) => Ok(Seen::both(Clock::Const)),
        None => Err(Fault::Internal("a local with no clock")),
    }
}

/// The clock of `e` (the clock it is *read* at, §11.3: `e at k` has the clock `k`; a condition on it is decided by this clock, S-1166): the
/// fastest of the names in it. The stage it is made in is [`super::stage::stage_of`], which sees through `at` for a value of the
/// tickless clocks alone (S-1196). A name has the clock its local has so far
/// (`known`); one that `known` has not must be bound inside `root`, the expression being clocked (an arm of a `match`),
/// and has no clock of its own: bound anywhere else is an internal error. A constant has none, a delay or an instance
/// ticks with the `sample` of the body (§11.4: the first argument of a delay is at `sample`, or `^name`, which has no clock of
/// its own and is read as `sample`, §11.3; a constant or a `param` one is E0813; a delay of an event value ticks at the events of
/// that value, §11.11), and `e at k` has the clock `k` (§11.3).
///
/// A question is one call of this from outside (see [`Asked`]).
pub(super) fn clock_of(body: &Body, known: &Known, root: ExprId, e: ExprId) -> Result<Clock, Fault> {
    clock_in(&mut Asked::default(), body, known, root, e)
}

/// What a question has worked out. A question is one call of `clock_of`, `stage_of`, `kids`, `cond_clock` or `seen_of` from outside; below it the clock and the stage of the same expression are asked again and again (a `match` is clocked by its `kids`,
/// which clock its object, and the object is in the stage of the `match` it is the object of), so each is worked out once. The key is the expression and the names of `known` that are bound inside `root`: `stage_of` walks the arm of a `match` with the
/// names of the outside only (an arm binding is a constant there, `seen_local`) and `kids` gives it the clock of the object, so one expression has two answers in one question.
#[derive(Default)]
pub(super) struct Asked {
    clocks: HashMap<(ExprId, Vec<LocalId>), Clock>,
    pub(super) stages: HashMap<(ExprId, Vec<LocalId>), Clock>,
}

impl Asked {
    /// The names of `known` that are bound inside `root` (the arms and the indices the walk has gone through).
    pub(super) fn scope(body: &Body, known: &Known, root: ExprId) -> Vec<LocalId> {
        // A name or a literal binds nothing: no walk of every local for each `let l5 = l4` of a long body.
        if matches!(body.ast.expr(root).kind, ExprKind::Path(_) | ExprKind::Lit(_)) {
            return Vec::new();
        }
        let mut inside: Vec<LocalId> = known.keys().copied().filter(|l| body.bound_within(*l, root)).collect();
        inside.sort_unstable();
        inside
    }
}

/// [`clock_of`] in the question `asked`.
pub(super) fn clock_in(asked: &mut Asked, body: &Body, known: &Known, root: ExprId, e: ExprId) -> Result<Clock, Fault> {
    let key = (e, Asked::scope(body, known, root));
    if let Some(clock) = asked.clocks.get(&key) {
        return Ok(*clock);
    }
    let clock = clock_of_new(asked, body, known, root, e)?;
    asked.clocks.insert(key, clock);
    Ok(clock)
}

fn clock_of_new(asked: &mut Asked, body: &Body, known: &Known, root: ExprId, e: ExprId) -> Result<Clock, Fault> {
    match &body.ast.expr(e).kind {
        ExprKind::Call { kind, args, .. } if matches!(kind, CallKind::Flow) || body.time_call(e) => {
            // A chain of `.down~` and `.up~` has the clock of its head's output rebased by the sum of its ratios (§11.9): the output's `2^m` times `2^r`.
            if let Some(chain) = chain_of(body, e)? {
                return match body.called(chain.head)? {
                    Called::Flow(def) => match output_stage(body.view.flow(def)?)? {
                        Stage::Tick(m) => Ok(Clock::Tick(m + chain.sum())),
                        // The events a call gives are those of its head, whatever modifier is on it (a boundary does not move them, `rate::levels`).
                        Stage::Event(_) => Ok(super::events::call_src(chain.head)),
                        _ => Err(Fault::Unavailable("a chain whose head is not an instance with an output at a tick")),
                    },
                    // §11.10: a chain on a delay ticks at K, the clock of its first argument (it takes no `.down~`/`.up~`, E0812, so P = W = K).
                    Called::Builtin(FlowBuiltin::Delay(_)) => clock_in(asked, body, known, root, chain.head),
                    Called::Builtin(_) => Err(Fault::Internal("a chain whose head is not a call of a flow or a delay")),
                };
            }
            Ok(match body.called(e)? {
                Called::Builtin(FlowBuiltin::SampleRate) => Clock::Init,
                Called::Builtin(FlowBuiltin::SampleTick) => Clock::AMBIENT,
                // §11.4: the clock of a delay is that of its first argument, a tick (`^name` and a tickless clock are read as `sample`, §11.3).
                Called::Builtin(FlowBuiltin::Delay(_)) => {
                    let first = args.get(Delay::SAVED).ok_or(Fault::Internal("a delay with no argument"))?;
                    match clock_in(asked, body, known, root, first.expr)? {
                        c @ Clock::Tick(_) => c.rooted(),
                        c @ Clock::Event(_) => c,
                        _ => Clock::Sample,
                    }
                }
                Called::Flow(def) => match output_stage(body.view.flow(def)?)? {
                    Stage::Event(_) => super::events::call_src(e),
                    s => s.into(),
                },
            })
        }
        // The body is clocked with the index of the `par` (`with_index`).
        ExprKind::Par { var, body: inner, .. } => {
            clock_in(asked, body, &with_index(body, known, var.span)?, root, *inner)
        }
        ExprKind::At { expr, clock } => {
            clock_in(asked, body, known, root, *expr)?;
            match &clock.ratio {
                Some(r) => derived(body, r).map(Clock::Tick),
                None => clock_stage(&clock.name.name)
                    .map(Clock::from)
                    .ok_or(Fault::Unavailable("a clock the evaluator has not")),
            }
        }
        // `^name` has the clock of the `let` it reads (§11.3: it decides the clock of the reader; a name of an event is read at the events of that name, `prev~(^d)` ticks when `d` gives one, §11.11).
        ExprKind::Feedback(_) => match body.target(e) {
            Ok(Target::Local(l)) => seen_local(body, known, root, *l)?.read_at(),
            _ => Ok(Clock::Const),
        },
        ExprKind::Path(_) | ExprKind::Field { .. } if body.names(e) => match body.target(e)? {
            Target::Local(l) => seen_local(body, known, root, *l)?.read_at(),
            _ => Ok(Clock::Const),
        },
        // The arms read the bindings with the clock they have (`kids`): one that a delay holds (`prev~(v)` of an object of an event) is of that clock, not of `sample`, which a delay of a tickless value is.
        ExprKind::Match { .. } => {
            kids_in(asked, body, known, root, e, Clock::Const)?.into_iter().try_fold(Clock::Const, |c, kid| {
                join(c, clock_in(asked, body, &kid.known, root, kid.expr)?)
                    .ok_or(Fault::Internal("clocks that do not join"))
            })
        }
        _ => body.ast.value_exprs(e).into_iter().try_fold(Clock::Const, |c, x| {
            join(c, clock_in(asked, body, known, root, x)?).ok_or(Fault::Internal("clocks that do not join"))
        }),
    }
}

/// The clocks of the `lets` of a body (`block` is `None`) or of a block of it (the expression they are in) (§11.2, §11.3), the ones that others read first (`components`): one that no loop goes through has the clock its operands give, a loop the
/// clock of what enters it from outside when that is a tick slower than `sample` (`ring_clock`), the same for all its lets. The lets of the blocks of a right side are clocked before it (`stage::block_lets`).
pub(super) fn clock_lets(
    body: &Body,
    known: &mut Known,
    lets: &[(PatId, ExprId)],
    block: Option<ExprId>,
    guard: Clock,
) -> Result<Vec<Seen>, (ExprId, Fault)> {
    let in_block = block.is_some();
    let mut seen = vec![Seen::both(Clock::Const); lets.len()];
    for (members, looped) in components(body, lets).map_err(|f| (lets[0].1, f))? {
        // A name of a loop enters nothing: its `^name`s are read before its clock is worked out.
        if looped {
            for &i in &members {
                let names = body.pat_locals(lets[i].0).map_err(|f| (lets[i].1, f))?;
                known.extend(names.into_iter().map(|l| (l, Seen { in_block, ..Seen::both(Clock::Const) })));
            }
        }
        for &i in &members {
            let init = lets[i].1;
            block_lets(body, known, block.unwrap_or(init), init, guard).map_err(|f| (init, f))?;
        }
        let ring =
            if looped { ring_clock(body, known, lets, &members).map_err(|f| (lets[members[0]].1, f))? } else { None };
        for &i in &members {
            let (pat, init) = lets[i];
            let own = seen_of(body, known, block.unwrap_or(init), init).map_err(|f| (init, f))?;
            // A step of a loop that gives events of its own (a call of a maker) keeps its source: two makers in one loop (`let a = f~(prev~(^b))`, `let b = g~(a)`) have no one clock (the events of two sources do not join, E0815 where an expression holds both), so the step keeps its own.
            let clock = match ring {
                Some(c) if !matches!((c, own.stage), (Clock::Event(_), Clock::Event(_))) => Seen::both(c),
                _ => own,
            };
            // S-1119: the locals the pattern binds (a `let` taken apart) have the clock of the whole right side, as the interpreter has it.
            let clock = Seen { in_block, ..clock };
            known.extend(body.pat_locals(pat).map_err(|f| (init, f))?.into_iter().map(|l| (l, clock)));
            seen[i] = clock;
        }
        // The lets of the blocks of a loop that read a name of it were clocked before it had its clocks (with `Const` for the name): again.
        if looped {
            for &i in &members {
                let init = lets[i].1;
                block_lets(body, known, block.unwrap_or(init), init, guard).map_err(|f| (init, f))?;
            }
        }
    }
    Ok(seen)
}

/// A `let` of the body, or (no pattern) its last expression, the output; and when its value is made.
#[derive(Debug)]
pub(super) struct Step {
    pub(super) pat: Option<PatId>,
    pub(super) init: ExprId,
    pub(super) clock: Clock,
    /// The clocks of the locals of the body (`hoist::pre` reads the clocks of the parts of `init` by them; a `^name` reads one below the step).
    pub(super) known: Rc<Known>,
    /// Does `init` hold a call of an instance or a delay, or a let of a block: the work and the lets they have in a stage that is not the step's are done where they are written (S-1233, S-1513).
    pub(super) calls: bool,
    /// The output of a flow that gives events: its value is an `Option` and a `Some` is an event it gives (`events::emit`).
    pub(super) emits: bool,
}

/// What is the same at each call of a flow: its steps, the ticks slower than `sample` its stages are of, and the clock of the condition of each `reset_if~` (`rate::slow_ticks`).
#[derive(Clone)]
pub(super) struct Plan {
    pub(super) steps: Rc<[Step]>,
    pub(super) slow: Rc<[i32]>,
    pub(super) conds: Conds,
    /// The stages of the inputs of each instance the body calls, by the head of the call (`reread::stages_of`, made by `rate::slow_ticks`).
    pub(super) keys: Keys,
    /// The plans of the stages that walk the steps (`plan::stage_plan`), made when asked.
    pub(super) stages: super::plan::Stages,
}

/// The plans made so far for a tree of instances, one for each flow and set of stages of its inputs (S-1286): the clocks of a body are the same at each call that gives its inputs the same stages.
pub(super) type Plans = Rc<RefCell<HashMap<(DefId, Stages), Plan>>>;

/// The stages of the inputs of the instances a body calls, by the head of the call.
pub(super) type Keys = Rc<HashMap<ExprId, Stages>>;

/// What an instance of a flow keeps between its entries, with no lifetime: one a flow calls is kept whole in the state of
/// its caller (`InstState::children`), the outermost in an [`Instance`]; the entry `enter` is the same.
#[derive(Debug)]
pub struct Inst {
    pub(super) def: DefId,
    /// The stages its caller reads its inputs in (S-1286): the key of its plan.
    pub(super) stages: Stages,
    pub(super) steps: Rc<[Step]>,
    /// The ticks slower than `sample` that its stages are of (the larger N first).
    pub(super) slow: Rc<[i32]>,
    /// The parts of the chain of modifiers it is the head of, the head first (`rate::levels`; the head alone for a call with none, which runs at the time of its caller).
    pub(super) levels: Rc<[Level]>,
    /// The time of its caller and the stage of it that this instance last ran the stages of (`Frame::run_unit`): each stage of it runs once for each, whoever asks first.
    pub(super) done: Option<(u64, Stage)>,
    /// The elements of the outputs of the runs of the last frame of each `.up~(N)` boundary of the chain, in the order of time (the burst the part gives, `Frame::level_out`), by the part.
    pub(super) bursts: Vec<Vec<Value>>,
    /// The argument of each input of the head that the caller reads at the clock of the call and does not gather, as of the last frame it was made in (`Frame::feed`).
    pub(super) fed: Vec<Value>,
    /// What each `when~` of the chain keeps, by the part it makes (`Frame::run_when`).
    pub(super) whens: Vec<Option<Gate>>,
    locals: HashMap<LocalId, Value>,
    /// The parts of the body that a slower stage made (`Frame::hoisted`).
    hoisted: Hoisted,
    pub(super) out: Value,
    /// The event an entry of this instance gave (§11.11), taken by whoever ran the entry (`Frame::fire_emitted`).
    pub(super) emitted: Vec<Value>,
    pub(super) state: InstState,
    /// The bindings in scope when the call made this instance, including the index of each enclosing `par`.
    pub(super) scope: Vec<(LocalId, Value)>,
}

/// The stage of a call a panic came from (§9.2, §11.6): its `init`, the start of a `process` (the lengths of the columns are
/// compared there, before any state moves), the `param` stage of a `process` (whatever its frames), or the frame `n` of
/// it, counted from 0 in that `process`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PanicAt {
    Init,
    Start,
    Param,
    Sample(usize),
}

impl PanicAt {
    /// The stage of the flow it is (`None` is the start of a `process`, before any stage of a flow runs), whichever frame.
    pub fn stage(self) -> Option<Stage> {
        match self {
            PanicAt::Init => Some(Stage::Init),
            PanicAt::Start => None,
            PanicAt::Param => Some(Stage::Param),
            PanicAt::Sample(_) => Some(Stage::Sample),
        }
    }
}

/// The stage of the code written at `at` (§11.3): that of the clock of the part of a `let` (or the output) of a flow it is
/// within that a slower stage makes (`hoist::part_clock`), else of the `let`, a constant's as `init`'s. `None` where no flow
/// has it (the call a test makes, whose panic is the start of a `process`).
/// Follow the calls from outside in: the same expression may be made at different stages (§11.3).
pub fn stage_at(view: View, at: Span, callers: &[Span]) -> Option<Stage> {
    let plans = Plans::default();
    let mut stages = Stages::default();
    let containing = |place: Span| {
        view.flows().into_iter().find_map(|def| {
            let body = view.body(def).ok()?;
            let s = body.ast.expr(view.flow(def).ok()?.body).span;
            (s.file == place.file && s.start <= place.start && place.end <= s.end).then_some(body)
        })
    };
    for body_call in callers.iter().rev() {
        let Some(body) = containing(*body_call) else { continue };
        let plan = Inst::planned(view, body.def, &stages, &plans).ok()?;
        if let Some((_, key)) = plan.keys.iter().find(|(e, _)| body.ast.expr(**e).span == *body_call) {
            stages = key.clone();
        }
    }
    containing(at).and_then(|body| {
        let me = Inst::planned(view, body.def, &stages, &plans).ok()?;
        let within = |e: ExprId| {
            let s = body.ast.expr(e).span;
            s.file == at.file && s.start <= at.start && at.end <= s.end
        };
        let step = me.steps.iter().find(|s| within(s.init))?;
        let clock = super::hoist::part_clock(&body, &step.known, step.init, at).ok()?.unwrap_or(step.clock);
        Some(match clock {
            Clock::Const | Clock::Init => Stage::Init,
            Clock::Param => Stage::Param,
            Clock::Event(_) | Clock::Tick(_) => Stage::Sample,
        })
    })
}

/// What a call of the entries gives (§11.6, the memo's `Outcome`): the outputs, or the panic with the stage and the
/// expression it is at. An unavailable form and an internal error are not an outcome of the program: they stay `Stop`s.
#[derive(Debug)]
pub enum Outcome {
    Ok(Vec<Value>),
    Panic { at: PanicAt, stop: Stop },
}

impl Outcome {
    /// The outcome of a call that gave `r`: a panic at its stage is an outcome, any other fault is the error it is.
    fn of(r: Result<Vec<Value>, (PanicAt, Stop)>) -> Result<Outcome, Stop> {
        match r {
            Ok(outs) => Ok(Outcome::Ok(outs)),
            Err((at, stop)) if matches!(stop.fault, Fault::Panic(_)) => Ok(Outcome::Panic { at, stop }),
            Err((_, stop)) => Err(stop),
        }
    }
}

/// An event the outermost flow gave: the frame and the value.
pub type EventOut = (usize, Value);

/// The events a `process` is given at its outermost flow (`Instance::process_events`), and the ones the flow gave.
#[derive(Default)]
struct Events {
    given: Vec<(usize, String, Value)>,
    took: RefCell<Vec<(usize, Value)>>,
}

/// What a call of `render` is given (§11.6): the inputs of `init` and of `param` by name, the columns of the `sample`
/// inputs, and the frames of a flow that has none of them.
#[derive(Clone, Copy, Default)]
pub struct Call<'c> {
    pub config: &'c [(&'c str, Value)],
    pub params: &'c [(&'c str, Value)],
    pub inputs: &'c [(&'c str, &'c [Value])],
    pub frames: Option<usize>,
}

/// One instance of a flow, the outermost: the time it runs in is its own, and the instances it calls read it.
pub struct Instance<'a> {
    body: Body<'a>,
    decl: &'a FlowDef,
    pub(super) me: Inst,
    plans: Plans,
    /// The time the instance runs in: `sample_tick()` reads it, and `reset` makes it 0.
    pub ctx: Ctx,
    /// The places of the tree held so far (`Run::used`), which a call goes on from: the limit is the tree's, not a call's.
    used: usize,
    /// What `reset` could not do (the names of the events back to `T.default()`): the next `process` gives it.
    reset_failed: Option<Stop>,
}

/// The inputs of `decl` at `stage` and the `names` given: an input left out, one added and one of another clock are
/// internal errors (§11.6 decides the number), a call of 0 frames too.
fn check<'n>(
    at: Span,
    (decl, stages): (&FlowDef, &[Option<Clock>]),
    stage: Stage,
    names: impl Iterator<Item = &'n str> + Clone,
) -> Result<(), Stop> {
    let wrong = |what| Stop { fault: Fault::Internal(what), at };
    let mine = inputs_in(decl, stages, stage).map_err(|fault| Stop { fault, at })?;
    if names.clone().count() != mine.len() {
        return Err(wrong("the inputs given are not the inputs of the clock"));
    }
    match mine.iter().all(|i| names.clone().any(|n| n == i.name)) {
        true => Ok(()),
        false => Err(wrong("an input that was not given")),
    }
}

/// The inputs of `decl` that are at `stage`, bound to their values in `given` by name (checked by [`check`]).
fn give<V: std::borrow::Borrow<Value>>(
    f: &mut Frame,
    (decl, stages): (&FlowDef, &[Option<Clock>]),
    stage: Stage,
    given: &[(&str, V)],
) -> Result<(), Stop> {
    let at = f.body.ast.expr(decl.body).span;
    check(at, (decl, stages), stage, given.iter().map(|(n, _)| *n))?;
    let wrong = |what| Stop { fault: Fault::Internal(what), at };
    for i in inputs_in(decl, stages, stage).map_err(|fault| Stop { fault, at })? {
        let (_, v) = given.iter().find(|(n, _)| *n == i.name).ok_or(wrong("an input that was not given"))?;
        f.locals.insert(f.body.input(&i.name).ok_or(wrong("an input with no local"))?, v.borrow().clone());
    }
    Ok(())
}

/// The steps the clocks of `at` run, in the order they are written (the output is a step too, the last). A step of a faster clock
/// is not run, but the parts of it that this stage makes are (`hoist::pre`, in the order of the steps: a `let` of `param` that the
/// part reads is made before it), and so is a step of a slower clock that holds a call (S-1233, S-1206, S-1159, S-1128: the work a call has in this stage is done where
/// the call is written, whether its output is read here or not, so there is one walk of the body for a stage and the stage is its argument).
// S-1093 (1): a `let` and the output expression of a stage are evaluated whether or not a value is read from them (so one that
// panics does, in a branch not taken too, and the output of `param` or `init` in a call of 0 frames too).
pub(super) fn stage(f: &mut Frame, steps: &[Step], out: &mut Value, at: Stage) -> Result<(), Stop> {
    for s in steps {
        // Where a call that an expression of the step reads is written (`read_call` makes the arguments the call gathers there).
        f.run.iter_mut().for_each(|run| run.step = Some((s.known.clone(), s.init)));
        if s.clock.runs_at(at) {
            // S-1513: the calls in a let of a faster stage than the value of its block have work here that the evaluation of the value does not reach.
            // A step that gives the events of the stage has the walk of its arguments for that (`source`).
            let source = matches!(at, Stage::Event(_)) && source_clock(&f.body, s.init) == Some(s.clock);
            if s.calls && !source && at != Stage::Sample && holds_lets(&f.body, s.init) {
                pre(f, &s.known, s.init, s.init, at)?;
            }
            if source {
                run_plan(f, &s.known, (s.init, s.init), (s.clock, true))?;
            }
            match s.pat {
                Some(pat) => f.bind(pat, s.init)?,
                None if s.emits => {
                    let v = f.eval(s.init)?;
                    f.emit(&v);
                }
                None => *out = f.eval(s.init)?,
            }
        } else if s.clock > Clock::from(at) || s.calls {
            pre(f, &s.known, s.init, s.init, at)?;
        }
    }
    f.run.iter_mut().for_each(|run| run.step = None);
    Ok(())
}

/// One entry of `inst` in its frame `f` (the time is `f.run.ctx`): the inputs of the stage `at` (`given`, by name), its
/// `let`s, then what the stage has besides: at `init` the nodes (the delays, the instances it calls), for any other stage the stage of the instances it calls that runs in it
/// (in the walk, §11.9, S-1088, at `param` also the `param` stage of those, a call of 0 frames too), and for a tick the second phase of the delays (§11.4), whose saves are stored at once.
pub(super) fn enter<V: std::borrow::Borrow<Value>>(
    f: &mut Frame,
    inst: &mut Inst,
    decl: &FlowDef,
    at: Stage,
    given: &[(&str, V)],
) -> Result<(), Stop> {
    give(f, (decl, &inst.stages), at, given)?;
    f.run.as_mut().iter_mut().for_each(|run| {
        run.stage = at;
        if matches!(at, Stage::Event(_)) {
            run.serial = super::events::next_serial();
        }
        run.gathered.clear();
        run.steps = Some(inst.steps.clone());
    });
    f.decided = Default::default();
    stage(f, &inst.steps, &mut inst.out, at)?;
    let whole = f.body.ast.expr(decl.body).span;
    let done = enter_end(f, inst, decl, at, whole);
    // What the entry gave: the event, which is the value of the output from now (§11.11), and the value an event stage of the caller's own made (`Frame::fire`).
    if let Some(run) = f.run.as_mut() {
        if let Some(p) = run.emitted.last().cloned() {
            inst.out = p;
            inst.emitted.append(&mut run.emitted);
        }
        if let Some(v) = run.set_out.take() {
            inst.out = v;
        }
    }
    done
}

fn enter_end(f: &mut Frame, inst: &mut Inst, decl: &FlowDef, at: Stage, whole: Span) -> Result<(), Stop> {
    match at {
        // The nodes of `init` and the stages of the instances are made and run by the walk (`Frame::work_of`); what is left is the forms the evaluator has not.
        Stage::Init => {
            f.check_forms(&inst.steps.iter().map(|s| s.init).collect::<Vec<_>>())?;
            f.finish_cells()?;
            f.default_events(&inst.steps, decl, &mut inst.out)?;
            f.commit(whole)
        }
        // The parts that read a `^name` and that this stage makes are made at its end (S-1244).
        Stage::Param => f.commit(whole),
        _ => {
            if let Stage::Tick(r) = at {
                f.save_gathers(whole, r)?;
            }
            f.commit(whole)
        }
    }
}

/// A frame of the outermost instance `inst` at the time of its frame `f` (§11.9): the stages of the slower ticks that the time is on, the larger N first (S-578, S-1079), then
/// `sample` with its inputs (`given`, by name). A tick of ratio `2^-k` is on when the counter of the instance is a multiple of `2^k`, the first
/// frame included, whatever the calls of `process` are (§11.9, §13.4). The instances it calls run theirs in the stages of this one (`Frame::work_of`).
pub(super) fn run_frame<V: std::borrow::Borrow<Value>>(
    f: &mut Frame,
    inst: &mut Inst,
    decl: &FlowDef,
    given: &[(&str, V)],
) -> Result<(), Stop> {
    let time = f.run.as_ref().map(|run| run.ctx);
    for r in inst.slow.clone().iter().filter(|r| time.is_none_or(|ctx| on_tick(ctx, **r))) {
        enter(f, inst, decl, Stage::Tick(*r), &[] as &[(&str, Value)])?;
    }
    enter(f, inst, decl, Stage::Sample, given)
}

impl Inst {
    /// The plan of the flow `def` for the stages `stages` of its inputs (one for each in `plans`, made at the first instance).
    pub(super) fn planned(view: View, def: DefId, stages: &Stages, plans: &Plans) -> Result<Plan, Stop> {
        let known = plans.borrow().get(&(def, stages.clone())).cloned();
        if let Some(plan) = known {
            return Ok(plan);
        }
        let unavailable = |fault| Stop { fault, at: view.name_span(def) };
        let (body, decl) = (view.body(def).map_err(unavailable)?, view.flow(def).map_err(unavailable)?);
        let steps = Inst::steps(&body, decl, stages)?;
        let (slow, conds, keys) = slow_ticks(view, &body, &steps, plans)?;
        let plan = Plan { slow, conds, keys, steps, stages: Default::default() };
        plans.borrow_mut().insert((def, stages.clone()), plan.clone());
        Ok(plan)
    }

    /// The instance of the flow `def` with its body and declaration, and the plan of the flow.
    pub(super) fn plan<'a>(
        view: View<'a>,
        def: DefId,
        stages: &Stages,
        plans: &Plans,
    ) -> Result<(Inst, Body<'a>, &'a FlowDef), Stop> {
        let unavailable = |fault| Stop { fault, at: view.name_span(def) };
        let (body, decl) = (view.body(def).map_err(unavailable)?, view.flow(def).map_err(unavailable)?);
        let Plan { steps, slow, .. } = Inst::planned(view, def, stages, plans)?;
        let levels = levels(decl, (&slow, stages), &[], &|_| Err(Fault::Internal("a modifier of no chain")), false)
            .map_err(unavailable)?;
        Ok((
            Inst {
                def,
                stages: stages.clone(),
                steps,
                slow,
                bursts: vec![Vec::new(); levels.len()],
                fed: vec![Value::Unit; decl.inputs.len()],
                whens: Vec::new(),
                levels,
                done: None,
                locals: HashMap::new(),
                hoisted: HashMap::new(),
                out: Value::Unit,
                emitted: Vec::new(),
                state: InstState::default(),
                scope: Vec::new(),
            },
            body,
            decl,
        ))
    }

    /// The clock of each `let` and of the output (§11.2), made once, the `let`s that others read before those that read them (`components`): one that no loop goes through has the clock its operands give,
    /// a loop the clock of what enters it from outside when that is a tick slower than `sample` (§11.3, `ring_clock`), the same for all its steps. The output of a tick that `sample_tick()` alone makes is made at that tick.
    fn steps(body: &Body, decl: &FlowDef, stages: &[Option<Clock>]) -> Result<Rc<[Step]>, Stop> {
        let wrong = |e, what| Stop { fault: Fault::Internal(what), at: body.ast.expr(e).span };
        let at = |e| move |fault| Stop { fault, at: body.ast.expr(e).span };
        let ExprKind::Block(b) = &body.ast.expr(decl.body).kind else { return Err(wrong(decl.body, "a body")) };
        let tail = b.tail.ok_or(wrong(decl.body, "a flow with no output expression"))?;
        let mut lets = Vec::new();
        for s in &b.stmts {
            let StmtKind::Let { pat, init, .. } = &body.ast.stmt(*s).kind else {
                return Err(wrong(decl.body, "a statement"));
            };
            lets.push((*pat, *init));
        }
        let mut inputs = Known::new();
        for i in &decl.inputs {
            let n = inputs.len();
            // S-1286: an input a call reads at a slower stage is made there and read at its declared clock.
            let read = input_clock(decl, n).map_err(at(decl.body))?;
            let stage = stages.get(n).copied().flatten();
            inputs.insert(
                body.input(&i.name).ok_or(wrong(decl.body, "an input with no local"))?,
                Seen { stage: stage.unwrap_or(read), read: Some(read), rewritten: stage.is_some(), in_block: false },
            );
        }
        let mut known = inputs.clone();
        let seen = clock_lets(body, &mut known, &lets, None, Clock::Const).map_err(|(e, fault)| at(e)(fault))?;
        // The steps in the order they are written, each with the clocks of the locals before it.
        let (mut known, mut steps) = (inputs, Vec::new());
        for ((pat, init), clock) in lets.iter().zip(seen) {
            known.extend(body.pat_locals(*pat).map_err(at(*init))?.into_iter().map(|l| (l, clock)));
            steps.push(Step {
                pat: Some(*pat),
                init: *init,
                clock: clock.stage,
                known: Rc::default(),
                calls: has_state(body, *init) || holds_lets(body, *init),
                emits: false,
            });
        }
        // The names of the lets of the blocks, with the clocks of all the lets of the body.
        for root in lets.iter().map(|l| l.1).chain([tail]) {
            block_lets(body, &mut known, root, root, Clock::Const).map_err(at(root))?;
        }
        let out = seen_of(body, &known, tail, tail).map_err(at(tail))?;
        let ambient = stage_of(body, &known, tail, tail).map_err(at(tail))? == Clock::AMBIENT;
        let emits = matches!(output_stage(decl).map_err(at(tail))?, Stage::Event(_));
        // The clock of an event output is that of its expression (`at` counted): the events come at its ticks, at each `sample` of the body for the tickless clocks alone (§11.11).
        let clock = match (emits, out.read) {
            (true, Some(c @ (Clock::Tick(_) | Clock::Event(_)))) => c.rooted(),
            (true, _) => Clock::Sample,
            (false, _) => match output_stage(decl).map_err(at(tail))? {
                Stage::Tick(m) if ambient && m < 0 => Clock::Tick(m),
                _ => out.stage,
            },
        };
        // Every step has the clocks of all the locals: a `^name` in the first argument of a delay reads one below it (S-1244); a name is read of the ones before it alone (the check sees to it).
        let every = Rc::new(known);
        steps.iter_mut().for_each(|s| s.known = every.clone());
        let calls = has_state(body, tail) || holds_lets(body, tail);
        steps.push(Step { pat: None, init: tail, clock, known: every, calls, emits });
        Ok(steps.into())
    }

    /// The frame of an evaluation, given the locals and the state (`keep` takes them back), the time and the places held.
    pub(super) fn frame<'b>(
        &mut self,
        body: Body<'b>,
        ctx: Ctx,
        used: usize,
        plans: Plans,
        host: Option<&'b mut dyn FnHost>,
    ) -> Frame<'b> {
        let mut f = Frame::new(body);
        f.locals = std::mem::take(&mut self.locals);
        f.hoisted = std::mem::take(&mut self.hoisted);
        f.run = Some(Run::new(std::mem::take(&mut self.state), ctx, used, (plans, self.stages.clone())));
        f.host = host;
        f
    }

    /// What an evaluation leaves: the latest values of the locals and the state, taken back from its frame.
    pub(super) fn keep(&mut self, f: Frame, at: Span) -> Result<(), Stop> {
        self.state = f.run.ok_or(Stop { fault: Fault::Internal("a frame with no state"), at })?.state;
        self.locals = f.locals;
        self.hoisted = f.hoisted;
        Ok(())
    }
}

impl<'a> Instance<'a> {
    /// The instance of the flow `def` as `init` makes it: `config` has the inputs of `init` (by name), and the `let`s of
    /// a constant or of that clock are made once, with the instances it calls. Call it on a thread of a large stack.
    pub fn init<'h>(
        view: View<'a>,
        def: DefId,
        sample_rate: f32,
        config: &[(&str, Value)],
        host: Option<&'h mut dyn FnHost>,
    ) -> Result<Instance<'a>, Stop>
    where
        'a: 'h,
    {
        let plans = Plans::default();
        let (mut me, body, decl) = Inst::plan(view, def, &Stages::default(), &plans)?;
        let ctx = Ctx::at(sample_rate, 0);
        let mut f = me.frame(body, ctx, 0, plans.clone(), host);
        let done = enter(&mut f, &mut me, decl, Stage::Init, config);
        let used = f.run.as_ref().map_or(0, |r| r.used);
        let kept = me.keep(f, body.ast.expr(decl.body).span);
        done.and(kept).map(|()| Instance { body, decl, me, plans, ctx, used, reset_failed: None })
    }

    /// `process` over `frames` frames: the `let`s of `param` once (`params`, by name), a call of 0 frames too, and for
    /// each frame the `sample` inputs (`inputs`, a column of `frames` values for each, by name), the `let`s of `sample`
    /// and the output. The outputs, one for each frame; `tick` goes up by one for each frame that is done.
    pub fn process<'h>(
        &mut self,
        params: &[(&str, Value)],
        inputs: &[(&str, &[Value])],
        frames: usize,
        host: Option<&'h mut dyn FnHost>,
    ) -> Result<Vec<Value>, Stop>
    where
        'a: 'h,
    {
        self.stages(params, inputs, frames, host, &Events::default()).map_err(|(_, stop)| stop)
    }

    /// [`Self::process`] with a panic as a result (§9.2, §11.6): the stage it was at and the expression.
    pub fn process_outcome<'h>(
        &mut self,
        params: &[(&str, Value)],
        inputs: &[(&str, &[Value])],
        frames: usize,
        host: Option<&'h mut dyn FnHost>,
    ) -> Result<Outcome, Stop>
    where
        'a: 'h,
    {
        self.process_given(params, inputs, frames, &[], host)
    }

    /// [`Self::process_outcome`] of a flow with event inputs, given the events `(frame, input name, value)` in the order of the list (§11.6); the events the flow gives are not kept.
    pub(super) fn process_given<'h>(
        &mut self,
        params: &[(&str, Value)],
        inputs: &[(&str, &[Value])],
        frames: usize,
        given: &[(usize, String, Value)],
        host: Option<&'h mut dyn FnHost>,
    ) -> Result<Outcome, Stop>
    where
        'a: 'h,
    {
        let events = Events { given: given.to_vec(), took: Default::default() };
        Outcome::of(self.stages(params, inputs, frames, host, &events))
    }

    /// The one `process`, with the stage a stop is at (`param`, then each frame).
    fn stages<'h>(
        &mut self,
        params: &[(&str, Value)],
        inputs: &[(&str, &[Value])],
        frames: usize,
        host: Option<&'h mut dyn FnHost>,
        events: &Events,
    ) -> Result<Vec<Value>, (PanicAt, Stop)>
    where
        'a: 'h,
    {
        let (decl, mut outs, mut stage) = (self.decl, Vec::new(), PanicAt::Start);
        let at = self.body.ast.expr(decl.body).span;
        if let Some(stop) = self.reset_failed.take() {
            return Err((PanicAt::Start, stop));
        }
        let mut f = self.me.frame(self.body, self.ctx, self.used, self.plans.clone(), host);
        let done = (|| {
            check(at, (decl, &[]), Stage::Sample, inputs.iter().map(|(n, _)| *n))?;
            stage = PanicAt::Start;
            if inputs.iter().any(|(_, column)| column.len() != frames) {
                return Err(Stop { fault: Fault::Panic(PanicKind::Length), at });
            }
            // §11.6: "イベントの列の前提: `pos < frames`…列の順に `pos` が減らない。破れば呼び出しの最初に panic する".
            let back = events.given.windows(2).any(|w| w[1].0 < w[0].0);
            if back || events.given.iter().any(|(pos, ..)| *pos >= frames) {
                return Err(Stop { fault: Fault::Panic(PanicKind::Bounds), at });
            }
            stage = PanicAt::Param;
            enter(&mut f, &mut self.me, decl, Stage::Param, params)?;
            for n in 0..frames {
                stage = PanicAt::Sample(n);
                let run = f.run.as_mut().ok_or(Stop { fault: Fault::Internal("a frame with no run"), at })?;
                run.ctx = self.ctx;
                let given: Vec<(&str, &Value)> = inputs.iter().map(|(name, col)| (*name, &col[n])).collect();
                // The events the boundary gives at this position come first, in the order it gives them (§11.11, §11.9: before the ticks and `sample`).
                for (_, name, v) in events.given.iter().filter(|(pos, ..)| *pos == n) {
                    let k = decl
                        .inputs
                        .iter()
                        .position(|i| i.name == *name)
                        .ok_or(Stop { fault: Fault::Internal("an event for an input that is not there"), at })?;
                    enter(&mut f, &mut self.me, decl, Stage::Event(k as u32), &[(name.as_str(), v.clone())])?;
                    self.gave(&mut events.took.borrow_mut(), n);
                }
                run_frame(&mut f, &mut self.me, decl, &given)?;
                self.gave(&mut events.took.borrow_mut(), n);
                outs.push(self.me.out.clone());
                self.ctx = Ctx::at(self.ctx.sample_rate, self.ctx.total().wrapping_add(1));
            }
            Ok(())
        })();
        self.used = f.run.as_ref().map_or(self.used, |r| r.used);
        let kept = self.me.keep(f, at);
        done.and(kept).map(|()| outs).map_err(|stop| (stage, stop))
    }

    /// `process` of an instance whose outermost flow has inputs of `at event` (§11.11): the evaluator's own table of the events, `(frame, input name, value)` in the order the boundary gives them (the interpreter has no such
    /// door before W10-07). The outputs of the frames, and the events the flow gave, `(frame, value)`.
    pub fn process_events<'h>(
        &mut self,
        params: &[(&str, Value)],
        inputs: &[(&str, &[Value])],
        frames: usize,
        given: &[(usize, String, Value)],
        host: Option<&'h mut dyn FnHost>,
    ) -> Result<(Vec<Value>, Vec<EventOut>), Stop>
    where
        'a: 'h,
    {
        let events = Events { given: given.to_vec(), took: Default::default() };
        let outs = self.stages(params, inputs, frames, host, &events).map_err(|(_, stop)| stop)?;
        Ok((outs, events.took.take()))
    }

    /// The event the last entry gave, if one, is taken with the position (`Events::took`).
    fn gave(&mut self, took: &mut Vec<(usize, Value)>, at: usize) {
        took.extend(std::mem::take(&mut self.me.emitted).into_iter().map(|v| (at, v)));
    }

    /// `render` (§11.6): `init` and one `process` of all the frames, the call a test makes. A flow with `sample` inputs
    /// has the length of their columns (`frames` is `None`); one with none has `frames`. A panic of `init` or of
    /// `process` is the outcome, at its stage.
    pub fn render<'h>(
        view: View<'a>,
        def: DefId,
        sample_rate: f32,
        call: &Call,
        host: Option<&'h mut dyn FnHost>,
    ) -> Result<Outcome, Stop>
    where
        'a: 'h,
    {
        Instance::render_given(view, def, sample_rate, call, &[], host)
    }

    /// [`Self::render`] of a flow with event inputs (`process_given`).
    pub(super) fn render_given<'h>(
        view: View<'a>,
        def: DefId,
        sample_rate: f32,
        call: &Call,
        given: &[(usize, String, Value)],
        mut host: Option<&'h mut dyn FnHost>,
    ) -> Result<Outcome, Stop>
    where
        'a: 'h,
    {
        let here = |fault| Stop { fault, at: view.name_span(def) };
        let Call { config, params, inputs, frames } = *call;
        let sampled = !inputs_at(view.flow(def).map_err(here)?, Stage::Sample).map_err(here)?.is_empty();
        let n = match (sampled, frames, inputs.first()) {
            (true, None, Some((_, column))) => column.len(),
            (false, Some(n), _) => n,
            _ => {
                return Err(here(Fault::Internal(
                    "`frames` is for a flow with no `sample` input, the columns for one",
                )));
            }
        };
        let first = host.as_mut().map(|h| &mut **h as &mut dyn FnHost);
        match Instance::init(view, def, sample_rate, config, first) {
            Ok(mut me) => me.process_given(params, inputs, n, given, host),
            Err(stop) => Outcome::of(Err((PanicAt::Init, stop))),
        }
    }

    /// `reset` (§11.6): every delay and every instance it calls is as `init` made it, the time is 0. The `let`s of `init`
    /// keep their values; those of a faster clock are made again by the next `process` before they are read.
    pub fn reset(&mut self) {
        self.me.state.reset(false);
        self.ctx = Ctx::at(self.ctx.sample_rate, 0);
        self.reset_failed = self.reset_events().err();
    }

    /// The names of the events of the instance and of the instances it calls are `T.default()` again (§11.11, §11.6).
    fn reset_events(&mut self) -> Result<(), Stop> {
        let at = self.body.ast.expr(self.decl.body).span;
        let mut f = self.me.frame(self.body, self.ctx, self.used, self.plans.clone(), None);
        let steps = self.me.steps.clone();
        let done = f.default_events(&steps, self.decl, &mut self.me.out).and_then(|()| {
            let calls: Vec<_> = f.run.as_ref().map(|r| r.state.children.keys().cloned().collect()).unwrap_or_default();
            calls.iter().try_for_each(|k| f.restart_call(k, false))
        });
        done.and(self.me.keep(f, at))
    }

    /// The clock of each step: the `let`s in the order they are written, then the output.
    pub fn clocks(&self) -> Vec<Clock> {
        self.me.steps.iter().map(|s| s.clock).collect()
    }
}
