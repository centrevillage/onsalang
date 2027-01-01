//! What each stage of a flow reads (§11.3, §11.4, S-05): the questions the
//! lowering asks of the plan for the function of a stage, so that it does
//! not judge them itself (R-91 (1)).

use super::*;
use onsa_syntax::ast::Ast;

impl FlowInfo {
    /// Whether the tables of the plan are made, the entries and the fields
    /// of its state too: of a complete flow with no E0815 of its walk
    /// ([`FlowInfo::unticked`]).
    pub fn planned(&self) -> bool {
        self.complete && !self.unticked
    }

    /// The event clock of the source `src` (§11.11).
    pub fn event(&self, src: EventSrc) -> Option<&EventPlan> {
        Some(&self.events[events::find(&self.events, Some(ClockStage::Event(src)))?])
    }

    /// Whether the function of the stage `s` gives an event of the output of
    /// the flow or none to the one that calls it (§11.11): that of the stage
    /// [`FlowInfo::emit`], to the caller, and those it ticks on the way to
    /// the one that makes the event.
    pub fn gives(&self, s: ClockStage) -> bool {
        match s {
            ClockStage::Event(src) => self.event(src).is_some_and(|p| p.gives),
            ClockStage::Init | ClockStage::Param | ClockStage::Tick(_) => self.emit == Some(s),
        }
    }

    /// The stage of the local `l` (of an input its specialized stage or `body_clock`, of a `let`
    /// its stage, S-1196); `None` of a constant or a local the walk gave no
    /// clock ([`ClockInfo::own_stage`]).
    pub fn own_stage(&self, l: LocalId) -> Option<ClockStage> {
        let position = |&k| self.position(self.let_at(k).init).filter(|p| p.place != super::super::hoist::Place::Const);
        self.let_of_local().get(&l).and_then(position).map(|p| p.at).or_else(|| self.clocks.own_stage(l))
    }

    /// Whether the field `of` is written at a tick and read at a faster
    /// stage, so that it starts at `T.default()` at `init` and `reset` sets
    /// it back (§11.3, S-1186, R-92): a field hoisted to a tick, that of a
    /// `let` or an input of a tick read at a faster stage, and the rings and
    /// the arrays of a chain (§11.9: at the phase 0). The Core
    /// writes it so at `init` and `reset` (W7-16); W8-07 and W7-10 read it.
    pub fn starts_default(&self, of: FieldOf) -> bool {
        let read_faster = |l: LocalId| {
            let reads = self.read_at.get(&l).into_iter().flatten();
            self.own_stage(l).is_some_and(|own| reads.into_iter().any(|&s| own.stored_slower_than(s)))
        };
        self.field_at(of).is_some()
            && match of {
                FieldOf::Hoist(h) => match self.hoist(h).stage {
                    ClockStage::Event(_) | ClockStage::Tick(_) => true,
                    ClockStage::Init | ClockStage::Param => false,
                },
                FieldOf::Input(l) | FieldOf::Let(l) => read_faster(l),
                // The rings a chain gathers in and the arrays it deals from (§11.9, phase 0).
                FieldOf::Node(_, Part::Gather { .. } | Part::Deal(_)) => true,
                // The held output of a guard, until it first runs (§11.10).
                FieldOf::Node(_, Part::Held(_)) => true,
                FieldOf::Node(_, Part::Own | Part::Init | Part::Buf | Part::W | Part::K | Part::F) => false,
                FieldOf::Node(_, Part::On(_) | Part::Count(_) | Part::Ran | Part::Open | Part::Back(_)) => false,
                FieldOf::SampleRate | FieldOf::Tick | FieldOf::TickHi => false,
                FieldOf::Latency | FieldOf::Poisoned | FieldOf::Initialized => false,
            }
    }

    /// Which of the fields that start at `T.default()` a `reset_if~` of
    /// this instance sets back (§11.10, S-1567). Values of slow ticks and
    /// arrays being dealt last until the next write, on the same grid.
    pub fn resets_default(&self, of: FieldOf) -> bool {
        self.starts_default(of)
            && match of {
                FieldOf::Input(l) | FieldOf::Let(l) => !self.own_stage(l).is_some_and(ClockStage::slow_tick),
                FieldOf::Hoist(h) => !self.hoist(h).stage.slow_tick(),
                FieldOf::Node(_, part) => part.resets_default(),
                _ => true,
            }
    }

    /// What `init` writes of the field `of` (R-92, V-17): `Set`, but
    /// `Later` of one first written before it is read at a later stage, or
    /// at `init` under conditions: of `param` an input, a `let` and a
    /// hoisted field; an inner `let` under a condition or a part's fold;
    /// a field hoisted to `init` and written under the
    /// conditions on its path, in the first replica only, or by arms ([`Hoist::written`]); `_ran`,
    /// which the entry of each tick writes first, and `_latency`; the state of
    /// an instance whose `init` runs under the conditions of a branch (§11.5,
    /// [`FlowInfo::part_at`], in the body `ast`) or in one a fold may rule
    /// out ([`FlowInfo::never_of`], S-1555). That of a write position
    /// of a delay ([`Part::W`]) is `Set`.
    pub fn init_by(&self, ast: &Ast, of: FieldOf) -> FieldInit {
        let param =
            |s: Option<ClockStage>| if s == Some(ClockStage::Param) { FieldInit::Later } else { FieldInit::Set };
        match of {
            FieldOf::Let(l)
                if self.let_of_local().get(&l).is_some_and(|&k| {
                    let init = self.let_at(k).init;
                    self.position(init).is_some_and(|p| {
                        p.at == ClockStage::Init
                            && (p.guard != super::super::hoist::Cond::None || self.never_of(init).is_some())
                    })
                }) =>
            {
                FieldInit::Later
            }
            FieldOf::Input(l) | FieldOf::Let(l) => param(self.own_stage(l)),
            FieldOf::Node(id, Part::K | Part::F) => match self.node(id).kind {
                PlanKind::Vdelay { split: VdelaySplit::Keep(s), .. } => param(Some(s)),
                _ => unreachable!("distance field of a node without one"),
            },
            FieldOf::Hoist(h) => match (self.hoist(h).stage, self.hoist(h).written()) {
                (ClockStage::Init, Written::Always)
                    if self.never_of(self.hoist(h).expr).is_none() && self.first_only(ast, h).is_empty() =>
                {
                    FieldInit::Set
                }
                (ClockStage::Init, _) | (ClockStage::Param, _) => FieldInit::Later,
                (ClockStage::Event(_) | ClockStage::Tick(_), _) => FieldInit::Set,
            },
            FieldOf::Latency | FieldOf::Node(_, Part::Ran) => FieldInit::Later,
            FieldOf::Node(id, Part::Own)
                if self.part_at(ast, self.node(id).expr, ClockStage::Init)
                    || self.never_of(self.node(id).expr).is_some() =>
            {
                FieldInit::Later
            }
            FieldOf::Node(_, Part::Own | Part::Init | Part::Buf | Part::W | Part::Gather { .. } | Part::Deal(_)) => {
                FieldInit::Set
            }
            FieldOf::Node(_, Part::Held(_) | Part::On(_) | Part::Count(_) | Part::Open | Part::Back(_)) => {
                FieldInit::Set
            }
            FieldOf::SampleRate | FieldOf::Tick | FieldOf::TickHi | FieldOf::Poisoned | FieldOf::Initialized => {
                FieldInit::Set
            }
        }
    }

    /// Whether the replica of the `par` `par` holds a field that starts at
    /// `T.default()` ([`FlowInfo::starts_default`]), in a replica inside it
    /// too: the Core writes them in a loop of its replicas at `init` and
    /// `reset`. Of the set made once with the fields (`fields::build`).
    pub fn starts_default_in(&self, par: NodeId) -> bool {
        self.default_pars.contains(&par)
    }

    /// The field of the state that keeps the local `l` (an input or a local
    /// of a `let`), if there is one.
    pub fn kept_field(&self, l: LocalId) -> Option<FieldOf> {
        [FieldOf::Input(l), FieldOf::Let(l)].into_iter().find(|&of| self.field_at(of).is_some())
    }

    /// Whether the stage `stage` reads `v` from the state (S-05): the state
    /// keeps it and its own stage is another (that of `sample_rate()` is
    /// `init`).
    pub fn from_state(&self, v: Kept, stage: ClockStage) -> bool {
        match v {
            Kept::Local(l) => {
                self.kept_field(l).is_some() && self.own_stage(l).map(|s| self.run_stage(s)) != Some(stage)
            }
            Kept::SampleRate => self.stored(Kept::SampleRate) && stage != ClockStage::Init,
        }
    }

    /// Every stage some local is read at ([`FlowInfo::read_at`]), once or more.
    pub fn read_stages(&self) -> impl Iterator<Item = ClockStage> + '_ {
        self.read_at.values().flatten().copied()
    }

    /// The stage whose function evaluates what is of the stage `s`
    /// (§11.9, R-91 (1)): a tick faster than the `sample` of the body (the
    /// `sample * N` of the caller) is of the function of that `sample`,
    /// another stage of its own. The one place of it: the Core asks it of
    /// every stage it lowers and judges none itself.
    pub fn run_stage(&self, s: ClockStage) -> ClockStage {
        match s {
            ClockStage::Tick(k) if k.faster_than_body() => ClockStage::SAMPLE,
            ClockStage::Init | ClockStage::Param | ClockStage::Event(_) | ClockStage::Tick(_) => s,
        }
    }

    /// Whether the flow counts the time (§11.4, §11.9): it has a stage
    /// slower than its `sample` ([`FlowInfo::stages`], those of its callees
    /// too) or reads the time ([`FlowInfo::reads_time`]). Its state has the
    /// counter of the phase (`_tick`).
    pub fn counts_time(&self) -> bool {
        self.counter() != Counter::None
    }

    /// Where its counter of the phase advances (§11.9, S-1217): at the end
    /// of `tick` of the grid of its slower stages (a callee's too, whose
    /// phase its chains read), else, of the time alone, in the outermost
    /// `process`. The one test of it (D-15, R-91 (1)).
    pub fn counter(&self) -> Counter {
        match (self.stages.is_empty(), self.reads_time()) {
            (false, _) => Counter::Tick,
            (true, true) => Counter::Process,
            (true, false) => Counter::None,
        }
    }

    /// The words of the time the function of the stage `s` takes: 0 to 2.
    pub fn time_words(&self, s: ClockStage) -> usize {
        self.time.get(&s).map_or(0, |&w| w as usize)
    }

    /// The most words of the time a function of its stages takes, those the
    /// outermost `process` reads of its state: 0 to 2.
    pub fn most_time_words(&self) -> usize {
        self.time.values().max().map_or(0, |&w| w as usize)
    }

    /// Whether it or a flow it runs, through flows, reads `sample_tick()`
    /// (§11.4, S-1129 (1)): a stage of it takes the time.
    pub fn reads_time(&self) -> bool {
        !self.time.is_empty()
    }

    /// Whether a `.down~` is on a path from its body to a reader of
    /// `sample_tick()` (§12.4, S-1211): its state has `_tick_hi`.
    pub fn wide(&self) -> bool {
        self.time.values().any(|&w| w == Words::Two)
    }

    /// The stage of the function a node is read in ([`FlowInfo::run_stage`]
    /// of its clock): a delay's stores there too, an instance's value is
    /// read there; none of a `par`, whose replicas run where its body is
    /// read. The one place of it (D-15).
    pub fn node_stage(&self, id: NodeId) -> Option<ClockStage> {
        let n = self.node(id);
        match n.kind {
            PlanKind::Par { .. } => None,
            _ => n.clock.stage().map(|s| self.run_stage(s)),
        }
    }

    /// Whether the `let` k (the output by [`FlowInfo::output_index`]), not of the stage
    /// `s`, holds work of it (`FlowInfo::work`): the function of `s` walks
    /// it at its place (§11.3, S-1233).
    pub fn work_in(&self, k: usize, s: ClockStage) -> bool {
        u32::try_from(k).is_ok_and(|k| self.work.contains(&(k, s)))
    }

    /// The `let`s of the stage `stage`, in their order (§11.4).
    pub fn lets_at(&self, stage: ClockStage) -> impl Iterator<Item = &FlowLet> {
        self.all_lets().iter().filter(move |l| l.stage.stage() == Some(stage))
    }
}

impl Part {
    /// Of the parts starting at `T.default()`, only the array being dealt
    /// keeps its value across a `reset_if~` (§11.9, S-1567).
    fn resets_default(&self) -> bool {
        !matches!(self, Part::Deal(_))
    }
}

impl PlanNode {
    /// It is a built-in delay with a chain (§11.10), which runs at its one
    /// stage with an entry of it: the one test of it (D-15).
    pub fn chained_delay(&self) -> bool {
        self.kind.delay().is_some() && !self.chain.is_empty()
    }

    /// It is a delay a guard of its chain stops, which stores of the ticks it
    /// ran (§11.4, §11.10, S-1220): it has [`Part::Ran`], set by its run. The
    /// one test of it, of the field and of its readers (D-15).
    pub fn runs_guarded(&self) -> bool {
        self.chained_delay() && !self.guards.is_empty()
    }

    /// Its entry of the stage `s` of this flow (§11.9, [`Entry`]): the one
    /// question the Core asks of its work.
    pub fn entry(&self, s: ClockStage) -> Option<&Entry> {
        self.entries.iter().find(|e| e.caller == s)
    }

    /// The innermost boundary from the boundary `from` out that gathers the
    /// port `port` (§11.9): of `from` 0, the ring the head reads an input
    /// from; of the frame of a modifier, the ring it reads its condition
    /// from; of the one outside a boundary, the ring that ring is written
    /// from ([`Feed`]). The one walk of it (D-15).
    pub fn ring_of(&self, from: usize, port: Port) -> Option<u32> {
        let gathers = |b: &(u32, &PlanBound)| b.1.gathers.iter().any(|g| g.0 == port);
        (0u32..).zip(&self.bounds).skip(from).find(gathers).map(|b| b.0)
    }

    /// The count of its boundaries inside its modifier at the place `at`:
    /// of the boundary just outside it, its index. The one count of it (D-15).
    pub fn inside(&self, at: u32) -> u32 {
        self.bounds.iter().filter(|b| b.at < at).count() as u32
    }

    /// The flags of a delay with a late reset ([`PlanNode::late`], [`Part::Open`]).
    pub fn late_flags(&self) -> Vec<Part> {
        let open = self.late.first().map(|_| Part::Open);
        open.into_iter().chain(self.late.iter().map(|&at| Part::Back(at))).collect()
    }

    /// What the `.reset_if~` at the place `at` of its chain sets back to
    /// `T.default()` (§11.10): the rings of each boundary and the held
    /// output of each guard inside it. The arrays keep dealing (§11.9).
    pub fn reset_parts(&self, at: u32) -> Vec<Part> {
        let mut parts = Vec::new();
        for (b, x) in (0u32..).zip(&self.bounds).filter(|b| b.1.at < at) {
            parts.extend(x.parts(b).filter(Part::resets_default));
        }
        parts.extend((0u32..).zip(&self.guards).filter(|g| g.1.at < at).map(|g| Part::Held(g.0)));
        parts
    }
}

/// The ticks of the body of `info` slower than its `sample`, slowest
/// first ([`FlowInfo::stages`]): of its inputs and its output, and those
/// the marking evaluates at ([`FlowInfo::eval_at`]).
pub(super) fn slow_stages(info: &FlowInfo) -> Vec<ClockStage> {
    // S-1213: an output at `sample / N` is made at its own tick, so a
    // tickless value it reads is the one of that tick until the next.
    let inputs = info.inputs.iter().filter_map(|&l| info.own_stage(l)).chain(info.out_stage);
    let all = inputs.chain(info.eval_at.iter().copied());
    let slow: BTreeSet<ClockStage> = all.filter(|s| s.slow_tick()).collect();
    slow.into_iter().collect()
}

/// What `init` writes of a field of the state ([`FlowInfo::init_by`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldInit {
    /// Its value, before it returns (at the top of its body, V-17).
    Set,
    /// Nothing it need write: the field is written before it is read,
    /// or Onsa never reads it (`_latency`, written by C only, §11.6).
    Later,
}

#[cfg(test)]
mod tests;
