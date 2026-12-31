//! Exports of the package (§14.2), before and after target placement.

pub mod c_names;
pub const ABI_VERSION: u32 = 1;

use crate::params::ParamInputMeta;
use crate::{CTy, ConstId, DefId, FixedField, FnId, Knob, Mode, Module, TyKind, TypeId, Types};
use onsa_diag::internal::bug;
use onsa_diag::{Code, Diagnostic, Span, Stage};
use onsa_sema::{Analysis, def::FlowTy};
use std::collections::{HashMap, HashSet, hash_map::Entry};

// §14.2: with params, the poison byte also records that the param stage has not run yet.
pub const READY: u8 = 0;
pub const POISONED: u8 = 1;
pub const PARAM_DUE: u8 = 2;

/// §14.2: only the top-level ctl(state, params) may read a nullable params.
pub fn param_call(
    m: &Module,
    flow: &crate::FlowFns,
    def: &crate::FnDef,
    body: &crate::Block,
) -> Option<(usize, crate::LocalId)> {
    use crate::{
        Callee, ExprKind, Stmt, StmtKind,
        walk::{Met, built_decls},
    };

    let ty = flow.params?;

    let [state, p, ..] = &def.params[..] else {
        bug(Some(def.span), "missing process params");
    };
    if p.mode != Mode::Borrow || m.tys.kind(p.ty) != &TyKind::Struct(ty) {
        bug(Some(def.span), "expected borrowed process params");
    }
    let call = body.stmts.iter().enumerate().find_map(|(i, s)| {
        let StmtKind::Expr(e) = &s.kind else { return None };
        let ExprKind::Call { callee: Callee::Fn(f), args } = &e.kind else { return None };
        (*f == flow.ctl).then_some((i, e, args))
    });
    let Some((i, call, args)) = call else {
        bug(Some(def.span), "missing top-level process ctl call");
    };
    if !matches!(&args[..], [s, a] if s.mode == Mode::Inout && a.mode == Mode::Borrow
            && matches!(s.expr.kind, ExprKind::Local(l) if l == state.local)
            && matches!(a.expr.kind, ExprKind::Local(l) if l == p.local))
    {
        bug(Some(call.span), "expected ctl(state, params)");
    }
    built_decls(body, &mut |m| {
        let (root, span) = match m {
            Met::Expr(e) => match &e.kind {
                ExprKind::Call { callee: Callee::Fn(f), .. } if *f == flow.ctl && !std::ptr::eq(e, call) => {
                    bug(Some(e.span), "extra process ctl call");
                }
                ExprKind::Local(l) if !std::ptr::eq(e, &args[1].expr) => (*l, e.span),
                ExprKind::Move(q) | ExprKind::Dup(q) | ExprKind::RefOf(q) => (q.root(), e.span),
                _ => return,
            },
            Met::Decl(Stmt { kind: StmtKind::Alias(_, q), span }, _) => (q.root(), *span),
            _ => return,
        };
        if root == p.local {
            bug(Some(span), "process reads params outside ctl");
        }
    });
    Some((i, p.local))
}

pub fn parameters(e: &FlowExport) -> impl Iterator<Item = (&str, &Knob)> {
    (0..e.params.len()).flat_map(|i| e.parameter_leaves(i)).filter(|p| p.has_metadata()).map(|p| (p.name.as_str(), p))
}

/// Numbers assigned by lowering, in Analysis.exports order within each kind.
#[derive(Debug, Clone, Default)]
pub struct Exports {
    /// Omit message and file strings at the WASM boundary (§14.4).
    pub strip_panic_messages: bool,
    pub flows: Vec<(DefId, usize)>,
    pub fns: Vec<(DefId, FnId, Span)>,
}

/// Entries reached from outside the package (§15.2), flows first.
pub fn roots(m: &Module) -> Vec<FnId> {
    let mut roots = Vec::new();
    for &(_, i) in &m.exports.flows {
        let f = &m.flows[i].fns;
        roots.extend(f.entries_with(f.c_process()));
    }
    roots.extend(m.exports.fns.iter().map(|&(_, f, _)| f));
    roots
}

#[derive(Debug)]
pub struct ExportPlan {
    /// Present exactly when this package exports items.
    pub export_prefix: Option<String>,
    pub panic: PanicMode,
    pub alloc: bool,
    pub flows: Vec<FlowExport>,
    pub fns: Vec<FnExport>,
}

type EventType = (CTy, TypeId);

#[derive(Debug)]
pub struct FlowExport {
    pub at: Span,
    pub flow: usize,
    names: FlowNames,
    pub init: Vec<(String, CTy)>,
    pub params: Vec<(String, CTy, Option<crate::HostKind>)>,
    pub knobs: std::sync::Arc<crate::params::KnobTable>,
    pub input: Option<ProcessArg>,
    pub output: Option<ProcessArg>,
    /// The element type of the event input span and its struct definition.
    pub event_ty: Option<EventType>,
    /// Input number is the index in declaration order (§14.2).
    pub events: Vec<(String, CTy)>,
    pub event_out: Option<crate::lower::flow::EventOutput>,
    pub marks: Marks,
    pub latency: Option<LatencyExport>,
    /// The bulk type and the index of its pointer in the fast state.
    pub bulk: Option<(TypeId, usize)>,
}

#[derive(Debug)]
pub struct LatencyExport {
    pub field: usize,
    pub samples: Option<ConstId>,
    pub seconds: Option<ConstId>,
}

/// Public arguments of init and process, in both the C and wasm32 ABI (§14.2).
#[derive(Clone, Copy)]
pub enum FlowArg {
    State,
    Bulk,
    Config,
    SampleRate,
    Params,
    Events,
    EventsLen,
    Input,
    Output,
    Frames,
}

impl FlowArg {
    pub fn name(self) -> &'static str {
        match self {
            Self::State => "s",
            Self::Bulk => "bulk",
            Self::Config => "cfg",
            Self::SampleRate => "sample_rate",
            Self::Params => "params",
            Self::Events => "events",
            Self::EventsLen => "events_len",
            Self::Input => "input",
            Self::Output => "output",
            Self::Frames => "frames",
        }
    }
}

/// Stop unsupported consumers before they read a single value per input.
pub fn unsupported_knobs(m: &Module, flow: &crate::FlowMeta, usage: &str) -> Option<Diagnostic> {
    let table = &m.knobs[&flow.fns.flow.flow];
    let p = table.rows.as_ref()?.iter().find(|p| !p.is_flat())?;
    Some(onsa_diag::unsupported::Feature::GroupedKnobs.diagnostic(Stage::Build, p.name_span, &[usage]))
}

impl FlowExport {
    /// Rows of the public parameter table for one input. Private renders can also
    /// have plain inputs without parameter metadata.
    fn parameter_leaves(&self, i: usize) -> &[Knob] {
        match self.knobs.leaves(i) {
            Some([p, ..]) if p.is_flat() && !p.is_flat_with_param_attr() => &[],
            Some(rows) => rows,
            None => &[],
        }
    }

    /// Public Params in layout order (§14.4), including host and private inputs.
    pub fn param_fields<'a>(
        &'a self,
        m: &Module,
        mut field: impl FnMut(&'a str, CTy, u32, Option<ParamInputMeta<&'a Knob>>),
    ) {
        let Some(id) = m.flows[self.flow].fns.params else { return };
        for (i, (name, input, host)) in self.params.iter().enumerate() {
            let base = m.layouts().offsets[id.0 as usize][i];
            let rows = self.parameter_leaves(i);
            if rows.is_empty() {
                field(name, *input, base, host.map(ParamInputMeta::Host));
            }
            for p in rows {
                let (offset, ty) = p.public_layout(m, *input);
                field(name, ty, base + offset, Some(ParamInputMeta::Param(p)));
            }
        }
    }

    pub fn grouped(&self) -> bool {
        self.knobs.rows.iter().flatten().any(|p| !p.is_flat())
    }

    pub fn grouped_defaults(&self) -> bool {
        self.grouped()
            && self.params.iter().enumerate().all(|(i, (_, _, h))| {
                h.is_some()
                    || self.knobs.leaves(i).is_some_and(|ps| !ps.is_empty() && ps.iter().all(|p| p.default.is_some()))
            })
    }

    pub fn param_inputs(&self) -> impl Iterator<Item = (&String, &CTy, Option<ParamInputMeta<&Knob>>)> {
        self.params.iter().enumerate().map(|(i, (name, ty, host))| {
            let p = host.map(ParamInputMeta::Host).or_else(|| {
                self.knobs.leaves(i)?.first().filter(|p| p.is_flat_with_param_attr()).map(ParamInputMeta::Param)
            });
            (name, ty, p)
        })
    }

    pub fn init_args(&self) -> &'static [FlowArg] {
        use FlowArg::*;
        if self.init.is_empty() { &[State, Bulk, SampleRate] } else { &[State, Bulk, Config, SampleRate] }
    }

    pub fn process_args(&self) -> Vec<FlowArg> {
        use FlowArg::*;
        let mut args = vec![State];
        if !self.params.is_empty() {
            args.push(Params);
        }
        if self.event_ty.is_some() {
            args.extend([Events, EventsLen]);
        }
        if self.input.is_some() {
            args.push(Input);
        }
        args.extend([Output, Frames]);
        args
    }

    /// Names reserved for the public API, including rows absent from this flow.
    pub fn names(&self) -> &[String] {
        if self.events.is_empty() && self.event_out.is_none() {
            return &self.names.0[..ApiName::Event as usize];
        }
        &self.names.0
    }

    /// One public macro per event input, in declaration order.
    pub fn event_macros(&self) -> &[String] {
        self.names.event_macros()
    }

    pub fn name(&self, row: ApiName) -> &str {
        &self.names.0[row as usize]
    }
}

#[derive(Debug)]
pub struct ProcessArg {
    pub signals: Vec<Signal>,
    /// The Core `In` of multiple inputs or `Out` of a struct result (§11.6).
    pub of: Option<CTy>,
    pub by_ptr: bool,
}

#[derive(Debug)]
pub struct Signal {
    pub name: String,
    pub elem: CTy,
    pub channels: Option<u32>,
    /// The view the process call needs: `Span[T]` or `[Span[T]; N]`.
    pub view: CTy,
}

#[derive(Debug)]
pub struct Marks {
    pub poisoned: usize,
    pub initialized: usize,
}

#[derive(Debug)]
pub struct FnExport {
    pub fn_: FnId,
    pub symbol: String,
    pub params: Vec<FnArg>,
    pub ret: Option<CTy>,
}

/// One argument of an exported function in C (§14.2). Indices refer to
/// the Onsa parameters, before a span is split into data and length.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FnCArg {
    Value(usize),
    InoutPtr(usize),
    SpanData { param: usize, inout: bool },
    SpanLen(usize),
    Out,
}

impl FnExport {
    pub fn c_args(&self) -> Vec<FnCArg> {
        let mut args = Vec::new();
        for (i, p) in self.params.iter().enumerate() {
            match p.kind {
                FnParamKind::Scalar => args.push(FnCArg::Value(i)),
                FnParamKind::InoutScalar => args.push(FnCArg::InoutPtr(i)),
                FnParamKind::Span { inout } => {
                    args.push(FnCArg::SpanData { param: i, inout });
                    args.push(FnCArg::SpanLen(i));
                }
            }
        }
        if self.ret.is_some() {
            args.push(FnCArg::Out);
        }
        args
    }
}

#[derive(Debug)]
pub struct FnArg {
    pub name: String,
    /// The scalar itself or the element of the span.
    pub ty: CTy,
    pub kind: FnParamKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FnParamKind {
    Scalar,
    InoutScalar,
    Span { inout: bool },
}

#[derive(Clone, Copy)]
enum When {
    Always,
    Config,
    Params,
    In,
    Out,
    Alloc,
    EventIn,
    EventOut,
}

// Keep the row used by a caller and the rows visited by E1011 in lockstep.
macro_rules! api_names {
    ($($id:ident, $suffix:literal, $upper:literal, $when:ident;)*) => {
        #[derive(Clone, Copy, PartialEq, Eq)]
        pub enum ApiName { $($id,)* }

        const API: &[(ApiName, &str, bool, When)] = &[
            $((ApiName::$id, $suffix, $upper, When::$when),)*
        ];
    };
}

// §14.2. E1011 checks only the rows present for each flow.
api_names! {
    State, "", false, Always;
    Params, "_params", false, Params;
    Config, "_config", false, Config;
    In, "_in", false, In;
    Out, "_out", false, Out;
    Init, "_init", false, Always;
    Reset, "_reset", false, Always;
    Process, "_process", false, Always;
    ParamIndex, "_param_index", false, Always;
    Latency, "_latency", false, Always;
    ParamsDefault, "_params_default", false, Params;
    New, "_new", false, Alloc;
    Free, "_free", false, Alloc;
    ParamInfo, "_param_info", false, Always;
    HostInfo, "_host_info", false, Always;
    EventInInfo, "_event_in_info", false, Always;
    Size, "_SIZE", true, Always;
    Align, "_ALIGN", true, Always;
    BulkSize, "_BULK_SIZE", true, Always;
    BulkAlign, "_BULK_ALIGN", true, Always;
    ParamCount, "_PARAM_COUNT", true, Always;
    HostCount, "_HOST_COUNT", true, Always;
    EventInCount, "_EVENT_IN_COUNT", true, Always;
    EventOutKind, "_EVENT_OUT_KIND", true, Always;
    OutEventsPerFrame, "_OUT_EVENTS_PER_FRAME", true, Always;
    Event, "_event", false, EventIn;
    OutEvent, "_out_event", false, EventOut;
    EventsOut, "_events_out", false, EventOut;
}

pub fn name(symbol: &str, row: ApiName) -> String {
    let (_, suffix, upper, _) = API[row as usize];
    let mut s = format!("{symbol}{suffix}");
    if upper {
        s.make_ascii_uppercase();
    }
    s
}

#[derive(Debug)]
struct FlowNames(Vec<String>);

impl FlowNames {
    fn event_macros(&self) -> &[String] {
        &self.0[API.len()..]
    }

    fn new<'a>(symbol: &str, inputs: impl Iterator<Item = &'a str>) -> Self {
        let macros = inputs.map(|n| event_macro(symbol, n));
        Self(API.iter().map(|&(row, ..)| name(symbol, row)).chain(macros).collect())
    }
}

pub fn event_macro(symbol: &str, input: &str) -> String {
    format!("{symbol}_EV_{input}").to_ascii_uppercase()
}

/// An input of the Event union (§11.6, §14.2). The constructor takes the
/// declared type, but the union stores only a U32 for a std event.
pub struct EventInput<'a> {
    pub number: u32,
    pub name: &'a str,
    pub constructor: FnId,
    pub declared: CTy,
    pub storage: CTy,
}

pub fn event_inputs<'a>(m: &'a Module, f: &'a crate::FlowFns) -> impl Iterator<Item = EventInput<'a>> {
    // Both the union and event_constructors follow event input declaration order.
    event_layout(m, f).1.iter().enumerate().map(|(i, (name, storage))| {
        let constructor = f.constructors[i];
        let declared = m.fn_(constructor).params[1].ty;
        EventInput { number: i as u32, name, constructor, declared, storage: *storage }
    })
}

fn event_layout<'a>(m: &'a Module, f: &crate::FlowFns) -> (Option<EventType>, &'a [(String, CTy)]) {
    let Some(&first) = f.constructors.first() else { return (None, &[]) };
    let ty = m.fn_(first).ret;
    let TyKind::Struct(id) = *m.tys.kind(ty) else { unreachable!() };
    let crate::TypeDefKind::Event { inputs } = &m.ty(id).kind else { unreachable!() };
    (Some((ty, id)), inputs)
}

/// Target names keyed by the declarations lowering records in [`Exports`].
#[derive(Default)]
pub struct ExportNames {
    prefix: Option<String>,
    alloc: bool,
    flows: HashMap<DefId, FlowNames>,
    fns: HashMap<DefId, String>,
}

fn symbol(prefix: &str, qualified: &str) -> String {
    format!("{prefix}{}", qualified.rsplit('.').next().unwrap_or(qualified))
}

impl ExportNames {
    pub fn checked(a: &Analysis, prefix: Option<&str>, alloc: bool, out: &mut Vec<Diagnostic>) -> Self {
        if !a.has_exports() {
            return Self { alloc, ..Self::default() };
        }
        let prefix = prefix.unwrap_or_else(|| bug(Some(a.def(a.exports[0]).name_span), "an export without a `prefix`"));
        let mut names = Self { prefix: Some(prefix.to_owned()), alloc, ..Self::default() };
        for &def in &a.exports {
            let d = a.def(def);
            let sym = symbol(prefix, &d.name);
            if let Some(flow) = d.as_flow() {
                let inputs = flow.event_inputs().map(|(_, _, i)| i.name.as_str());
                names.flows.insert(def, FlowNames::new(&sym, inputs));
            } else {
                names.fns.insert(def, sym);
            }
        }
        names.check_names(a, out);
        names
    }

    /// Report each pair once, at its first shared name (§14.2).
    fn check_names(&self, a: &Analysis, out: &mut Vec<Diagnostic>) {
        let mut owners: HashMap<&str, Vec<(DefId, Span)>> = HashMap::new();
        for &def in &a.exports {
            let mut reported = HashSet::new();
            let d = a.def(def);
            let at = d.name_span;
            let mut add = |symbol| {
                let entry = owners.entry(symbol);
                if let Entry::Occupied(earlier) = &entry {
                    let symbol = earlier.key();
                    for &(other, span) in earlier.get() {
                        if reported.insert(other) {
                            // S-67 compares the message, not the notes, at a shared primary span.
                            let first = a.qualified_name(other);
                            let msg = format!("C name `{symbol}` already exported by `{first}` (§14.2)");
                            out.push(
                                Diagnostic::new(Stage::Build, Code::E1011, at, msg)
                                    .with_note(span, "the earlier export is here"),
                            );
                        }
                    }
                }
                entry.or_default().push((def, at));
            };
            if let Some(flow) = d.as_flow() {
                let names = &self.flows[&def];
                let has = |ty| {
                    flow.members.iter().any(|&(_, id)| a.def(id).as_struct().is_some_and(|s| s.flow_ty == Some(ty)))
                };
                for &(row, _, _, when) in API {
                    let present = match when {
                        When::Always => true,
                        When::Config => has(FlowTy::Config),
                        When::Params => has(FlowTy::Params),
                        When::In => has(FlowTy::In),
                        When::Out => has(FlowTy::Out),
                        When::Alloc => self.alloc,
                        When::EventIn => has(FlowTy::Event),
                        When::EventOut => flow.out_clock.is_event(),
                    };
                    if present {
                        add(names.0[row as usize].as_str());
                    }
                }
                for n in names.event_macros() {
                    add(n.as_str());
                }
            } else {
                add(self.fns[&def].as_str());
            }
        }
    }

    /// For callers with only Core (including hand-built modules in backend tests).
    pub fn from_core(m: &Module, prefix: Option<&str>, alloc: bool) -> Self {
        let mut names = Self { alloc, ..Self::default() };
        let mut make = |qualified: &str, at| {
            let p = names.prefix.get_or_insert_with(|| {
                prefix.unwrap_or_else(|| bug(Some(at), "an export without a `prefix`")).to_owned()
            });
            symbol(p, qualified)
        };
        for &(def, i) in &m.exports.flows {
            let meta = &m.flows[i];
            let inputs = event_inputs(m, &meta.fns).map(|input| input.name);
            names.flows.insert(def, FlowNames::new(&make(&meta.name, meta.name_span), inputs));
        }
        for &(def, f, at) in &m.exports.fns {
            names.fns.insert(def, make(&m.fn_(f).name, at));
        }
        names
    }
}

pub fn plan(m: &Module, panic: PanicMode, mut names: ExportNames) -> ExportPlan {
    let flows = m
        .exports
        .flows
        .iter()
        .map(|&(def, flow)| {
            let rows = names.flows.remove(&def).unwrap_or_else(|| bug(Some(m.flows[flow].name_span), "unnamed export"));
            flow_export(m, flow, rows)
        })
        .collect();
    let fns = m
        .exports
        .fns
        .iter()
        .map(|&(def, fn_, at)| {
            let symbol = names.fns.remove(&def).unwrap_or_else(|| bug(Some(at), "unnamed export"));
            let f = m.fn_(fn_);
            let tys = &m.tys;
            if f.sret || !(tys.is_scalar(f.ret) || f.ret == Types::UNIT) {
                bug(Some(at), "aggregate result of an exported function");
            }
            let mut params = Vec::new();
            for p in &f.params {
                let name = f.locals[p.local.0 as usize].name.clone();
                let inout = p.mode == Mode::Inout;
                let (ty, kind) = match *tys.kind(p.ty) {
                    TyKind::Span(e) if tys.is_scalar(e) => (e, FnParamKind::Span { inout }),
                    _ if tys.is_scalar(p.ty) => {
                        (p.ty, if inout { FnParamKind::InoutScalar } else { FnParamKind::Scalar })
                    }
                    _ => bug(Some(at), format!("invalid type of exported parameter `{name}`")),
                };
                params.push(FnArg { name, ty, kind });
            }
            let ret = (f.ret != Types::UNIT).then_some(f.ret);
            FnExport { fn_, symbol, params, ret }
        })
        .collect();
    ExportPlan { export_prefix: names.prefix, panic, alloc: names.alloc, flows, fns }
}

/// Selected renders, including private flows. The wire identifies each by its Core index.
pub fn test_plan(m: &Module, flows: &[usize]) -> ExportPlan {
    let flows = flows.iter().map(|&i| flow_export(m, i, FlowNames::new(&i.to_string(), std::iter::empty()))).collect();
    ExportPlan { export_prefix: None, panic: PanicMode::Poison, alloc: false, flows, fns: vec![] }
}

fn flow_export(m: &Module, flow: usize, names: FlowNames) -> FlowExport {
    let meta = &m.flows[flow];
    let at = meta.name_span;
    let state = meta.states.iter().find(|(id, _)| *id == meta.fns.state);
    let (_, fields) = state.unwrap_or_else(|| bug(Some(at), "flow without state fields"));
    let mark = |role| {
        let i = fields.iter().position(|f| f.fixed == Some(role));
        i.unwrap_or_else(|| bug(Some(at), format!("flow state without {role:?}")))
    };
    let latency = meta.latency.map(|l| LatencyExport {
        field: mark(FixedField::Latency),
        samples: l.samples.map(|d| m.const_ids[&d]),
        seconds: l.seconds.map(|d| m.const_ids[&d]),
    });
    let marks = Marks { poisoned: mark(FixedField::Poisoned), initialized: mark(FixedField::Initialized) };
    let knobs = m.knobs[&meta.fns.flow.flow].clone();
    let params = meta
        .params
        .iter()
        .map(|(name, ty, p)| {
            let host = match p {
                Some(ParamInputMeta::Host(k)) => Some(*k),
                _ => None,
            };
            (name.clone(), *ty, host)
        })
        .collect();
    let (input, output) = meta.process_views.as_ref().unwrap_or_else(|| bug(Some(at), "export without `process`"));
    let arg = |p: &crate::lower::flow::ProcessView, signals| ProcessArg {
        signals,
        of: p.struct_ty(&m.tys),
        by_ptr: p.mode.by_address(&m.tys, p.ty),
    };
    let input = input.as_ref().map(|p| {
        let signals = meta
            .sig_inputs
            .iter()
            .zip(&p.signals)
            .map(|((name, ty), &view)| {
                let (elem, channels) = match *m.tys.kind(*ty) {
                    TyKind::Array(elem, n) => (elem, Some(n)),
                    _ => (*ty, None),
                };
                Signal { name: name.clone(), elem, channels, view }
            })
            .collect();
        arg(p, signals)
    });
    let signals = meta
        .outputs
        .iter()
        .zip(&output.signals)
        .map(|((name, elem, channels), &view)| Signal { name: name.clone(), elem: *elem, channels: *channels, view })
        .collect();
    let (event_ty, inputs) = event_layout(m, &meta.fns);
    let events = inputs.to_vec();
    let event_out = meta.fns.c_output;
    let output = meta.out_per_frame.is_none().then(|| arg(output, signals));
    let init = meta.init.clone();
    let bulk = m.bulk_of(m.fn_(meta.fns.init).ret).map(|b| (b.id, mark(FixedField::Bulk)));
    FlowExport {
        at,
        flow,
        names,
        init,
        params,
        knobs,
        input,
        output,
        event_ty,
        events,
        event_out,
        marks,
        latency,
        bulk,
    }
}

/// Target `panic` setting (spec §9.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PanicMode {
    /// `setjmp` / `longjmp` in the export wrappers; rt panics poison the instance (T4-4).
    Poison,
    /// Trap instruction (the default of this backend when nothing is chosen).
    #[default]
    Trap,
    /// Call the firmware's reset hook.
    Reset,
    /// Spin forever.
    Halt,
}

impl PanicMode {
    /// The values of the target's `panic` (§9.2), each of the mode at its
    /// place in [`Self::MODES`]: the one table of both, which the manifest's
    /// check and the build ([`Self::parse`]) read.
    pub const NAMES: [&'static str; 4] = ["poison", "trap", "reset", "halt"];
    const MODES: [PanicMode; 4] = [PanicMode::Poison, PanicMode::Trap, PanicMode::Reset, PanicMode::Halt];

    /// The mode of the value `name` of `panic`.
    pub fn parse(name: &str) -> Option<PanicMode> {
        Self::NAMES.iter().position(|n| *n == name).map(|i| Self::MODES[i])
    }
}
