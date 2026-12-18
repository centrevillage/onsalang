//! Exports of the package (§14.2), before and after target placement.

use crate::{CTy, DefId, FixedField, FnId, Mode, Module, ParamInfo, TyKind, TypeId, Types};
use onsa_diag::internal::bug;
use onsa_diag::{Code, Diagnostic, Span, Stage};
use std::collections::{HashMap, HashSet, hash_map::Entry};

/// Numbers assigned by lowering, in Analysis.exports order within each kind.
#[derive(Debug, Clone, Default)]
pub struct Exports {
    pub flows: Vec<(DefId, usize)>,
    pub fns: Vec<(DefId, FnId, Span)>,
}

/// Entries reached from outside the package (§15.2), flows first.
pub fn roots(m: &Module) -> Vec<FnId> {
    let mut roots = Vec::new();
    for &(_, i) in &m.exports.flows {
        roots.extend(m.flows[i].fns.entries());
    }
    roots.extend(m.exports.fns.iter().map(|&(_, f, _)| f));
    roots
}

#[derive(Debug)]
pub struct ExportPlan {
    pub panic: PanicMode,
    pub alloc: bool,
    pub flows: Vec<FlowExport>,
    pub fns: Vec<FnExport>,
}

#[derive(Debug)]
pub struct FlowExport {
    pub def: DefId,
    pub at: Span,
    pub flow: usize,
    pub symbol: String,
    pub init: Vec<(String, CTy)>,
    pub params: Vec<(String, CTy, Option<ParamInfo>)>,
    pub input: Option<ProcessArg>,
    pub output: ProcessArg,
    pub marks: Marks,
    /// The bulk type and the index of its pointer in the fast state.
    pub bulk: Option<(TypeId, usize)>,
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
    pub def: DefId,
    pub at: Span,
    pub fn_: FnId,
    pub symbol: String,
    pub params: Vec<FnArg>,
    pub ret: Option<CTy>,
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

// §14.2, including names reserved before the backend emits them.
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
}

pub fn name(symbol: &str, row: ApiName) -> String {
    let (_, suffix, upper, _) = API[row as usize];
    let mut s = format!("{symbol}{suffix}");
    if upper {
        s.make_ascii_uppercase();
    }
    s
}

impl ExportPlan {
    /// Merge the two lists in Analysis.exports order. Keep all earlier owners
    /// of each name, reporting each pair once, at its first shared name.
    pub fn check_names(&self, a: &onsa_sema::Analysis, out: &mut Vec<Diagnostic>) {
        let mut flows = self.flows.iter().peekable();
        let mut fns = self.fns.iter();
        let mut owners: HashMap<String, Vec<(DefId, Span)>> = HashMap::new();
        for &def in &a.exports {
            let mut reported = HashSet::new();
            let mut add = |symbol: String, at| {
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
            if let Some(e) = flows.next_if(|e| e.def == def) {
                for &(row, _, _, when) in API {
                    let present = match when {
                        When::Always => true,
                        When::Config => !e.init.is_empty(),
                        When::Params => !e.params.is_empty(),
                        When::In => e.input.as_ref().is_some_and(|i| i.of.is_some()),
                        When::Out => e.output.of.is_some(),
                        When::Alloc => self.alloc,
                    };
                    if present {
                        add(name(&e.symbol, row), e.at);
                    }
                }
            } else {
                let f = fns.next().expect("exported function in the plan");
                add(f.symbol.clone(), f.at);
            }
        }
    }
}

pub fn plan(m: &Module, panic: PanicMode, alloc: bool, prefix: Option<&str>) -> ExportPlan {
    let symbol = |name: &str, at| {
        let prefix = prefix.unwrap_or_else(|| bug(Some(at), "an export without a `prefix`"));
        format!("{prefix}{}", name.rsplit('.').next().unwrap_or(name))
    };
    let flows = m
        .exports
        .flows
        .iter()
        .map(|&(def, flow)| {
            let meta = &m.flows[flow];
            flow_export(m, def, flow, symbol(&meta.name, meta.name_span))
        })
        .collect();
    let fns = m
        .exports
        .fns
        .iter()
        .map(|&(def, fn_, at)| {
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
            FnExport { def, at, fn_, symbol: symbol(&f.name, at), params, ret }
        })
        .collect();
    ExportPlan { panic, alloc, flows, fns }
}

fn flow_export(m: &Module, def: DefId, flow: usize, symbol: String) -> FlowExport {
    let meta = &m.flows[flow];
    let at = meta.name_span;
    let state = meta.states.iter().find(|(id, _)| *id == meta.fns.state);
    let (_, fields) = state.unwrap_or_else(|| bug(Some(at), "flow without state fields"));
    let mark = |role| {
        let i = fields.iter().position(|f| f.fixed == Some(role));
        i.unwrap_or_else(|| bug(Some(at), format!("flow state without {role:?}")))
    };
    let marks = Marks { poisoned: mark(FixedField::Poisoned), initialized: mark(FixedField::Initialized) };
    let params = meta
        .params
        .iter()
        .map(|(name, ty, p)| (name.clone(), *ty, p.as_ref().map(|p| crate::params::info(m, p))))
        .collect();
    let (input, output) = meta.process_views.as_ref().unwrap_or_else(|| bug(Some(at), "export without `process`"));
    let arg = |p: &crate::lower::flow::ProcessView, of, signals| ProcessArg {
        signals,
        of,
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
        arg(p, p.struct_ty(&m.tys), signals)
    });
    let signals = meta
        .outputs
        .iter()
        .zip(&output.signals)
        .map(|((name, elem, channels), &view)| Signal { name: name.clone(), elem: *elem, channels: *channels, view })
        .collect();
    let output = arg(output, meta.out_is_struct.then_some(output.ty), signals);
    let init = meta.init.clone();
    let bulk = m.bulk_of(m.fn_(meta.fns.init).ret).map(|b| (b.id, mark(FixedField::Bulk)));
    FlowExport { def, at, flow, symbol, init, params, input, output, marks, bulk }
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
