//! Exports of the package (§14.2), before and after target placement.

use crate::{CTy, DefId, FixedField, FnId, Mode, Module, ParamInfo, TyKind, TypeId, Types};
use onsa_diag::Span;
use onsa_diag::internal::bug;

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
    pub upper: String,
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

/// Keep the existing C spelling of the last component until the name table.
pub fn plan(m: &Module, panic: PanicMode, alloc: bool, symbol: impl Fn(&str) -> String) -> ExportPlan {
    let short = |name: &str| symbol(name.rsplit('.').next().unwrap_or(name));
    let flows = m
        .exports
        .flows
        .iter()
        .map(|&(def, flow)| {
            let meta = &m.flows[flow];
            let symbol = short(&meta.name);
            let upper =
                symbol.chars().map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_uppercase() } else { '_' }).collect();
            flow_export(m, def, flow, symbol, upper)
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
            FnExport { def, at, fn_, symbol: short(&f.name), params, ret }
        })
        .collect();
    ExportPlan { panic, alloc, flows, fns }
}

fn flow_export(m: &Module, def: DefId, flow: usize, symbol: String, upper: String) -> FlowExport {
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
    FlowExport { def, at, flow, symbol, upper, init, params, input, output, marks, bulk }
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
