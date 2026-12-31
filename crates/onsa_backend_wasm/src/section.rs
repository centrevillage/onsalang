//! The one UTF-8 metadata section (§14.4). Struct order is the JSON field order.
use super::*;
use export::{ApiName, FlowExport, ProcessArg};
use params::{KnobDefault, ParamInputMeta, ParamNumberIface, export_text, json_number};
use serde::Serialize;

/// The licenses of the ported code of std (R-651, S-1471): they go with a copy of the code.
const NOTICE: &str = include_str!("../../../std/math/NOTICE");

#[derive(Serialize)]
struct Section<'a> {
    abi: u32,
    flows: Vec<Flow<'a>>,
    fns: Vec<Function<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    notices: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    wasm_only: Option<Vec<(&'a str, String)>>,
}

#[derive(Serialize)]
struct Flow<'a> {
    name: &'a str,
    flow: &'a str,
    size: u32,
    align: u32,
    bulk_size: u32,
    bulk_align: u32,
    init: Vec<&'static str>,
    process: Vec<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    config: Option<Record<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    params: Option<Record<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    events: Option<Events<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    input: Option<Signals<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    output: Option<Signals<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    events_out: Option<EventsOut>,
}

#[derive(Serialize)]
struct Function<'a> {
    name: &'a str,
    r#fn: &'a str,
    args: Vec<String>,
    params: Vec<Field<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    ret: Option<String>,
}

#[derive(Serialize)]
struct Record<'a> {
    size: u32,
    align: u32,
    fields: Vec<Field<'a>>,
}

#[derive(Serialize)]
struct Events<'a> {
    size: u32,
    align: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    value: Option<u32>,
    inputs: Vec<Field<'a>>,
}

#[derive(Serialize)]
struct EventsOut {
    ty: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    leaves: Option<Vec<(u32, String)>>,
    per_frame: u32,
    size: u32,
    align: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    value: Option<u32>,
}

#[derive(Serialize)]
struct Signals<'a> {
    r#struct: bool,
    signals: Vec<Field<'a>>,
}

#[derive(Serialize, Default)]
struct Field<'a> {
    name: std::borrow::Cow<'a, str>,
    ty: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    leaves: Option<Vec<(u32, String)>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    offset: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    param: Option<Parameter<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    host: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    channels: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mode: Option<&'static str>,
}

#[derive(Serialize)]
struct Parameter<'a> {
    id: &'a str,
    number: u32,
    unit: &'a str,
    label: &'a str,
    // SPEC-GAP(S-1621): group belongs to param, and enums have no step.
    group: &'a str,
    #[serde(flatten)]
    bounds: Option<Bounds>,
    #[serde(skip_serializing_if = "Option::is_none")]
    default: Option<ParamNumberIface>,
    #[serde(skip_serializing_if = "Option::is_none")]
    step: Option<ParamNumberIface>,
    scale: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    values: Option<Vec<EnumValue<'a>>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    grid: Option<params::Grid>,
}

#[derive(Serialize)]
struct EnumValue<'a> {
    id: u32,
    label: &'a str,
}

#[derive(Serialize)]
struct Bounds {
    min: ParamNumberIface,
    max: ParamNumberIface,
}

fn parameter<'a>(m: &Module, p: &'a Knob) -> Parameter<'a> {
    use ParamKey::*;
    let (bounds, default) = if let Some(v) = &p.enumeration {
        let Some(KnobDefault::Variant(id)) = p.default_value(m) else { unreachable!() };
        let int = |n: u32| ParamNumberIface::Int(n.into());
        (Some(Bounds { min: int(v.min), max: int(v.max) }), Some(int(id)))
    } else {
        let bounds = (p.kind != ParamKind::Bool)
            .then(|| Bounds { min: json_number(p, Min).unwrap(), max: json_number(p, Max).unwrap() });
        (bounds, json_number(p, Default))
    };
    Parameter {
        id: &p.id,
        number: p.number,
        unit: export_text(p, Unit),
        label: &p.label,
        group: &p.group,
        bounds,
        default,
        step: json_number(p, Step),
        scale: export_text(p, Scale),
        // SPEC-GAP(S-1619): pairs in declaration order.
        values: p
            .enumeration
            .as_ref()
            .map(|v| v.variants.iter().map(|x| EnumValue { id: x.id, label: &x.label }).collect()),
        grid: None,
    }
}

// Only private renders have aggregates here. Offsets are relative to the
// field or event value, in wire::write order (no padding on the wire).
fn leaves(m: &Module, ty: CTy) -> Option<Vec<(u32, String)>> {
    fn append(m: &Module, ty: CTy, base: u32, out: &mut Vec<(u32, String)>) {
        match *m.tys.kind(m.event_storage(ty)) {
            TyKind::Struct(id) => {
                let TypeDefKind::Struct { fields } = &m.ty(id).kind else { unreachable!() };
                for (&(_, t), &offset) in fields.iter().zip(&m.layouts().offsets[id.0 as usize]) {
                    append(m, t, base + offset, out);
                }
            }
            TyKind::Tuple(ref ts) => {
                for (&t, offset) in ts.iter().zip(m.layouts().record_offsets(ts)) {
                    append(m, t, base + offset, out);
                }
            }
            TyKind::Array(t, n) => {
                for i in 0..n {
                    append(m, t, base + i * size_align(m, t).0, out);
                }
            }
            TyKind::Unit => {}
            _ => out.push((base, dump::type_name(m, ty))),
        }
    }
    if !m.tys.is_aggregate(m.event_storage(ty)) {
        return None;
    }
    let mut out = Vec::new();
    append(m, ty, 0, &mut out);
    Some(out)
}

fn field<'a>(m: &Module, name: &'a str, ty: CTy) -> Field<'a> {
    Field { name: name.into(), ty: dump::type_name(m, ty), leaves: leaves(m, ty), ..Default::default() }
}

fn signals<'a>(m: &Module, arg: &'a ProcessArg) -> Signals<'a> {
    let signals = arg.signals.iter().map(|s| Field { channels: s.channels, ..field(m, &s.name, s.elem) }).collect();
    Signals { r#struct: arg.of.is_some(), signals }
}

fn record<'a>(m: &Module, ty: CTy, id: TypeId, fields: impl Iterator<Item = Field<'a>>) -> Record<'a> {
    let (size, align) = size_align(m, ty);
    let offsets = &m.layouts().offsets[id.0 as usize];
    let fields = fields.enumerate().map(|(i, f)| Field { offset: Some(offsets[i]), ..f }).collect();
    Record { size, align, fields }
}

fn params_record<'a>(m: &Module, e: &'a FlowExport, ty: CTy) -> Record<'a> {
    let (size, align) = size_align(m, ty);
    let mut fields = Vec::new();
    e.param_fields(m, |name, ty, offset, meta| {
        let mut item = field(m, name, ty);
        item.offset = Some(offset);
        match meta {
            Some(ParamInputMeta::Param(p)) => {
                item.name = p.code_path().into();
                item.param = p.has_metadata().then(|| parameter(m, p));
            }
            Some(ParamInputMeta::Host(h)) => item.host = Some(h.name()),
            None => {}
        }
        fields.push(item);
    });
    Record { size, align, fields }
}

fn flow<'a>(m: &'a Module, e: &'a FlowExport) -> Flow<'a> {
    let meta = &m.flows[e.flow];
    let f = &meta.fns;
    let init = m.fn_(f.init);
    let (size, align) = size_align(m, init.ret);
    let (bulk_size, bulk_align) = target::bulk_size_align(m, init.ret);
    let config = f.config.map(|id| record(m, init.params[0].ty, id, e.init.iter().map(|(n, t)| field(m, n, *t))));
    let params = f.params.map(|_| params_record(m, e, m.fn_(f.c_process().unwrap()).params[1].ty));
    let events = e.event_ty.map(|(ty, _)| {
        let (size, align) = size_align(m, ty);
        let value = e.events.iter().any(|&(_, t)| t != Types::UNIT).then(|| m.layouts().payload_offset(m, ty));
        let inputs = export::event_inputs(m, f).map(|i| field(m, i.name, i.declared)).collect();
        Events { size, align, value, inputs }
    });
    let events_out = meta.out_per_frame.map(|per_frame| {
        let output = m.fn_(f.c_process().unwrap()).params.last().unwrap();
        let TyKind::Span(elem) = *m.tys.kind(output.ty) else { unreachable!() };
        let (size, align) = size_align(m, elem);
        let (ty, value) = if let Some(o) = e.event_out {
            (o.value, m.layouts().offsets[o.element.0 as usize].get(1).copied())
        } else {
            // A private flow writes the Onsa tuple (position, value) directly.
            let TyKind::Tuple(ts) = m.tys.kind(elem) else { unreachable!() };
            (ts[1], Some(m.layouts().record_offsets(ts)[1]))
        };
        EventsOut { ty: dump::type_name(m, ty), leaves: leaves(m, ty), per_frame, size, align, value }
    });
    Flow {
        name: e.name(ApiName::State),
        flow: &meta.name,
        size,
        align,
        bulk_size,
        bulk_align,
        init: e.init_args().iter().map(|a| a.name()).collect(),
        process: e.process_args().iter().map(|a| a.name()).collect(),
        config,
        params,
        events,
        input: e.input.as_ref().map(|a| signals(m, a)),
        output: e.output.as_ref().map(|a| signals(m, a)),
        events_out,
    }
}

fn section<'a>(m: &'a Module, plan: &'a ExportPlan, ported: bool) -> Section<'a> {
    let flows = plan.flows.iter().map(|e| flow(m, e)).collect();
    let fns = plan
        .fns
        .iter()
        .map(|e| {
            let f = m.fn_(e.fn_);
            let args = e.header_names(&e.c_args()).1;
            let params = e
                .params
                .iter()
                .zip(&f.params)
                .map(|(p, a)| Field { mode: (a.mode == Mode::Inout).then_some("inout"), ..field(m, &p.name, a.ty) })
                .collect();
            Function { name: &e.symbol, r#fn: &f.name, args, params, ret: e.ret.map(|t| dump::type_name(m, t)) }
        })
        .collect();
    let notices = ported.then_some(NOTICE);
    Section { abi: export::ABI_VERSION, flows, fns, notices, wasm_only: None }
}

/// The §14.4 table for a C build, with the module's own layout.
pub fn table(m: &Module, plan: &ExportPlan) -> String {
    json(m, plan, false)
}

pub(super) fn json(m: &Module, plan: &ExportPlan, ported: bool) -> String {
    serde_json::to_string(&section(m, plan, ported)).unwrap()
}

// S-1488 (7). Keep the first reason in declaration order.
fn wasm_only(m: &Module, e: &FlowExport, params: Option<&Record>) -> Option<String> {
    for (side, arg) in [("the input", &e.input), ("the output", &e.output)] {
        for s in arg.iter().flat_map(|a| &a.signals) {
            let name = &s.name;
            if s.elem != Types::float(FloatKind::F32) {
                let ty = dump::type_name(m, s.elem);
                return Some(format!("{side} `{name}` is `{ty}` (the wrapper takes `F32`)"));
            }
            if let Some(n @ 3..) = s.channels {
                return Some(format!("{side} `{name}` has {n} channels (the wrapper takes 1 or 2)"));
            }
        }
    }
    let fields = params.iter().flat_map(|r| &r.fields).filter_map(|field| field.param.as_ref());
    fields.zip(export::parameters(e)).find_map(|(field, (_, p))| {
        if p.kind == ParamKind::Float(FloatKind::F64) {
            return Some(format!("the parameter `{}` is `F64`", p.code_path()));
        }
        // §14.4: AudioParam is single precision. The bounds include enum IDs.
        use ParamNumberIface::Int;
        let Bounds { min: Int(min), max: Int(max) } = field.bounds.as_ref()? else { return None };
        (min.abs().max(max.abs()) > 1 << 24)
            .then(|| format!("the parameter `{}` has a min or max whose absolute value exceeds 2^24", p.code_path()))
    })
}

/// The ES module and the notes for flows available through the raw ABI only.
pub fn worklet(m: &Module, plan: &ExportPlan) -> (String, Vec<String>) {
    let mut table = section(m, plan, false);
    let mut notes = Vec::new();
    let mut excluded = Vec::new();
    for (f, e) in table.flows.iter_mut().zip(&plan.flows) {
        if let Some(reason) = wasm_only(m, e, f.params.as_ref()) {
            notes.push(format!("`{}` is in the .wasm only, not in the wrapper: {reason}", f.flow));
            excluded.push((f.name, reason));
        } else if let Some(record) = &mut f.params {
            let fields = record.fields.iter_mut().filter_map(|field| field.param.as_mut());
            for (field, (_, p)) in fields.zip(export::parameters(e)) {
                field.grid = Some(params::grid(p));
            }
        }
    }
    table.wasm_only = Some(excluded);
    let json = serde_json::to_string(&table).unwrap();
    let js = include_str!("../../../runtime/js/onsa_worklet.js");
    (format!("const TABLE = {json};\n{js}"), notes)
}
