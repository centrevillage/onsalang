//! Public metadata of every exported flow (§14.2).
use std::fmt::Write as _;

use crate::emit::{Cx, f64_lit, int_lit};
use onsa_core::export::{ApiName::*, FlowExport};
use onsa_core::params::export_text;
use onsa_core::{HostKind, IntKind, Knob, ParamKey, ParamKey::*, ParamKind, ParamNumber};

pub(crate) use onsa_core::export::parameters;

pub(super) fn enum_values(cx: &mut Cx) -> String {
    let mut s = String::new();
    let mut seen = std::collections::HashSet::new();
    for v in cx.plan.flows.iter().flat_map(parameters).filter_map(|(_, p)| p.enumeration.as_ref()) {
        if seen.insert(v.def) {
            let name = &cx.names.enum_values[&v.def];
            let _ = writeln!(s, "static const onsa_enum_value {name}[] = {{");
            // SPEC-GAP(S-1619): (label, ID) in declaration order, terminated by a NULL label.
            for x in &v.variants {
                let _ = writeln!(s, "  {{ {}, UINT32_C({}) }},", cx.string(&x.label), x.id);
            }
            s.push_str("  { NULL, 0 }\n};\n");
        }
    }
    s
}

/// The rows of the table of hosts, in the order of the fields of `Params` (§14.2).
fn hosts(e: &FlowExport) -> impl Iterator<Item = (&str, HostKind)> {
    e.params.iter().filter_map(|(name, _, host)| Some((name.as_str(), (*host)?)))
}

fn event_kind(cx: &mut Cx, t: onsa_core::CTy) -> String {
    match cx.m.std_event(t) {
        Some(onsa_core::StdEvent::MidiMessage) => "ONSA_EVENT_MIDI_MESSAGE".into(),
        Some(onsa_core::StdEvent::TransportEvent) => "ONSA_EVENT_TRANSPORT_EVENT".into(),
        None => format!("ONSA_EVENT_{}", cx.names.tag(t).to_ascii_uppercase()),
    }
}

pub(super) fn macros(cx: &mut Cx, h: &mut String, e: &FlowExport) {
    let _ = writeln!(h, "#define {} {}", e.name(ParamCount), parameters(e).count());
    let _ = writeln!(h, "#define {} {}", e.name(HostCount), hosts(e).count());
    let _ = writeln!(h, "#define {} {}", e.name(EventInCount), e.events.len());
    for (i, name) in e.event_macros().iter().enumerate() {
        let _ = writeln!(h, "#define {name} {i}");
    }
    let kind = e.event_out.map_or_else(|| "ONSA_EVENT_NONE".into(), |o| event_kind(cx, o.value));
    let _ = writeln!(h, "#define {} {kind}", e.name(EventOutKind));
    let _ = writeln!(h, "#define {} {}\n", e.name(OutEventsPerFrame), e.event_out.map_or(0, |o| o.per_frame));
}

pub(super) fn declarations(h: &mut String, e: &FlowExport) {
    let _ = writeln!(h, "extern const onsa_param_info {}[];", e.name(ParamInfo));
    let _ = writeln!(h, "extern const onsa_host_info {}[];", e.name(HostInfo));
    let _ = writeln!(h, "extern const onsa_event_in_info {}[];", e.name(EventInInfo));
    let _ = writeln!(h, "int {}(uint32_t number);", e.name(ParamIndex));
    let _ = writeln!(h, "uint32_t {}(const {}* s);", e.name(Latency), e.name(State));
}

pub(super) fn definitions(cx: &mut Cx, s: &mut String, e: &FlowExport) {
    // ISO C has no empty arrays. Only the first COUNT entries are public.
    let empty = "[1] = { { 0 } };";
    let info = e.name(HostInfo);
    let count = hosts(e).count();
    if count == 0 {
        let _ = writeln!(s, "const onsa_host_info {info}{empty}");
    } else {
        let _ = writeln!(s, "const onsa_host_info {info}[{count}] = {{");
        for (name, k) in hosts(e) {
            let kind = k.name().to_ascii_uppercase();
            let _ = writeln!(
                s,
                "  {{ {}, (uint32_t)offsetof({}, {name}), ONSA_HOST_{kind} }},",
                cx.string(name),
                e.name(Params)
            );
        }
        s.push_str("};\n");
    }
    let info = e.name(EventInInfo);
    if e.events.is_empty() {
        let _ = writeln!(s, "const onsa_event_in_info {info}{empty}");
    } else {
        let _ = writeln!(s, "const onsa_event_in_info {info}[] = {{");
        for input in onsa_core::export::event_inputs(cx.m, &cx.m.flows[e.flow].fns) {
            let _ = writeln!(s, "  {{ {}, {} }},", cx.string(input.name), event_kind(cx, input.declared));
        }
        s.push_str("};\n");
    }
    let body = match &e.latency {
        Some(l) => {
            let fence = super::fence(false);
            let field = cx.names.member(cx.m.flows[e.flow].fns.state, l.field);
            format!("{fence} uint32_t latency = s->{field}; {fence} return latency;")
        }
        None => "(void)s; return 0;".into(),
    };
    let _ = writeln!(s, "uint32_t {}(const {}* s) {{ {body} }}", e.name(Latency), e.name(State));
    let table = e.name(ParamInfo);
    let index = e.name(ParamIndex);
    let count = parameters(e).count();
    if count == 0 {
        let _ = writeln!(s, "const onsa_param_info {table}{empty}");
        let _ = writeln!(s, "int {index}(uint32_t number) {{ (void)number; return -1; }}\n");
        return;
    }
    let _ = writeln!(s, "const onsa_param_info {table}[{count}] = {{");
    for (_, p) in parameters(e) {
        let field = super::params::field(p);
        let name = field.c_name;
        let (kind, value) = value(cx, p);
        let _ = writeln!(
            s,
            "  {{ {}, {}, UINT32_C({}), (uint32_t)offsetof({}, {name}), {}, {}, {}, ONSA_PARAM_{kind}, {{ {value} }} }},",
            cx.string(&field.name),
            cx.string(&p.id),
            p.number,
            e.name(Params),
            cx.string(export_text(p, Unit)),
            cx.string(&p.label),
            cx.string(&p.group)
        );
    }
    let _ = writeln!(s, "}};\nint {index}(uint32_t number) {{\n  switch (number) {{");
    for (i, (_, p)) in parameters(e).enumerate() {
        let _ = writeln!(s, "    case UINT32_C({}): return {i};", p.number);
    }
    s.push_str("    default: return -1;\n  }\n}\n\n");
}

fn value(cx: &Cx, p: &Knob) -> (&'static str, String) {
    if let Some(v) = &p.enumeration {
        let Some(onsa_core::params::KnobDefault::Variant(def)) = p.default_value(cx.m) else { unreachable!() };
        let (min, max, name) = (v.min, v.max, &cx.names.enum_values[&v.def]);
        return (v.public_kind().name(), format!(".i = {{ {min}, {max}, {def}, 1, ONSA_PARAM_LINEAR, {name} }}"));
    }
    let scale = if export_text(p, Scale) == ParamKey::LOG_SCALE { "ONSA_PARAM_LOG" } else { "ONSA_PARAM_LINEAR" };
    // A range without a default is for audition only: --set is required and snap ignores def.
    let def = p.number(Default).or_else(|| p.number(Min)).unwrap();
    match p.kind {
        ParamKind::Float(k) => {
            let lit = |n| match n {
                ParamNumber::Float(x) => f64_lit(x),
                _ => unreachable!("checked floating-point parameter"),
            };
            let min = lit(p.number(Min).unwrap());
            let max = lit(p.number(Max).unwrap());
            let step = p.number(Step).map_or_else(|| "0".into(), lit);
            (k.name(), format!(".f = {{ {min}, {max}, {}, {step}, {scale} }}", lit(def)))
        }
        ParamKind::Int(k) => {
            let lit = |n| match n {
                ParamNumber::Int(x) => int_lit(IntKind::I64, x),
                _ => unreachable!("checked integer parameter"),
            };
            let min = lit(p.number(Min).unwrap());
            let max = lit(p.number(Max).unwrap());
            let step = lit(p.number(Step).unwrap_or(ParamNumber::Int(1)));
            (k.name(), format!(".i = {{ {min}, {max}, {}, {step}, {scale}, NULL }}", lit(def)))
        }
        ParamKind::Bool => {
            let ParamNumber::Bool(x) = def else { unreachable!("checked boolean parameter") };
            ("BOOL", format!(".b = {{ {x} }}"))
        }
    }
}
