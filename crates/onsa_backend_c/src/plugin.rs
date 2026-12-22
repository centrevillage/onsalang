//! Private adapters from the plugin runtime to the public flow API (§14.3).

use std::collections::HashSet;
use std::fmt::Write as _;

use onsa_core::export::{ApiName::*, ExportPlan, FlowExport, ProcessArg};

use crate::emit::{c_string, f64_lit};
use crate::export::io_struct;

pub struct Plugin<'a> {
    /// Index in `ExportPlan::flows`.
    pub flow: usize,
    pub id: &'a str,
    pub name: &'a str,
    pub vendor: &'a str,
    pub version: &'a str,
    pub category: &'a str,
}

/// `onsa__glue.h` for the package header and the plugins in manifest order.
pub fn glue<'a>(header: &str, plan: &ExportPlan, plugins: impl Iterator<Item = Plugin<'a>>) -> String {
    let mut h = format!("#include \"{header}\"\n");
    let mut rows = String::from("#define ONSA__PLUGINS(X)");
    let mut seen = HashSet::new();
    for p in plugins {
        let e = &plan.flows[p.flow];
        let sym = format!("onsa__{}", e.name(State));
        // SPEC-GAP(S-1469): several descriptors may share one flow.
        if seen.insert(p.flow) {
            adapter(&mut h, e, &sym);
        }
        let [id, name, vendor, version] = [p.id, p.name, p.vendor, p.version].map(c_string);
        let category = p.category.replace('-', "_").to_ascii_uppercase();
        let _ = write!(rows, " \\\n  X({sym}_flow, {id}, {name}, {vendor}, {version}, {category})");
    }
    h.push_str(&rows);
    h.push('\n');
    h
}

struct Ports {
    count: usize,
    channels: u32,
    table: String,
    argument: String,
}

fn ports(e: &FlowExport, arg: Option<&ProcessArg>, output: bool) -> Ports {
    let Some(arg) = arg else {
        return Ports { count: 0, channels: 0, table: "NULL".into(), argument: String::new() };
    };
    let ptr = if output { "c->out" } else { "c->in" };
    let ty = io_struct(e, arg, output);
    let mut channels = 0;
    let mut table = String::from("(const onsa__port[]){");
    let mut fields = Vec::new();
    for signal in &arg.signals {
        let n = signal.channels.unwrap_or(1);
        // SPEC-GAP(S-1469): use the signal name even for a single output.
        let _ = write!(table, " {{ {}, {n} }},", c_string(&signal.name));
        let k = channels;
        fields.push(match (ty, signal.channels) {
            (_, None) => format!("{ptr}[{k}]"),
            (None, Some(_)) => ptr.to_owned(),
            (Some(_), Some(_)) => format!("{{ {ptr}[{k}], {ptr}[{}] }}", k + 1),
        });
        channels += n;
    }
    table.push_str(" }");
    let fields = fields.join(", ");
    let argument = match ty {
        Some(ty) => format!(", &(const {ty}){{ {fields} }}"),
        None => format!(", {fields}"),
    };
    Ports { count: arg.signals.len(), channels, table, argument }
}

fn parameter_table(e: &FlowExport) -> String {
    if e.params.is_empty() {
        return "NULL, 0".into();
    }
    if crate::export::parameters(e).next().is_none() {
        return format!("NULL, sizeof({})", e.name(Params));
    }
    let mut table = String::from("(const onsa__param[]){\n");
    for (i, (_, p)) in crate::export::parameters(e).enumerate() {
        let g = onsa_core::params::grid(p);
        let [base, inc, scale, last] = [g.base, g.inc, g.scale, g.last].map(f64_lit);
        let _ = writeln!(table, "    {{ &{}[{i}], {base}, {inc}, {scale}, {last} }},", e.name(ParamInfo));
    }
    let _ = write!(table, "  }}, sizeof({})", e.name(Params));
    table
}

fn adapter(h: &mut String, e: &FlowExport, sym: &str) {
    let [align, bulk_align, size, bulk_size, init, reset, process, latency] =
        [Align, BulkAlign, Size, BulkSize, Init, Reset, Process, Latency].map(|row| e.name(row));
    let mut args = if e.params.is_empty() { String::new() } else { ", c->params".into() };
    let input = ports(e, e.input.as_ref(), false);
    let output = ports(e, e.output.as_ref(), true);
    let mut input_events = "0, NULL, 0, NULL".to_owned();
    if !e.events.is_empty() {
        let ty = e.name(Event);
        let _ = writeln!(
            h,
            "static void {sym}_put(void* data, uint32_t i, uint32_t pos, uint32_t input, uint32_t v) {{
  {ty}* a = data;
  a[i].pos = pos;
  a[i].input = input;
  switch (input) {{"
        );
        for (k, (name, _)) in e.events.iter().enumerate() {
            let _ = writeln!(h, "    case {k}: a[i].v.{name} = v; break;");
        }
        h.push_str("  }\n}\n");
        input_events = format!("{}, {}, sizeof({ty}), {sym}_put", e.name(EventInCount), e.name(EventInInfo));
        args.push_str(", c->events, c->len");
    }
    args.push_str(&input.argument);
    args.push_str(&output.argument);
    let (output_events, body) = if e.event_out.is_some() {
        let ty = e.name(OutEvent);
        let _ = writeln!(
            h,
            "static void {sym}_get(const void* data, uint32_t i, uint32_t* pos, uint32_t* v) {{
  const {ty}* a = data;
  *pos = a[i].pos;
  *v = a[i].value;
}}"
        );
        let body = format!(
            "{} out = {{ c->output, c->cap, 0 }};
  int result = {process}(s{args}, &out, c->frames);
  c->written = out.len;
  return result;",
            e.name(EventsOut)
        );
        (format!("sizeof({ty}), {sym}_get"), body)
    } else {
        ("0, NULL".into(), format!("return {process}(s{args}, c->frames);"))
    };
    let _ = writeln!(
        h,
        r#"
_Static_assert({align} <= _Alignof(max_align_t) && {bulk_align} <= _Alignof(max_align_t), "malloc");
static int {sym}_init(void* s, void* bulk, float rate) {{ return {init}(s, bulk, rate); }}
static void {sym}_reset(void* s) {{ {reset}(s); }}
static uint32_t {sym}_latency(const void* s) {{ return {latency}(s); }}
static int {sym}_process(void* s, onsa__call* c) {{
  {body}
}}
static const onsa__flow {sym}_flow = {{
  {size}, {bulk_size}, {}, {}, {}, {},
  {},
  {},
  {}, {},
  {input_events}, {output_events}, {}, {},
  {host_count}, {host_count} ? {} : NULL,
  {sym}_init, {sym}_reset, {sym}_process, {sym}_latency,
}};"#,
        input.count,
        output.count,
        input.channels,
        output.channels,
        input.table,
        output.table,
        e.name(ParamCount),
        parameter_table(e),
        e.name(EventOutKind),
        e.name(OutEventsPerFrame),
        e.name(HostInfo),
        host_count = e.name(HostCount),
    );
}
