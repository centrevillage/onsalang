//! The table of the exported flows for the board side of `onsa test --against` (`runtime/c/harness/`).

use std::fmt::Write as _;

use onsa_core::export::{ApiName, ApiName::*, ExportPlan, FlowExport, ProcessArg, name};
use onsa_core::{CTy, FloatKind, Module, TyKind};

use crate::emit::c_string;
use crate::export::io_struct;

/// The tuned C of a flow has the C API of the generated one, with `prefix` in place of the export prefix.
pub struct Tuned {
    /// Index in `ExportPlan::flows`.
    pub flow: usize,
    pub prefix: String,
}

impl Tuned {
    /// `tnd_voice` for the flow `gen_voice`. Its header is `tnd_voice.h`.
    fn symbol(&self, plan: &ExportPlan) -> String {
        let generated = plan.flows[self.flow].name(State);
        let base = generated.strip_prefix(plan.export_prefix.as_deref().unwrap_or_default()).unwrap_or(generated);
        format!("{}{base}", self.prefix)
    }
}

/// The bytes of a scalar in a message.
fn size(m: &Module, ty: CTy) -> u32 {
    match m.tys.kind(ty) {
        TyKind::Unit => 0,
        TyKind::Bool => 1,
        TyKind::Char => 4,
        TyKind::Int(k) => k.bits() / 8,
        TyKind::Float(FloatKind::F32) => 4,
        TyKind::Float(FloatKind::F64) => 8,
        _ => onsa_diag::internal::bug(None, "a value of the C API is not a scalar"),
    }
}

/// Why a flow is left out of the table.
pub fn unsupported(m: &Module, flow: &onsa_core::FlowMeta) -> Option<&'static str> {
    let float = |ty| {
        m.tys.is_float(match *m.tys.kind(ty) {
            TyKind::Array(elem, _) => elem,
            _ => ty,
        })
    };
    if !flow.init.is_empty() {
        Some("an `init` input")
    } else if flow.fns.c_output.is_some() {
        Some("an event output")
    } else if !flow.sig_inputs.iter().all(|&(_, ty)| float(ty)) || !flow.outputs.iter().all(|&(_, ty, _)| float(ty)) {
        Some("a signal that is not floating-point")
    } else {
        None
    }
}

/// The bytes of a sample of each channel, in declaration order.
fn channels(m: &Module, arg: Option<&ProcessArg>) -> Vec<u32> {
    let signals = arg.into_iter().flat_map(|a| &a.signals);
    signals.flat_map(|s| std::iter::repeat_n(size(m, s.elem), s.channels.unwrap_or(1) as usize)).collect()
}

fn argument(m: &Module, e: &FlowExport, arg: Option<&ProcessArg>, output: bool) -> String {
    let Some(arg) = arg else { return String::new() };
    let from = if output { "c->out" } else { "c->in" };
    let ty = io_struct(e, arg, output);
    let mut k = 0;
    let mut fields = Vec::new();
    for s in &arg.signals {
        let n = s.channels.unwrap_or(1);
        let list = (k..k + n).map(|k| format!("{from}[{k}]")).collect::<Vec<_>>().join(", ");
        k += n;
        let c = crate::scalar_c(m.tys.kind(s.elem)).unwrap();
        let of = if output { format!("{c}* const[]") } else { format!("const {c}* const[]") };
        fields.push(match (ty, s.channels) {
            (_, None) => list,
            (None, Some(_)) => format!("({of}){{{list}}}"),
            (Some(_), Some(_)) => format!("{{{list}}}"),
        });
    }
    let fields = fields.join(", ");
    match ty {
        Some(ty) => format!(", c->frames == 0 ? NULL : (const void*)&(const {ty}){{{fields}}}"),
        None => format!(", c->frames == 0 ? NULL : {fields}"),
    }
}

/// `onsa__harness_flows.h`. `hash` identifies the generated C: the computer refuses a harness built from another.
pub fn flows(m: &Module, plan: &ExportPlan, header: &str, tuned: &[Tuned], hash: u64) -> String {
    let mut h = format!("#include \"{header}\"\n");
    let mut included = Vec::new();
    for t in tuned {
        let file = format!("{}.h", t.symbol(plan));
        if !included.contains(&file) {
            let _ = writeln!(h, "#include \"{file}\"");
            included.push(file);
        }
    }
    let mut rows = String::new();
    let [mut state, mut bulk, mut params, mut events] = [const { Vec::<String>::new() }; 4];
    let [mut max_params, mut max_event, mut max_in, mut max_out] = [0; 4];
    let [mut max_ins, mut max_outs] = [1; 2];
    let mut count = 0;
    for (i, e) in plan.flows.iter().enumerate().filter(|(_, e)| unsupported(m, &m.flows[e.flow]).is_none()) {
        let sym = format!("onsa__h{count}");
        count += 1;
        let decode_params = decode_params(&mut h, m, e, &sym, &mut params, &mut max_params);
        let decode_event = decode_event(&mut h, m, e, &sym, &mut events, &mut max_event);

        let implementations = std::iter::once((e.name(State).to_owned(), "generated"))
            .chain(tuned.iter().filter(|t| t.flow == i).map(|t| (t.symbol(plan), t.prefix.as_str())));
        let mut impls = String::new();
        let mut impl_count = 0;
        for (symbol, shown) in implementations {
            implementation(&mut h, m, e, &format!("{sym}_{impl_count}"), &symbol);
            let row = |row: ApiName| name(&symbol, row);
            let [size, align, bulk_size, bulk_align] = [Size, Align, BulkSize, BulkAlign].map(row);
            let _ = writeln!(
                impls,
                "  {{{}, {size}, {align}, {bulk_size}, {bulk_align}, {sym}_{impl_count}_init, {sym}_{impl_count}_reset, {sym}_{impl_count}_latency, {sym}_{impl_count}_process}},",
                c_string(shown)
            );
            state.push(format!("{size} + 3 * {align}"));
            bulk.push(format!("{bulk_size} + 3 * {bulk_align}"));
            impl_count += 1;
        }
        let _ = writeln!(h, "static const onsa__h_impl {sym}_impls[] = {{\n{impls}}};");

        let (ins, outs) = (channels(m, e.input.as_ref()), channels(m, e.output.as_ref()));
        max_in = max_in.max(ins.iter().sum());
        max_out = max_out.max(outs.iter().sum());
        max_ins = max_ins.max(ins.len());
        max_outs = max_outs.max(outs.len());
        let list = |xs: &[u32]| match xs {
            [] => "NULL".to_owned(),
            xs => {
                let xs = xs.iter().map(u32::to_string).collect::<Vec<_>>().join(", ");
                format!("(const uint8_t[]){{{xs}}}")
            }
        };
        let _ = writeln!(
            rows,
            "  {{{}, {sym}_impls, {impl_count}, {decode_params}, {decode_event}, {}, {}, {}, {}}},",
            c_string(&m.flows[e.flow].name),
            list(&ins),
            list(&outs),
            ins.len(),
            outs.len()
        );
    }
    let bytes = hash.to_le_bytes().map(|b| format!("0x{b:02x}")).join(", ");
    let _ = writeln!(h, "static const uint8_t onsa__h_hash[8] = {{{bytes}}};");
    let _ = writeln!(h, "static const onsa__h_flow onsa__h_flows[] = {{\n{rows}}};");
    for (of, members) in [("state", &state), ("bulk", &bulk)] {
        let _ = writeln!(h, "typedef union onsa__h_{of} {{");
        for (i, n) in members.iter().enumerate() {
            let b = if i == 0 { String::new() } else { i.to_string() };
            let _ = writeln!(h, "  uint8_t b{b}[2 * ONSA__H_GUARD + {n}];");
        }
        let _ = writeln!(h, "}} onsa__h_{of};");
    }
    for (of, members) in [("params", &params), ("events", &events)] {
        let _ = writeln!(h, "typedef union onsa__h_{of} {{\n  uint8_t none;");
        for (i, ty) in members.iter().enumerate() {
            let _ = writeln!(h, "  {ty} x{i}{};", if of == "events" { "[ONSA_HARNESS_MAX_EVENTS]" } else { "" });
        }
        let _ = writeln!(h, "}} onsa__h_{of};");
    }
    let _ = write!(
        h,
        "/* The most bytes in a message: the params, one event, one frame of each side. */
#define ONSA__H_PARAMS {max_params}
#define ONSA__H_EVENT {max_event}
#define ONSA__H_IN {max_in}
#define ONSA__H_OUT {max_out}
#define ONSA__H_CHANNELS_IN {max_ins}
#define ONSA__H_CHANNELS_OUT {max_outs}
#define ONSA__H_FLOWS {count}
"
    );
    h
}

fn implementation(h: &mut String, m: &Module, e: &FlowExport, sym: &str, symbol: &str) {
    let [init, reset, latency, process] = [Init, Reset, Latency, Process].map(|row| name(symbol, row));
    let state = crate::export::state_adapter(sym, [&init, &reset, &latency]);
    let mut args = crate::export::adapter_args(e);
    args.push_str(&argument(m, e, e.input.as_ref(), false));
    args.push_str(&argument(m, e, e.output.as_ref(), true));
    let _ = writeln!(
        h,
        "{state}
static int {sym}_process(void* s, const onsa__h_call* c) {{ return {process}(s{args}, c->frames); }}"
    );
}

fn decode_params(
    h: &mut String,
    m: &Module,
    e: &FlowExport,
    sym: &str,
    types: &mut Vec<String>,
    max: &mut u32,
) -> String {
    if e.params.is_empty() {
        return "NULL".into();
    }
    let ty = e.name(Params);
    let _ = writeln!(h, "static const uint8_t* {sym}_params(void* to, const uint8_t* p) {{\n  {ty}* x = to;");
    let mut total = 0;
    e.param_fields(m, |name, ty, _, meta| {
        let n = size(m, ty);
        // wire::write sends a little-endian u32 tag. Copy only the public field's low bytes.
        let (field, bytes) = match meta {
            Some(onsa_core::params::ParamInputMeta::Param(p)) => {
                (crate::param_field(p).c_name, if p.enumeration.is_some() { 4 } else { n })
            }
            _ => (name.to_owned(), n),
        };
        let _ = writeln!(h, "  memcpy(&x->{field}, p + {total}, {n});");
        total += bytes;
    });
    let _ = writeln!(h, "  return p + {total};\n}}");
    types.push(ty.into());
    *max = total.max(*max);
    format!("{sym}_params")
}

fn decode_event(
    h: &mut String,
    m: &Module,
    e: &FlowExport,
    sym: &str,
    types: &mut Vec<String>,
    max: &mut u32,
) -> String {
    if e.events.is_empty() {
        return "NULL".into();
    }
    let ty = e.name(Event);
    let _ = writeln!(
        h,
        "static const uint8_t* {sym}_event(void* events, uint32_t i, const uint8_t* p) {{
  {ty}* x = ({ty}*)events + i;
  memcpy(&x->pos, p, 4);
  memcpy(&x->input, p + 4, 4);
  switch (x->input) {{"
    );
    for (k, (field, t)) in e.events.iter().enumerate() {
        let n = size(m, *t);
        if n != 0 {
            let _ = writeln!(h, "    case {k}: memcpy(&x->v.{field}, p + 8, {n}); return p + {};", 8 + n);
        }
        *max = (8 + n).max(*max);
    }
    let _ = writeln!(h, "    default: return p + 8;\n  }}\n}}");
    types.push(ty.into());
    format!("{sym}_event")
}
