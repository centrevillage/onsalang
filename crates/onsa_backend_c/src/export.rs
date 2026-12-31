//! Export wrappers and headers (T4-3, spec §14.2): the public C API of each
//! exported flow and function.

use std::fmt::Write as _;

use onsa_core::{CTy, TyKind};

use crate::emit::{Cx, R};
use crate::names::Scope;
use onsa_core::export::{ApiName, ApiName::*, FlowArg, FlowExport, FnCArg, FnExport, ProcessArg, Signal};

use crate::{IoArg, IoShape, PanicMode, ProcessArgs};

mod params;
mod table;
pub(crate) use table::parameters;

use onsa_core::export::ABI_VERSION;

use onsa_core::export::{PARAM_DUE, POISONED, READY};

#[test]
fn abi_version_matches_runtime_header() {
    let define = format!("#define ONSA_ABI_VERSION {ABI_VERSION}");
    assert!(crate::PUBLIC_HEADER.lines().any(|line| line == define));
}

/// One header per package (§14.2), in declaration order within each group.
/// The wrappers are emitted in the same order as their declarations.
pub(crate) fn package_header(
    cx: &mut Cx,
    prefix: &str,
    unit: &mut crate::CUnit,
    diags: &mut Vec<onsa_diag::Diagnostic>,
) -> Vec<String> {
    let header = format!("{}.h", crate::CUnit::stem(prefix, &cx.opts.package));
    let mut h = format!(
        "#pragma once\n#include \"{}\"\n#if ONSA_ABI_VERSION != {ABI_VERSION}\n\
         #error \"{header} needs ONSA_ABI_VERSION {ABI_VERSION}\"\n#endif\n\
         #ifdef __cplusplus\nextern \"C\" {{\n#endif\n",
        crate::RUNTIME_HEADER_NAME
    );
    let mut bodies = Vec::new();
    if cx.plan.flows.iter().any(FlowExport::grouped) {
        bodies.push(table::enum_values(cx));
    }
    for e in &cx.plan.flows {
        let (api, body) = flow_header(cx, e, &header, &mut h);
        unit.flows.push(api);
        match body {
            Ok(body) => bodies.push(body),
            Err(d) => diags.push(d),
        }
    }
    if !cx.plan.fns.is_empty() {
        h.push('\n');
        let (apis, body) = fn_header(cx, &cx.plan.fns, &header, &mut h);
        unit.fns = apis;
        bodies.push(body);
    }
    h.push_str("\n#ifdef __cplusplus\n}\n#endif\n");
    unit.headers.push((header, h));
    bodies
}

fn flow_header(cx: &mut Cx, e: &FlowExport, header: &str, h: &mut String) -> (crate::FlowApi, R<String>) {
    let meta = &cx.m.flows[e.flow];
    let fns = &meta.fns;
    let sym = e.name(State);
    let params_ty = e.name(Params);
    let init = e.name(Init);
    let reset = e.name(Reset);
    let process_name = e.name(Process);
    let size_name = e.name(Size);
    let align_name = e.name(Align);
    let bulk_size_name = e.name(BulkSize);
    let bulk_align_name = e.name(BulkAlign);
    let _ = writeln!(h, "\n/* flow `{}` */", meta.name);
    let state = cx.m.fn_(fns.init).ret;
    let (size, align) = onsa_core::size_align(cx.m, state);
    let (bulk_size, bulk_align) = onsa_core::target::bulk_size_align(cx.m, state);
    let _ = writeln!(h, "#define {size_name}      {size}   /* bytes of the fast region (spec §12.4) */");
    let _ = writeln!(h, "#define {bulk_size_name} {bulk_size}   /* bytes of the bulk region */");
    let _ = writeln!(h, "#define {align_name}     {align}");
    let _ = writeln!(h, "#define {bulk_align_name} {bulk_align}");
    table::macros(cx, h, e);
    let _ = writeln!(h, "typedef struct {sym} {sym};   /* the state (fast region); opaque */");
    let params_fields = fns.params.map(|_| input_struct(cx, e, h, Params, e.params.iter().map(|(n, t, _)| (n, *t))));
    let config_fields = fns.config.map(|_| input_struct(cx, e, h, Config, e.init.iter().map(|(n, t)| (n, *t))));
    let io = process_io(cx, e, h);
    h.push('\n');
    let init_args = flow_decls(e, e.init_args(), &io.api);
    let new_args = flow_decls(e, &e.init_args()[2..], &io.api);
    let _ = writeln!(
        h,
        "/* Memory is the caller's: `s` has {size_name} bytes aligned to {align_name}.\n * `bulk` has {bulk_size_name} bytes aligned to {bulk_align_name} (NULL allowed when size is 0).\n * Use character arrays (including struct or union members) or storage with no declared type (e.g. malloc).\n * Access bytes via character types, memcpy or assignment of a struct containing the array.\n * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */"
    );
    // §14.2, S-1425: the host keeps the regions of a state and the other arguments apart.
    let state = if e.bulk.is_some() {
        "The fast and bulk regions of a state must not overlap each other or"
    } else {
        "The state must not overlap"
    };
    let _ = writeln!(h, "/* {state} the memory of any other argument (cfg, params, events, buffers). Not checked. */");
    // §14.2, S-1426: a call that may change a state has it alone; the latency may be read beside it.
    h.push_str("/* While init, reset, process or free runs on a state, nothing else (the panic handler, an interrupt, another thread) may touch that state; latency may run beside reset and process. Not checked. */\n");
    let _ = writeln!(
        h,
        "/* 0: ok, 1: `init` panicked (panic = \"poison\" only).\n * The host must supply non-NULL `bulk` and `cfg` when required. This is not checked.\n * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */"
    );
    let _ = writeln!(h, "int  {init}({init_args});");
    let defaults = fns.params_default.is_some() || e.grouped();
    let keep = match (fns.params, defaults) {
        (_, true) => ", keeping the params given (the defaults after a failure)",
        (Some(_), false) => ", keeping the params given (none after a failure)",
        (None, false) => "",
    };
    let _ = writeln!(
        h,
        "void {reset}({sym}* s);   /* back to the state after _init{keep}; no effect on an uninitialized instance */"
    );
    if defaults {
        let params_default = e.name(ParamsDefault);
        let _ = writeln!(h, "void {params_default}({params_ty}* p);");
    }
    let (duty, note) = if defaults {
        (
            ", supply `params` on changes",
            "\n * `params` may be NULL: the values given before; the defaults when none were given since _init, or since the _reset after a failure.",
        )
    } else if fns.params.is_some() {
        (", supply `params` at first and on changes", "\n * Supply them again after a reset following a failure.")
    } else {
        (" and `params` (if present)", "")
    };
    let _ = writeln!(
        h,
        "/* 0: ok, 1: poisoned or uninitialized. On 1 all outputs are zero.\n * Host duties (unchecked): non-NULL `s`{duty}, at least `frames` elements per sample buffer.{note}\n * No overlap except between read-only arguments or an in-place input/output pair\n * with the same pointer and element type. Sample pointers may be NULL when `frames` is zero. */"
    );
    let _ = writeln!(h, "int  {process_name}({});", io.decls);
    table::declarations(h, e);
    if cx.plan.alloc {
        let new = e.name(New);
        let free = e.name(Free);
        let _ = writeln!(h, "\n/* Convenience on targets with a heap. */");
        let _ = writeln!(h, "{sym}* {new}({new_args});   /* NULL when out of memory or `init` panicked */");
        let _ = writeln!(h, "void {free}({sym}* s);");
    }
    let wrappers = wrappers(cx, e, &init_args, &new_args, &io);
    let api = crate::FlowApi {
        flow: meta.name.clone(),
        symbol: sym.to_owned(),
        header: header.to_string(),
        config_fields,
        params_fields,
        process_args: io.api,
    };
    (api, wrappers)
}

fn input_struct<'a>(
    cx: &mut Cx,
    e: &FlowExport,
    h: &mut String,
    row: ApiName,
    inputs: impl Iterator<Item = (&'a String, CTy)>,
) -> Vec<crate::ApiField> {
    let ty = e.name(row);
    let _ = write!(h, "typedef struct {ty} {{");
    let mut fields = Vec::new();
    for (i, (name, t)) in inputs.enumerate() {
        if row == Params
            && let Some(rows) = e.knobs.leaves(i)
            && rows.first().is_some_and(|p| !p.is_flat())
        {
            params::declare(h, &mut fields, rows);
            continue;
        }
        let tn = scalar_c(cx, t, e.at, name);
        let _ = write!(h, " {tn} {name};");
        fields.push(crate::ApiField { name: name.clone(), c_name: name.clone(), c_type: tn });
    }
    let _ = writeln!(h, " }} {ty};");
    fields
}

fn scalar_c(cx: &mut Cx, ty: CTy, at: onsa_diag::Span, name: &str) -> String {
    if !cx.m.tys.is_scalar(ty) {
        onsa_diag::internal::bug(Some(at), format!("non-scalar type of `{name}` in an exported flow"));
    }
    cx.names.name(ty)
}

/// One signal of `process`: a `Span` / planar parameter of the C API.
struct IoParam {
    /// C expression of the signal in the wrapper, e.g. `input->left`.
    path: String,
    /// The type of the parameter or field: `Span[T]` or `[Span[T]; n]`.
    ty: CTy,
    elem: CTy,
    planar: Option<u32>,
    output: bool,
}

impl IoParam {
    fn new(signal: &Signal, output: bool, path: String) -> Self {
        let Signal { elem, channels, view, .. } = signal;
        Self { path, elem: *elem, planar: *channels, ty: *view, output }
    }
}

/// One parameter of the Core `process` after the state and the
/// parameters: the signals `signals` of [`ProcessIo::params`], and the
/// struct of an `In` or `Out` (§11.6) that holds them.
struct IoGroup {
    signals: std::ops::Range<usize>,
    of: Option<CTy>,
    /// Whether the parameter is passed by its address ([`onsa_core::Mode::by_address`]).
    by_ptr: bool,
}

struct ProcessIo {
    api: ProcessArgs,
    decls: String,
    params: Vec<IoParam>,
    groups: Vec<IoGroup>,
}

fn io_qualifier(output: bool) -> &'static str {
    if output { "" } else { "const " }
}

fn io_typedef(h: &mut String, shape: &IoShape) {
    let IoShape::Struct { c_type, fields } = shape else { return };
    let _ = write!(h, "typedef struct {c_type} {{");
    for field in fields {
        let qualifier = io_qualifier(field.output);
        let array = field.planar.map_or(String::new(), |n| format!("[{n}]"));
        let _ = write!(h, " {qualifier}{}* {}{array};", field.c_type, field.c_name);
    }
    let _ = writeln!(h, " }} {c_type};");
}

pub(crate) fn io_struct<'a>(e: &'a FlowExport, arg: &ProcessArg, output: bool) -> Option<&'a str> {
    arg.of.map(|_| e.name(if output { Out } else { In }))
}

/// The common entry points of the plugin and harness adapters.
pub(crate) fn state_adapter(sym: &str, [init, reset, latency]: [&str; 3]) -> String {
    format!(
        "static int {sym}_init(void* s, void* bulk, float rate) {{ return {init}(s, bulk, rate); }}
static void {sym}_reset(void* s) {{ {reset}(s); }}
static uint32_t {sym}_latency(const void* s) {{ return {latency}(s); }}"
    )
}

pub(crate) fn adapter_args(e: &FlowExport) -> String {
    let mut args = String::new();
    for arg in e.process_args() {
        match arg {
            FlowArg::Params => args.push_str(", c->params"),
            FlowArg::Events => args.push_str(", c->events"),
            FlowArg::EventsLen => args.push_str(", c->len"),
            _ => {}
        }
    }
    args
}

fn flow_decls(e: &FlowExport, args: &[FlowArg], api: &ProcessArgs) -> String {
    let signal = |shape: &IoShape| match shape {
        IoShape::Struct { c_type, .. } => format!("const {c_type}*"),
        IoShape::Single(a) => {
            let star = if a.planar.is_some() { "* const*" } else { "*" };
            format!("{}{}{star}", io_qualifier(a.output), a.c_type)
        }
    };
    let mut decls = Vec::new();
    for arg in args {
        let ty = match arg {
            FlowArg::State => format!("{}*", e.name(State)),
            FlowArg::Bulk => "void*".into(),
            FlowArg::Config => format!("const {}*", e.name(Config)),
            FlowArg::SampleRate => "float".into(),
            FlowArg::Params => format!("const {}*", e.name(Params)),
            FlowArg::Events => format!("const {}*", e.name(Event)),
            FlowArg::EventsLen | FlowArg::Frames => "uint32_t".into(),
            FlowArg::Input => signal(api.input.as_ref().unwrap()),
            FlowArg::Output => match &api.output {
                Some(shape) => signal(shape),
                None => format!("{}*", e.name(EventsOut)),
            },
        };
        decls.push(format!("{ty} {}", arg.name()));
    }
    decls.join(", ")
}

/// The `sample` arguments of `<p>_process` (§14.2): writes the public `<p>_in` / `<p>_out`
/// to the header when the plan's `of` asks for one, and returns the declarations, the
/// reads of the wrapper and the record for the callers. The user's names are only
/// fields, so they never meet a name of the wrapper (R-15, R-144).
fn process_io(cx: &mut Cx, e: &FlowExport, h: &mut String) -> ProcessIo {
    let (mut params, mut groups) = (Vec::new(), Vec::new());
    if !e.events.is_empty() {
        let ty = e.name(Event);
        cx.event_typedef(h, ty, &e.events, None);
        let _ = writeln!(
            h,
            "/* Host: nondecreasing pos < frames, input < {}. NULL if empty is OK. */",
            e.name(EventInCount)
        );
    }
    let mut group = |arg: &ProcessArg, output: bool| {
        let name = if output { FlowArg::Output } else { FlowArg::Input }.name();
        let start = params.len();
        let ty = io_struct(e, arg, output);
        let mut fields = Vec::new();
        for signal in &arg.signals {
            let elem = scalar_c(cx, signal.elem, e.at, &signal.name);
            let (c_name, path) = if ty.is_some() {
                let field = &signal.name;
                (field.clone(), format!("{name}->{field}"))
            } else {
                (name.into(), name.into())
            };
            fields.push(IoArg { name: signal.name.clone(), c_name, c_type: elem, planar: signal.channels, output });
            params.push(IoParam::new(signal, output, path));
        }
        groups.push(IoGroup { signals: start..params.len(), of: arg.of, by_ptr: arg.by_ptr });
        if let Some(ty) = ty {
            // S-1393: the wrapper only reads the struct, including for output.
            IoShape::Struct { c_type: ty.into(), fields }
        } else {
            IoShape::Single(fields.remove(0))
        }
    };
    let api = ProcessArgs {
        input: e.input.as_ref().map(|arg| group(arg, false)),
        output: e.output.as_ref().map(|arg| group(arg, true)),
    };
    for shape in api.input.iter().chain(&api.output) {
        io_typedef(h, shape);
    }
    if let Some(o) = e.event_out {
        let (item, list) = (e.name(OutEvent), e.name(EventsOut));
        let _ = write!(h, "typedef struct {item} {{");
        for (name, ty) in cx.fields(o.element) {
            let _ = write!(h, " {} {name};", cx.names.name(*ty));
        }
        let _ = writeln!(h, " }} {item};");
        let _ = writeln!(h, "typedef struct {list} {{ {item}* data; uint32_t cap; uint32_t len; }} {list};");
        let _ = writeln!(
            h,
            "/* Host: supply output even for zero frames. cap >= {} * frames + events_len (64-bit, absent events_len = 0). On 1, len = 0. */",
            e.name(OutEventsPerFrame)
        );
    }
    let decls = flow_decls(e, &e.process_args(), &api);
    ProcessIo { api, decls, params, groups }
}

/// The pointer of channel `k` of a planar `[Span[T]; N]` parameter.
fn channel_ptr(p: &IoParam, k: u32) -> String {
    format!("{}[{k}]", p.path)
}

/// Silence every output on status 1. With zero frames even the signal
/// pointers may be NULL (spec §9.2, §14.2).
fn zero_outputs(cx: &mut Cx, io: &ProcessIo) -> String {
    let mut s = String::new();
    for p in io.params.iter().filter(|p| p.output) {
        let ty = cx.names.name(p.elem);
        let mut zero = |ptr: &str| {
            let _ = writeln!(s, "      memset({ptr}, 0, (size_t)frames * sizeof({ty}));");
        };
        match p.planar {
            None => zero(&p.path),
            Some(n) => {
                for k in 0..n {
                    zero(&channel_ptr(p, k));
                }
            }
        }
    }
    if s.is_empty() { s } else { format!("    if (frames != 0) {{\n{s}    }}\n") }
}

// Save before setjmp so the saved environment is unchanged across longjmp.
pub(crate) const FP_ENTER: &str = "  onsa__fpenv onsa__fp;\n  onsa__fp_enter(&onsa__fp);\n";
pub(crate) const FP_LEAVE: &str = "onsa__fp_leave(&onsa__fp);";

// S-26: the wrapper owns its jmp_buf. Restore the previous target on both exits
// so a nested host call or interrupt leaves the outer wrapper's target intact.
const JMP_SAVE: &str = "  jmp_buf onsa__jb;\n  jmp_buf* volatile onsa__prev = onsa__jmp_get();\n";
const JMP_SET: &str = "  onsa__jmp_set(&onsa__jb);\n";
const JMP_RESTORE: &str = "onsa__jmp_set(onsa__prev);";

/// §13.4: bracket every public state access, including early returns.
/// A failed init clears the bulk pointer in the state, so pass bulk separately.
fn fence(bulk: bool) -> &'static str {
    if bulk { "ONSA__FENCE(s); ONSA__FENCE(bulk);" } else { "ONSA__FENCE(s);" }
}

/// The wrappers of one exported flow in the translation unit.
fn wrappers(cx: &mut Cx, e: &FlowExport, init_args: &str, new_args: &str, io: &ProcessIo) -> R<String> {
    let meta = &cx.m.flows[e.flow];
    let fns = &meta.fns;
    let sym = e.name(State);
    let params_ty = e.name(Params);
    let init = e.name(Init);
    let reset = e.name(Reset);
    let state = cx.names.def(fns.state);
    let bulk = e.bulk.map(|(id, _)| id);
    let initialized = cx.names.member(fns.state, e.marks.initialized).to_owned();
    let poisoned = cx.names.member(fns.state, e.marks.poisoned).to_owned();
    let mut s = String::new();
    let _ = writeln!(s, "/* ---- export: {} ---- */", meta.name);

    // init
    let _ = writeln!(s, "int {init}({init_args}) {{");
    let init_fence = fence(bulk.is_some());
    let _ = writeln!(s, "  {init_fence}");
    let config = if fns.config.is_some() { "cfg, " } else { "" };
    let arg = if let Some(b) = bulk {
        format!(", ({}*)bulk", cx.names.def(b))
    } else {
        let _ = writeln!(s, "  (void)bulk;");
        String::new()
    };
    s.push_str(FP_ENTER);
    if cx.plan.panic == PanicMode::Poison {
        // The state is being built, so the wrapper's own jmp_buf catches the panic (T4-4).
        s.push_str(JMP_SAVE);
        // S-27: a panic inside `init` leaves the instance uninitialized: the state, both
        // regions of it, is zeroed (§14.2), `_initialized` stays false, 1 is returned.
        let _ = writeln!(s, "  if (ONSA__SETJMP(onsa__jb)) {{");
        let _ = writeln!(s, "    {JMP_RESTORE}");
        let _ = writeln!(s, "    {FP_LEAVE}");
        let _ = writeln!(s, "    memset(s, 0, sizeof(*s));");
        if let Some(b) = bulk {
            let _ = writeln!(s, "    memset(bulk, 0, sizeof({}));", cx.names.def(b));
        }
        let _ = writeln!(s, "    {init_fence}");
        let _ = writeln!(s, "    return 1;");
        let _ = writeln!(s, "  }}");
        s.push_str(JMP_SET);
    }
    let _ = writeln!(s, "  {}(s, {config}sample_rate{arg});", cx.after_setjmp(fns.init));
    if fns.params.is_some() {
        let _ = writeln!(s, "  s->{poisoned} = {PARAM_DUE};");
    }
    if cx.plan.panic == PanicMode::Poison {
        let _ = writeln!(s, "  {JMP_RESTORE}");
    }
    // §11.6: only the successful C init, still in the body's FP environment.
    if let Some(l) = &e.latency {
        let literal = |id| crate::emit::inline_literal(cx, id).expect("evaluated latency term");
        let samples = l.samples.map(literal);
        let seconds = l.seconds.map(|id| format!("onsa__trunc_sat_u32_f32({} * sample_rate)", literal(id)));
        let value = match (samples, seconds) {
            (Some(n), Some(t)) => format!("onsa__sadd_u32({n}, {t})"),
            (Some(x), None) | (None, Some(x)) => x,
            (None, None) => unreachable!(),
        };
        let field = cx.names.member(fns.state, l.field);
        // The product stays between the changes of the FP environment, as in the wrapper of a function.
        let mark = |x: &str| if l.seconds.is_some() { format!("  ONSA__FP_VALUE({x});\n") } else { String::new() };
        s.push_str(&mark("sample_rate"));
        let _ = writeln!(s, "  s->{field} = {value};");
        s.push_str(&mark(&format!("s->{field}")));
    }
    let _ = writeln!(s, "  {FP_LEAVE}");
    let _ = writeln!(s, "  {init_fence}");
    let _ = writeln!(s, "  return 0;");
    let _ = writeln!(s, "}}\n");

    // reset
    let state_fence = fence(false);
    let _ = writeln!(s, "void {reset}({sym}* s) {{");
    let _ = writeln!(s, "  {state_fence}");
    let _ = writeln!(s, "  if (!s->{initialized}) {{ {state_fence} return; }}");
    s.push_str(FP_ENTER);
    if fns.params.is_some() {
        let _ = writeln!(s, "  uint8_t onsa__was = s->{poisoned};");
    }
    let _ = writeln!(s, "  {}(s);", cx.after_setjmp(fns.reset));
    if fns.params.is_some() {
        let _ = writeln!(s, "  s->{poisoned} = onsa__was != {READY} ? {PARAM_DUE} : {READY};");
    }
    let _ = writeln!(s, "  {FP_LEAVE}");
    let _ = writeln!(s, "  {state_fence}");
    let _ = writeln!(s, "}}\n");

    // params_default
    if e.grouped() {
        params::definitions(cx, e, &mut s);
    } else if let Some(pd) = fns.params_default {
        let params_default = e.name(ParamsDefault);
        let _ = writeln!(s, "void {params_default}({params_ty}* p) {{ {}(p); }}\n", cx.fn_name(pd));
    }

    process_wrapper(cx, e, io, (&initialized, &poisoned), &mut s)?;
    table::definitions(cx, &mut s, e);

    // _new / _free
    if cx.plan.alloc {
        let new = e.name(New);
        let free = e.name(Free);
        let _ = writeln!(s, "{sym}* {new}({new_args}) {{");
        let _ = writeln!(s, "  {sym}* s = ({sym}*)malloc(sizeof({state}));");
        let _ = writeln!(s, "  if (!s) return NULL;");
        if bulk.is_some() {
            let bulk_size_name = e.name(BulkSize);
            let _ = writeln!(s, "  {{ void* b = malloc({bulk_size_name}); if (!b) {{ free(s); return NULL; }}");
            let _ =
                writeln!(s, "    if ({init}(s, b, {config}sample_rate) != 0) {{ free(b); free(s); return NULL; }} }}");
        } else {
            let _ = writeln!(s, "  if ({init}(s, NULL, {config}sample_rate) != 0) {{ free(s); return NULL; }}");
        }
        let _ = writeln!(s, "  return s;");
        let _ = writeln!(s, "}}\n");
        let _ = writeln!(s, "void {free}({sym}* s) {{");
        let _ = writeln!(s, "  if (!s) return;");
        if let Some((_, i)) = e.bulk {
            // The state ends here, so only the read of the bulk address needs the order.
            let _ = writeln!(s, "  {state_fence}");
            let _ = writeln!(s, "  free(s->{});", cx.names.member(fns.state, i));
        }
        let _ = writeln!(s, "  free(s);");
        let _ = writeln!(s, "}}\n");
    }
    let _ = state;
    Ok(s)
}

fn host_default(k: onsa_core::HostKind) -> String {
    use onsa_core::ParamNumber::*;
    match k.default() {
        Float(x) => crate::emit::f64_lit(x),
        Int(x) => x.to_string(),
        Bool(x) => x.to_string(),
    }
}

/// Use the same evaluated constants and FTZ spelling as the body of `_params_default` (§15.5).
fn defaults_init(cx: &Cx, e: &FlowExport) -> String {
    use onsa_core::params::ParamInputMeta;
    e.param_inputs()
        .map(|(_, _, meta)| match meta.expect("defaulted input") {
            ParamInputMeta::Param(p) => {
                crate::emit::inline_literal(cx, p.default.expect("parameter default")).expect("scalar default")
            }
            ParamInputMeta::Host(k) => host_default(k),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn process_wrapper(cx: &mut Cx, e: &FlowExport, io: &ProcessIo, marks: (&str, &str), s: &mut String) -> R<()> {
    let (initialized, poisoned) = marks;
    let fns = &cx.m.flows[e.flow].fns;
    let process_name = e.name(Process);
    let state_fence = fence(false);
    let _ = writeln!(s, "int {process_name}({}) {{", io.decls);
    let _ = writeln!(s, "  {state_fence}");
    // S-1515: expose the host pointer to the compiler before the aliased read.
    if e.grouped() {
        s.push_str("  ONSA__FENCE(params);\n");
    }
    // A failed init or a poisoned instance still returns 1 (spec §14.2, S-1408).
    let zero = if e.event_out.is_some() { "    output->len = 0;\n".into() } else { zero_outputs(cx, io) };
    let _ = writeln!(s, "  if (!s->{initialized} || s->{poisoned}) {{");
    if fns.params.is_some() {
        let _ = writeln!(s, "    if (s->{initialized} && s->{poisoned} == {PARAM_DUE}) {{");
        // SPEC-GAP(S-1509): without defaults the caller supplies the first params.
        if e.grouped() || fns.params_default.is_some() {
            let _ = writeln!(s, "      if (params == NULL) {{");
            if e.grouped() {
                let _ = writeln!(s, "        params = &onsa__defaults_{};", e.flow);
            } else {
                let init = defaults_init(cx, e);
                let _ = writeln!(s, "        static const {} onsa__defaults = {{ {init} }};", e.name(Params));
                let _ = writeln!(s, "        params = &onsa__defaults;");
            }
            // GCC -Wclobbered: keep the reassigned pointer in memory across setjmp.
            // Clang can keep it in a register on the normal path.
            if cx.plan.panic == PanicMode::Poison {
                s.push_str("#if defined(__GNUC__) && !defined(__clang__)\n        ONSA__FENCE(&params);\n#endif\n");
            }
            let _ = writeln!(s, "      }}");
        }
        let _ = writeln!(s, "      s->{poisoned} = {READY}; goto onsa__ready;");
        let _ = writeln!(s, "    }}");
    }
    let _ = writeln!(s, "{zero}    {state_fence}\n    return 1;\n  }}");
    let mut args = vec!["s".to_string()];
    if let Some(params) = fns.params {
        s.push_str("onsa__ready:;\n");
        // S-1393: pass the host's params directly. Bounds are metadata (§11.7).
        args.push(if e.grouped() { format!("(const {}*)params", cx.names.def(params)) } else { "params".to_string() });
    }
    s.push_str(FP_ENTER);
    if cx.plan.panic == PanicMode::Poison {
        // T4-4 (spec §9.2): a panic inside `process` lands here; the outputs
        // are zeroed and the instance is poisoned until `reset`. The jmp_buf
        // is the wrapper's own (S-26): the state layout stays host-independent.
        s.push_str(JMP_SAVE);
        let _ = writeln!(s, "  if (ONSA__SETJMP(onsa__jb)) {{");
        let _ = writeln!(s, "    {JMP_RESTORE}");
        let _ = writeln!(s, "    {FP_LEAVE}");
        s.push_str(&zero);
        let _ = writeln!(s, "    s->{poisoned} = {POISONED};");
        let _ = writeln!(s, "    {state_fence}");
        let _ = writeln!(s, "    return 1;");
        let _ = writeln!(s, "  }}");
        s.push_str(JMP_SET);
    }
    if let Some(tag) = e.event_ty.map(|(ty, _)| cx.names.tag(ty)) {
        args.push(format!("onsa__span_{tag}_of(({}*)events, events_len)", e.name(Event)));
    }
    args.extend(process_args(cx, io, s));
    let store = if let Some(o) = e.event_out {
        if e.input.is_none() {
            args.push("frames".into());
        }
        let output = cx.m.fn_(o.body).params.last().unwrap();
        let TyKind::Span(elem) = *cx.kind(output.ty) else { unreachable!() };
        let tag = cx.names.tag(elem);
        args.push(format!("onsa__span_{tag}_of(output->data, output->cap)"));
        "output->len = "
    } else {
        ""
    };
    let process = fns.c_process().ok_or_else(|| crate::emit::internal("an exported flow with no `process`"))?;
    // Under poison the call follows the `setjmp`: the guarded twin (R-167).
    let _ = writeln!(s, "  {store}{}({});", cx.after_setjmp(process), args.join(", "));
    if cx.plan.panic == PanicMode::Poison {
        let _ = writeln!(s, "  {JMP_RESTORE}");
    }
    let _ = writeln!(s, "  {FP_LEAVE}");
    let _ = writeln!(s, "  {state_fence}");
    let _ = writeln!(s, "  return 0;");
    let _ = writeln!(s, "}}\n");
    Ok(())
}

/// The arguments of the Core `process` in its wrapper, after the locals
/// that hold them (written to `s`): the views of the signals, and an `In`
/// or `Out` made of them.
fn process_args(cx: &mut Cx, io: &ProcessIo, s: &mut String) -> Vec<String> {
    let mut views = Vec::new();
    for (i, p) in io.params.iter().enumerate() {
        let elem = p.elem;
        let tag = cx.names.tag(elem);
        let cast = if p.output { String::new() } else { format!("({}*)", cx.names.name(elem)) };
        // S-204: even a struct pointer may be NULL when frames is zero.
        let span = |ptr: &str| format!("onsa__span_{tag}_of({cast}(frames != 0 ? {ptr} : NULL), frames)");
        match p.planar {
            None => views.push(span(&p.path)),
            Some(n) => {
                let arr = cx.names.name(p.ty);
                let spans = format!("onsa__spans{i}");
                let _ = writeln!(s, "  {arr} {spans};");
                for k in 0..n {
                    let _ = writeln!(s, "  {spans}.a[{k}] = {};", span(&channel_ptr(p, k)));
                }
                views.push(spans);
            }
        }
    }
    let mut args = Vec::new();
    for (k, g) in io.groups.iter().enumerate() {
        let Some(id) = g.of else {
            // `[Span[T]; N]` parameters are aggregates: borrowed → `const T*`, `inout` → `T*`.
            args.push(if g.by_ptr { format!("&{}", views[g.signals.start]) } else { views[g.signals.start].clone() });
            continue;
        };
        // An `In` or `Out` (§11.6), passed as a struct is: by its address.
        let local = format!("onsa__io{k}");
        let _ = writeln!(s, "  {} {local};", cx.names.name(id));
        let TyKind::Struct(ty) = cx.kind(id) else { onsa_diag::internal::bug(None, "non-struct process group") };
        for (i, view) in views[g.signals.clone()].iter().enumerate() {
            let field = cx.names.member(*ty, i);
            let _ = writeln!(s, "  {local}.{field} = {view};");
        }
        args.push(format!("&{local}"));
    }
    args
}

fn fn_header(cx: &mut Cx, fns: &[FnExport], header: &str, h: &mut String) -> (Vec<crate::FnApi>, String) {
    h.push_str(concat!(
        "/* 0: ok, 1: panic (out is not written).\n",
        " * The host must provide correct Span lengths and non-NULL pointers.\n",
        " * Each inout range must be disjoint from all other pointer arguments.\n",
        " * These conditions are not checked. Violations have undefined behavior. */\n",
    ));
    let mut apis = Vec::new();
    let mut wrappers = String::new();
    for f in fns {
        let (api, body) = fn_wrapper(cx, f, header, h);
        apis.push(api);
        wrappers.push_str(&body);
    }
    (apis, wrappers)
}

fn fn_wrapper(cx: &mut Cx, f: &FnExport, header: &str, h: &mut String) -> (crate::FnApi, String) {
    let c_args = f.c_args();
    let (param_names, names) = f.header_names(&c_args);
    let mut params = Vec::new();
    let mut scope = Scope::default();
    let mut locals = Vec::new();
    for (i, (p, c_name)) in f.params.iter().zip(param_names).enumerate() {
        let field = crate::ApiField { name: p.name.clone(), c_name, c_type: cx.names.name(p.ty) };
        params.push(crate::FnParam { field, kind: p.kind });
        // Use the backend's reserved prefix in the definition, just like its temporaries.
        locals.push(scope.claim(format!("onsa__arg{i}"), None));
    }
    let ret = f.ret.map(|ty| cx.names.name(ty));
    let mut proto = Vec::new();
    let mut def = Vec::new();
    let mut fwd = Vec::new();
    let mut inputs = String::new();
    let mut result = None;
    for (&arg, name) in c_args.iter().zip(names) {
        let (ty, local) = match arg {
            FnCArg::Value(i) | FnCArg::InoutPtr(i) => {
                let field = &params[i].field;
                let star = if arg == FnCArg::InoutPtr(i) { "*" } else { "" };
                fwd.push(locals[i].clone());
                (format!("{}{star}", field.c_type), locals[i].clone())
            }
            FnCArg::SpanData { param: i, inout } => {
                let field = &params[i].field;
                let qualifier = if inout { "" } else { "const " };
                (format!("{qualifier}{}*", field.c_type), locals[i].clone())
            }
            FnCArg::SpanLen(i) => {
                let len = scope.claim(format!("{}_len", locals[i]), None);
                let tag = cx.names.tag(f.params[i].ty);
                let field = &params[i].field;
                fwd.push(format!("onsa__span_{tag}_of(({}*){}, {len})", field.c_type, locals[i]));
                ("uint32_t".into(), len)
            }
            FnCArg::Out => {
                let out = scope.claim("onsa__out".into(), None);
                result = Some(format!("*{out}"));
                (format!("{}*", ret.as_ref().unwrap()), out)
            }
        };
        if matches!(arg, FnCArg::Value(_) | FnCArg::SpanLen(_)) {
            let _ = writeln!(inputs, "  ONSA__FP_VALUE({local});");
        }
        def.push(format!("{ty} {local}"));
        proto.push(if name.is_empty() { ty } else { format!("{ty} {name}") });
    }
    let signature = |args: Vec<String>| {
        let list = if args.is_empty() { "void".into() } else { args.join(", ") };
        format!("int {}({list})", f.symbol)
    };
    let _ = writeln!(h, "{};", signature(proto));
    let fn_ = cx.m.fn_(f.fn_).name.clone();
    let mut s = format!("/* ---- export: {fn_} ---- */\n{} {{\n", signature(def));
    s.push_str(FP_ENTER);
    s.push_str(&inputs);
    let poison = cx.plan.panic == PanicMode::Poison;
    if poison {
        s.push_str(JMP_SAVE);
        let _ = writeln!(s, "  if (ONSA__SETJMP(onsa__jb)) {{ {JMP_RESTORE} {FP_LEAVE} return 1; }}");
        s.push_str(JMP_SET);
    }
    // A panic leaves via longjmp before the assignment (§9.2).
    let call = format!("{}({})", cx.after_setjmp(f.fn_), fwd.join(", "));
    if let Some(out) = result {
        let _ = writeln!(s, "  {out} = {call};");
        let _ = writeln!(s, "  ONSA__FP_VALUE({out});");
    } else {
        let _ = writeln!(s, "  {call};");
    }
    if poison {
        let _ = writeln!(s, "  {JMP_RESTORE}");
    }
    let _ = writeln!(s, "  {FP_LEAVE}");
    s.push_str("  return 0;\n}\n\n");
    (crate::FnApi { fn_, symbol: f.symbol.clone(), header: header.into(), params, c_args, ret }, s)
}

#[cfg(test)]
mod tests;
