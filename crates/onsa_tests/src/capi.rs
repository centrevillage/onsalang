//! How a driver program calls the C API of this version (spec §11.6,
//! §14.2): the one place the tools that drive the generated C (the
//! conformance harness, [`crate::conformance`]; the host steps,
//! [`crate::host`]) learn the form of each call (K-14).
//!
//! The names come from what the C backend recorded ([`FlowApi`], [`FnApi`],
//! plan D-15); this module only knows how this version passes them. When the
//! API changes, this
//! module is what changes: the steps of the cases and the comparisons do not.
//!
//! This version:
//!
//! ```text
//! int  <p>_init(<p>* s, void* bulk, [const <p>_config* cfg,] float sample_rate);
//! void <p>_reset(<p>* s);
//! int  <p>_process(<p>* s, [const <p>_params* params,] [events, events_len,] [input,] output, uint32_t frames);
//! int  <f>(<args>, [T* out]);
//! ```

use std::fmt::Write as _;

use onsa_backend_c::{ApiField, FlowApi, FnApi, IoArg, IoShape};
use onsa_core::export::{ApiName::*, FnCArg, event_macro, name};

/// What this version of the API cannot express: a failure of the run that
/// waits for the work that changes the API (not an error of the case).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported(pub String);

/// The declarations of the state's storage: `mem` (`<P>_SIZE` bytes aligned
/// to `<P>_ALIGN`) and `bulk` (`<P>_BULK_SIZE` bytes, one more so that the
/// array is never empty, aligned to `<P>_BULK_ALIGN`).
pub fn storage(api: &FlowApi, mem: &str, bulk: &str) -> String {
    let sym = &api.symbol;
    format!(
        "static _Alignas({}) unsigned char {mem}[{}];\n\
         static _Alignas({}) unsigned char {bulk}[{} + 1];\n",
        name(sym, Align),
        name(sym, Size),
        name(sym, BulkAlign),
        name(sym, BulkSize)
    )
}

/// The C type of `sample_rate` (`init` takes an `F32`, spec §11.6).
pub const SAMPLE_RATE_C: &str = "float";

/// The C type of the state.
pub fn state_type(api: &FlowApi) -> String {
    name(&api.symbol, State)
}

/// The C type of the `block` inputs.
pub fn params_type(api: &FlowApi) -> Option<String> {
    api.params_fields.as_ref().map(|_| name(&api.symbol, Params))
}

/// Declare the config when needed and return the expression of an `init` call (its status, an `int`).
pub fn init(
    out: &mut String,
    api: &FlowApi,
    s: &str,
    bulk: &str,
    value: &dyn Fn(&ApiField) -> String,
    sample_rate: &str,
) -> String {
    let mut args = vec![s.to_string(), bulk.to_string()];
    if let Some(fields) = &api.config_fields {
        let values: Vec<_> = fields.iter().map(|f| format!(".{} = {}", f.c_name, value(f))).collect();
        out.push_str(&format!("  {} cfg = {{ {} }};\n", name(&api.symbol, Config), values.join(", ")));
        args.push("&cfg".into());
    }
    args.push(sample_rate.to_string());
    format!("{}({})", name(&api.symbol, Init), args.join(", "))
}

/// The statement of a `reset` call (spec §14.2: `void`, S-198).
pub fn reset(api: &FlowApi, s: &str) -> String {
    format!("{}({s});", name(&api.symbol, Reset))
}

/// The tagged input array. Only the payloads come from stdin (none for unit).
pub fn events<'a>(
    d: &mut String,
    api: &FlowApi,
    es: impl ExactSizeIterator<Item = (u32, &'a str, bool)>,
) -> &'static str {
    if es.len() == 0 {
        return "NULL";
    }
    let _ = writeln!(d, "    static {} events[{}];", name(&api.symbol, Event), es.len());
    for (i, (pos, input, payload)) in es.enumerate() {
        let id = event_macro(&api.symbol, input);
        let _ = writeln!(d, "    events[{i}].pos = {pos}u; events[{i}].input = {id};");
        if payload {
            let x = format!("events[{i}].v.{input}");
            let _ = writeln!(d, "    onsa_driver_need(&{x}, sizeof {x});");
        }
    }
    "events"
}

/// The guard belongs to the driver, outside the capacity advertised to C (§14.2).
/// With a capacity of 0 the list has no storage: `data` is NULL (S-1410).
pub fn events_out(d: &mut String, api: &FlowApi, cap: &str) {
    let _ = writeln!(d, "    {} events_out = {{ NULL, {cap}, UINT32_MAX }};", name(&api.symbol, EventsOut));
    let _ = writeln!(
        d,
        "    enum {{ guard_count = 16 }};
    void *events_mem = calloc((size_t)events_out.cap + guard_count, sizeof *events_out.data);
    if (!events_mem) _Exit({});
    if (events_out.cap) events_out.data = events_mem;
    unsigned char guard[guard_count * sizeof *events_out.data];
    memset(guard, 0xA5, sizeof guard);
    void *tail = (unsigned char*)events_mem + (size_t)events_out.cap * sizeof *events_out.data;
    memcpy(tail, guard, sizeof guard);",
        crate::c::SETUP_EXIT
    );
}

pub fn check_events_out(d: &mut String) {
    d.push_str(
        "    if (memcmp(tail, guard, sizeof guard)) {
        fprintf(stderr, \"events_out: wrote outside cap\\n\");
        _Exit(EXIT_FAILURE);
    }\n",
    );
}

/// The expression of a `process` call (its status, an `int`). `io` gives the
/// C expression of each `sample` input and output ([`FlowApi::process_args`]):
/// a pointer (`const T*` / `T*`), an array of channel pointers for `[Span[T]; N]`,
/// or `None` to pass NULL for the whole input or output (S-204).
pub fn process(
    api: &FlowApi,
    s: &str,
    params: &str,
    events: Option<(&str, String)>,
    io: &dyn Fn(&IoArg) -> Option<String>,
    frames: &str,
) -> String {
    let mut args = vec![s.to_string()];
    if api.params_fields.is_some() {
        args.push(params.to_string());
    }
    if let Some((ptr, len)) = events {
        args.push(ptr.into());
        args.push(len);
    }
    let argument = |shape: &IoShape| {
        let (c_type, fields) = match shape {
            IoShape::Single(a) => return io(a),
            IoShape::Struct { c_type, fields } => (c_type, fields),
        };
        let mut values = Vec::new();
        for a in fields {
            let mut value = io(a)?;
            if let Some(n) = a.planar {
                // S-1391: the field holds the pointers themselves.
                let channels: Vec<_> = (0..n).map(|i| format!("{value}[{i}]")).collect();
                value = format!("{{ {} }}", channels.join(", "));
            }
            values.push(format!(".{} = {value}", a.c_name));
        }
        Some(format!("&({c_type}){{ {} }}", values.join(", ")))
    };
    let process = &api.process_args;
    for shape in process.input.iter().chain(&process.output) {
        args.push(argument(shape).unwrap_or_else(|| "NULL".into()));
    }
    if process.output.is_none() {
        args.push("&events_out".into());
    }
    args.push(frames.to_string());
    format!("{}({})", name(&api.symbol, Process), args.join(", "))
}

/// An argument of an exported function, as the caller holds it.
pub enum FnArg {
    /// A scalar: its C expression.
    Scalar(String),
    /// A span: the pointer and the length.
    Span(String, String),
}

/// Store the status and pass the result by address when present (§14.2).
pub fn call_fn(api: &FnApi, args: &[FnArg], status: &str, result: Option<&str>) -> Result<String, Unsupported> {
    if result.is_some() != api.ret.is_some() {
        return Err(Unsupported("a result that does not match the function's return type".into()));
    }
    let mut c = Vec::new();
    for &role in &api.c_args {
        let i = match role {
            FnCArg::Out => {
                c.push(format!("&{}", result.unwrap()));
                continue;
            }
            FnCArg::InoutPtr(i) => {
                return Err(Unsupported(format!("the `inout` parameter `{}`", api.params[i].field.name)));
            }
            FnCArg::Value(i) | FnCArg::SpanData { param: i, .. } | FnCArg::SpanLen(i) => i,
        };
        match (role, args.get(i)) {
            (FnCArg::Value(_), Some(FnArg::Scalar(e))) => c.push(e.clone()),
            (FnCArg::SpanData { .. }, Some(FnArg::Span(ptr, _))) => c.push(ptr.clone()),
            (FnCArg::SpanLen(_), Some(FnArg::Span(_, len))) => c.push(len.clone()),
            _ => return Err(Unsupported(format!("the parameter `{}` in this form", api.params[i].field.name))),
        }
    }
    Ok(format!("{status} = {}({});", api.symbol, c.join(", ")))
}
