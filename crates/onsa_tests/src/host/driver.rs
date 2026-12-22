//! The C program of the sequences of one target: a function per sequence
//! that makes its calls in order, `main` picks one by `argv[1]`. The calls
//! are written by [`crate::capi`]; the values are read from the standard
//! input in the order of [`super::plan::input_bytes`].
//!
//! What it writes to the standard output (unbuffered, so a run that ends
//! inside a call keeps what came before; [`super::compare`] reads it):
//!
//! ```text
//! per step:  u32 step index (before the call)
//!            i32 status                  (init, process, fn)
//!            the outputs, channel by channel, `frames` values each   (process, unless NULL)
//!            the returned value          (fn, when it returns one)
//!            u32 RESET_DONE              (reset: the call returned)
//! at the end: u32 0xFFFFFFFF
//! ```
//!
//! The sizes after the index are [`super::plan::record_len`]. A sequence is
//! the function `onsa_host_seq_<i>`: its name never reaches the C.

use std::fmt::Write as _;

use onsa_backend_c::{ApiField, FlowApi, FnApi, FnParamKind, IoArg};
use onsa_core::export::PanicMode;
use onsa_driver::BuildOutput;

use super::plan::{Arg, Before, Callee, Op, PlanError, SeqPlan, Val, region_len};
use crate::c;
use crate::capi;
use crate::scalar::Scalar;

/// The function the program defines as `ONSA_PANIC_HANDLER`: it writes the
/// panic to stderr with the step it is in (`onsa-host-panic: step <k>:
/// <message> (<file>:<line>)`, 1-based `k`; [`super::compare`]) and returns,
/// so that the target's `panic` setting acts.
pub const PANIC_HANDLER: &str = "onsa_host_panic";

/// The line of the panic handler.
pub const PANIC_LINE: &str = "onsa-host-panic:";

/// The end of the records.
pub const END: u32 = u32::MAX;

/// A step of a sequence that this version's C API cannot express: the
/// program makes the steps before it and stops there (the state does not go on).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    /// 0-based.
    pub step: usize,
    pub message: String,
}

/// The mark a `reset` writes after the call: the call returned.
pub const RESET_DONE: u32 = 0x5245_5354;

/// A program: its source, and for each sequence the step this version's C
/// API cannot express, if any.
pub struct Program {
    pub source: String,
    pub seqs: Vec<Option<Unsupported>>,
}

/// The program of `plans` on the build `out`. A sequence is named by its
/// number only: its name never reaches the C (the report names it).
pub fn program(out: &BuildOutput, plans: &[SeqPlan]) -> Result<Program, Vec<PlanError>> {
    let headers: Vec<&str> = out.unit.headers.iter().map(|(n, _)| n.as_str()).collect();
    let mut d = c::driver_preamble(&headers);
    let _ = writeln!(
        d,
        "static uint32_t onsa_host_at;\nvoid {PANIC_HANDLER}(const char* msg, const char* file, uint32_t line) {{\n  \
         fprintf(stderr, \"{PANIC_LINE} step %lu: %s (%s:%lu)\\n\", (unsigned long)onsa_host_at + 1, msg, file, \
         (unsigned long)line);\n}}"
    );
    if out.settings.panic == PanicMode::Reset {
        let _ = writeln!(d, "_Noreturn void onsa_reset_hook(void) {{ _Exit({}); }}", c::RESET_HOOK_EXIT);
    }
    let _ = writeln!(d, "void onsa_host_step(uint32_t k) {{ onsa_host_at = k; onsa_driver_write(&k, sizeof k); }}\n");
    let mut seqs = Vec::new();
    let mut cases = String::new();
    let mut errors = Vec::new();
    for (i, p) in plans.iter().enumerate() {
        let (code, unsupported) = match sequence(out, i, p) {
            Ok(seq) => seq,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        d.push_str(&code);
        let _ = writeln!(cases, "    case {i}: onsa_host_seq_{i}(); break;");
        seqs.push(unsupported);
    }
    let _ = writeln!(
        d,
        "int main(int argc, char** argv) {{\n  \
         setvbuf(stdout, NULL, _IONBF, 0);\n  \
         if (!onsa_driver_signals()) return {setup};\n  \
         if (argc != 2) return {args};\n  \
         switch (atoi(argv[1])) {{\n{cases}    default: return {args};\n  }}\n  \
         {{ uint32_t end = {END:#x}u; onsa_driver_write(&end, sizeof end); }}\n  \
         return 0;\n}}",
        setup = c::SETUP_EXIT,
        args = c::ARGS_EXIT,
    );
    if errors.is_empty() { Ok(Program { source: d, seqs }) } else { Err(errors) }
}

enum Api<'a> {
    Flow(&'a FlowApi),
    Fn(&'a FnApi),
}

/// The function of sequence `i`, up to the first step this version's C API
/// cannot express (that step and the ones after it are not in the program).
fn sequence(out: &BuildOutput, i: usize, p: &SeqPlan) -> Result<(String, Option<Unsupported>), PlanError> {
    let missing = |kind: &str, name: &str| {
        PlanError::Harness(format!("line {}: host \"{}\": the C backend records no {kind} `{name}`", p.line, p.name))
    };
    let api = match &p.callee {
        Callee::Flow(f) => Api::Flow(out.unit.flows.iter().find(|a| &a.flow == f).ok_or_else(|| missing("flow", f))?),
        Callee::Fn(f) => Api::Fn(out.unit.fns.iter().find(|a| &a.fn_ == f).ok_or_else(|| missing("function", f))?),
    };
    let mut d = String::new();
    let mut body = String::new();
    let mem = format!("onsa_host_mem_{i}");
    let bulk = format!("onsa_host_bulk_{i}");
    if let Api::Flow(api) = api {
        d.push_str(&capi::storage(api, &mem, &bulk));
        let state = capi::state_type(api);
        // The storage holds anything before `init` (spec §14.2: any storage of the size and alignment).
        let _ = writeln!(
            body,
            "  memset({mem}, {pat:#04x}, sizeof {mem});\n  memset({bulk}, {pat:#04x}, sizeof {bulk});\n  \
             {state}* s = ({state}*){mem};\n  (void)s;   /* the steps may stop before any call */",
            pat = super::PATTERN
        );
    }
    let mut unsupported = None;
    for (k, st) in p.steps.iter().enumerate() {
        unsupported = step(&mut body, k, &st.op, &api, &bulk)
            .map_err(|e| PlanError::Harness(format!("line {}: host \"{}\" step {}: {e}", st.line, p.name, k + 1)))?;
        if unsupported.is_some() {
            break;
        }
    }
    let _ = writeln!(d, "static void onsa_host_seq_{i}(void) {{\n{body}}}\n");
    Ok((d, unsupported))
}

fn recorded<'a>(c_type: &'a str, s: Scalar, what: &str) -> Result<&'a str, String> {
    if s.c_type() == Some(c_type) {
        Ok(c_type)
    } else {
        Err(format!("the C backend records `{c_type}` for {what}, but its type is {}", s.name()))
    }
}

/// Match the table by Onsa name and return the C fields in input order.
fn fields<'a>(what: &str, values: &[Val], fields: Option<&'a [ApiField]>) -> Result<Vec<&'a ApiField>, String> {
    let fields = fields.unwrap_or_default();
    let mut ordered = vec![None; values.len()];
    for f in fields {
        let j = values
            .iter()
            .position(|v| v.name == f.name)
            .ok_or_else(|| format!("the C API has `{}`, which `{what}` does not know", f.name))?;
        recorded(&f.c_type, values[j].scalar, &format!("`{what}.{}`", f.name))?;
        ordered[j] = Some(f);
    }
    if fields.len() != values.len() {
        return Err(format!("`{what}`: the C API passes {} of its {} fields", fields.len(), values.len()));
    }
    ordered
        .into_iter()
        .enumerate()
        .map(|(j, f)| f.ok_or_else(|| format!("the C backend records no `{what}.{}`", values[j].name)))
        .collect()
}

fn io_type<'a>(api: &'a FlowApi, name: &str, output: bool, s: Scalar) -> Result<&'a str, String> {
    let what = if output { "output" } else { "`sample` input" };
    let a = api
        .process_args
        .iter()
        .find(|a| a.name == name && a.output == output)
        .ok_or_else(|| format!("the C backend records no {what} `{name}` of `{}_process`", api.symbol))?;
    recorded(&a.c_type, s, &format!("the {what} `{name}`"))
}

/// Read in declaration order, then supply the expressions in API parameter order.
fn fn_args(b: &mut String, api: &FnApi, args: &[Arg], k: usize) -> Result<Vec<capi::FnArg>, String> {
    if args.len() != api.params.len() {
        return Err(format!("`{}` has {} parameters, its C API {}", api.fn_, args.len(), api.params.len()));
    }
    let mut fargs: Vec<_> = api.params.iter().map(|_| None).collect();
    for (j, a) in args.iter().enumerate() {
        let name = &a.name;
        let (i, p) = api
            .params
            .iter()
            .enumerate()
            .find(|(_, p)| &p.field.name == name)
            .ok_or_else(|| format!("the C backend records no parameter `{name}`"))?;
        let v = format!("v{k}_{j}");
        let t = recorded(&p.field.c_type, a.scalar, &format!("the parameter `{name}`"))?;
        fargs[i] = Some(match (p.kind, a.span) {
            (FnParamKind::Span { inout: false }, true) => {
                let len = a.values.len();
                let _ = writeln!(b, "    static {t} {v}[{}]; onsa_driver_need({v}, sizeof({t}) * {len}u);", len.max(1));
                capi::FnArg::Span(v, format!("{len}u"))
            }
            (FnParamKind::Scalar, false) => {
                let _ = writeln!(b, "    {t} {v}; onsa_driver_need(&{v}, sizeof {v});");
                capi::FnArg::Scalar(v)
            }
            _ => {
                let t = if a.span { format!("Span[{}]", a.scalar.name()) } else { a.scalar.name() };
                return Err(format!("the parameter `{name}` of type {t}: its C API does not match"));
            }
        });
    }
    fargs
        .into_iter()
        .zip(&api.params)
        .map(|(arg, p)| arg.ok_or_else(|| format!("the C API has `{}`, which `args` does not know", p.field.name)))
        .collect()
}

/// The code of step `k`. A record mismatch is an error of the harness.
fn step(body: &mut String, k: usize, op: &Op, callee: &Api, bulk: &str) -> Result<Option<Unsupported>, String> {
    let v = |j: usize| format!("v{k}_{j}");
    let mut b = String::new();
    let _ = writeln!(b, "  {{ /* step {} */", k + 1);
    match (op, callee) {
        (Op::Init { config, null_bulk, .. }, Api::Flow(api)) => {
            for (j, x) in fields("config", config, api.config_fields.as_deref())?.iter().enumerate() {
                let _ = writeln!(b, "    {} {}; onsa_driver_need(&{}, sizeof {});", x.c_type, v(j), v(j), v(j));
            }
            let _ = writeln!(b, "    {} sr; onsa_driver_need(&sr, sizeof sr);", capi::SAMPLE_RATE_C);
            let lookup = |f: &ApiField| {
                config
                    .iter()
                    .position(|x| x.name == f.name)
                    .map_or_else(|| format!("onsa_host_no_value_for_{}", f.c_name), v)
            };
            let bulk = if *null_bulk { "NULL" } else { bulk };
            let call = capi::init(&mut b, api, "s", bulk, &lookup, "sr");
            let _ =
                writeln!(b, "    onsa_host_step({k}u);\n    int st = {call};\n    onsa_driver_write(&st, sizeof st);");
        }
        (Op::Process { params, frames, inputs, outputs, events, events_out, .. }, Api::Flow(api)) => {
            if let Some(params) = params {
                if let Some(ty) = capi::params_type(api) {
                    let _ = writeln!(b, "    {ty} p; memset(&p, 0, sizeof p);");
                }
                for field in fields("params", params, api.params_fields.as_deref())? {
                    let f = &field.c_name;
                    let _ = writeln!(b, "    onsa_driver_need(&p.{f}, sizeof p.{f});");
                }
            } else if api.params_fields.is_none() {
                return Err(format!("the C backend records no `params` of `{}_process`", api.symbol));
            }
            let event_args = events.as_ref().map(|es| {
                let ptr = capi::events(&mut b, api, es.iter().map(|e| (e.pos, e.input.as_str(), e.value.is_some())));
                (ptr, format!("{}u", es.len()))
            });
            if let Some(o) = events_out {
                capi::events_out(&mut b, api, &format!("{}u", o.cap));
            }
            let n = (*frames).max(1);
            let buf = |kind: &str, j: usize, ch: u32| format!("{kind}{k}_{j}_{ch}");
            // `place`: the placed buffers point into one region (allocated, so that it has no declared type).
            let region =
                region_len(inputs.as_deref().unwrap_or_default(), outputs.as_deref().unwrap_or_default(), *frames);
            let rg = format!("rg{k}");
            if region > 0 {
                let _ = writeln!(
                    b,
                    "    unsigned char* {rg} = (unsigned char*)malloc({region}u); if (!{rg}) _Exit({});",
                    c::SETUP_EXIT
                );
            }
            let declare = |t: &str, x: &str, place: Option<&Vec<usize>>, ch: u32| match place {
                Some(p) => format!("{t}* {x} = ({t}*)({rg} + {});", p[ch as usize]),
                None => format!("static {t} {x}[{n}];"),
            };
            // The outputs' contents are read first, then the inputs (plan::input_bytes).
            let mut in_reads = String::new();
            let mut in_expr: Vec<(String, String)> = Vec::new();
            for (j, s) in inputs.iter().flatten().enumerate() {
                let t = io_type(api, &s.name, false, s.scalar)?;
                for ch in 0..s.planar.unwrap_or(1) {
                    let x = buf("in", j, ch);
                    let _ = writeln!(b, "    {}", declare(t, &x, s.place.as_ref(), ch));
                    let _ = writeln!(in_reads, "    onsa_driver_need({x}, sizeof({t}) * {frames}u);");
                }
                let e = match s.planar {
                    None => buf("in", j, 0),
                    Some(c) => {
                        let list: Vec<String> = (0..c).map(|ch| buf("in", j, ch)).collect();
                        let _ = writeln!(b, "    const {t}* in{k}_{j}[{c}] = {{ {} }};", list.join(", "));
                        format!("in{k}_{j}")
                    }
                };
                in_expr.push((s.name.clone(), e));
            }
            // The outputs' buffers: filled before the call, or the input's (`inplace`).
            let mut out_expr: Vec<(String, String)> = Vec::new();
            let mut out_bufs: Vec<(String, &str)> = Vec::new(); // (buffer, C type), in record order
            for (j, o) in outputs.iter().flatten().enumerate() {
                let t = io_type(api, &o.name, true, o.scalar)?;
                let chans = o.planar.unwrap_or(1);
                let names: Vec<String> = match o.before {
                    Before::Inplace(src) => (0..chans).map(|ch| buf("in", src, ch)).collect(),
                    _ => (0..chans)
                        .map(|ch| {
                            let x = buf("out", j, ch);
                            let d = declare(t, &x, o.place.as_ref(), ch);
                            let _ = writeln!(b, "    {d} onsa_driver_need({x}, sizeof({t}) * {frames}u);");
                            x
                        })
                        .collect(),
                };
                let e = match o.planar {
                    None => names[0].clone(),
                    Some(c) => {
                        let _ = writeln!(b, "    {t}* out{k}_{j}[{c}] = {{ {} }};", names.join(", "));
                        format!("out{k}_{j}")
                    }
                };
                out_bufs.extend(names.into_iter().map(|x| (x, t)));
                out_expr.push((o.name.clone(), e));
            }
            b.push_str(&in_reads);
            let io = |a: &IoArg| {
                let list = if a.output { &out_expr } else { &in_expr };
                let null = if a.output { outputs.is_none() } else { inputs.is_none() };
                match list.iter().find(|(n, _)| *n == a.name) {
                    Some((_, e)) => Some(e.clone()),
                    None if null => None,
                    // An undeclared name: the program does not compile (never a silent NULL).
                    None => Some(format!("onsa_host_no_signal_{}", a.c_name)),
                }
            };
            let p = if params.is_some() { "&p" } else { "NULL" };
            let call = capi::process(api, "s", p, event_args, &io, &format!("{frames}u"));
            let _ =
                writeln!(b, "    onsa_host_step({k}u);\n    int st = {call};\n    onsa_driver_write(&st, sizeof st);");
            if let Some(o) = events_out {
                capi::check_events_out(&mut b);
                let _ = writeln!(b, "    onsa_driver_write(&events_out.len, sizeof events_out.len);");
                // Keep the record size fixed even if the returned length is wrong.
                for i in 0..o.expected.len() {
                    let x = format!("events_out.data[{i}]");
                    let _ = writeln!(b, "    onsa_driver_write(&{x}.pos, sizeof {x}.pos);");
                    if o.scalar.is_some() {
                        let _ = writeln!(b, "    onsa_driver_write(&{x}.value, sizeof {x}.value);");
                    }
                }
                let _ = writeln!(b, "    free(events_mem);");
            }
            for (x, t) in &out_bufs {
                let _ = writeln!(b, "    onsa_driver_write({x}, sizeof({t}) * {frames}u);");
            }
            if region > 0 {
                let _ = writeln!(b, "    free({rg});");
            }
        }
        (Op::Reset, Api::Flow(api)) => {
            let _ = writeln!(
                b,
                "    onsa_host_step({k}u);\n    {}\n    {{ uint32_t done = {RESET_DONE:#x}u; onsa_driver_write(&done, sizeof done); }}",
                capi::reset(api, "s")
            );
        }
        (Op::Fn { args, ret, .. }, Api::Fn(api)) => {
            let fargs = fn_args(&mut b, api, args, k)?;
            let _ = writeln!(b, "    int st;");
            match (ret, &api.ret) {
                (None, None) => {}
                (Some(s), Some(c)) => {
                    recorded(c, *s, "the returned value")?;
                    let _ = writeln!(b, "    {c} r = 0;");
                }
                _ => {
                    let t = ret.map_or_else(|| "()".into(), Scalar::name);
                    return Err(format!("`{}` returns {t}, its C API does not match", api.fn_));
                }
            }
            let call = match capi::call_fn(api, &fargs, "st", ret.as_ref().map(|_| "r")) {
                Ok(call) => call,
                Err(e) => return Ok(Some(Unsupported { step: k, message: e.0 })),
            };
            let _ = writeln!(b, "    onsa_host_step({k}u);\n    {call}\n    onsa_driver_write(&st, sizeof st);");
            if ret.is_some() {
                let _ = writeln!(b, "    onsa_driver_write(&r, sizeof r);");
            }
        }
        _ => return Ok(Some(Unsupported { step: k, message: "the call does not fit the sequence".into() })),
    }
    let _ = writeln!(b, "  }}");
    body.push_str(&b);
    Ok(None)
}
