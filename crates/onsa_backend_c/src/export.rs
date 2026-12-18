//! Export wrappers and headers (T4-3, spec §14.2): the public C API of each
//! exported flow and function.

use std::fmt::Write as _;

use onsa_core::{CTy, ParamKey, ParamKind, ParamNumber, TyKind};

use crate::emit::{Cx, R, f32_lit};
use crate::names::ident;
use onsa_core::export::{ApiName, ApiName::*, FlowExport, FnExport, FnParamKind, Signal};
use onsa_diag::unsupported::Feature;

use crate::{PanicMode, unsupported};

const ABI_VERSION: u32 = 1;

#[test]
fn abi_version_matches_runtime_header() {
    let define = format!("#define ONSA_ABI_VERSION {ABI_VERSION}");
    assert!(crate::PUBLIC_HEADER.lines().any(|line| line == define));
}

/// One header per package (§14.2), in declaration order within each group.
/// The wrappers are emitted in the same order as their declarations.
pub(crate) fn package_header(
    cx: &mut Cx,
    unit: &mut crate::CUnit,
    diags: &mut Vec<onsa_diag::Diagnostic>,
) -> Vec<String> {
    let header = format!("{}.h", crate::CUnit::stem(cx.opts.prefix(), &cx.opts.package));
    let mut h = format!(
        "#pragma once\n#include \"{}\"\n#if ONSA_ABI_VERSION != {ABI_VERSION}\n\
         #error \"{header} needs ONSA_ABI_VERSION {ABI_VERSION}\"\n#endif\n\
         #ifdef __cplusplus\nextern \"C\" {{\n#endif\n",
        crate::RUNTIME_HEADER_NAME
    );
    let mut bodies = Vec::new();
    let mut errors = Vec::new();
    for e in &cx.plan.flows {
        match flow_header(cx, e, &header, &mut h) {
            Ok((api, body)) => {
                unit.flows.push(api);
                match body {
                    Ok(body) => bodies.push(body),
                    Err(d) => errors.push(d),
                }
            }
            Err(d) => diags.push(d),
        }
    }
    diags.extend(errors);
    if !cx.plan.fns.is_empty() {
        h.push('\n');
        let (apis, body) = fn_header(cx, &cx.plan.fns, &header, &mut h);
        unit.fns = apis;
        bodies.push(body);
    }
    if cx.plan.panic == PanicMode::Poison {
        let symbol = take_panic_name(cx.opts);
        let _ = writeln!(
            h,
            "\n/* panic = \"poison\" (spec §9.2): a panic inside `process` zeroes the outputs, poisons the instance\n * (`process` returns 1 until `reset`); a panic inside an exported function returns a zero value and\n * {symbol}() reports it once. */"
        );
        let _ = writeln!(h, "int {symbol}(void);");
        unit.take_panic = Some(symbol);
    }
    h.push_str("\n#ifdef __cplusplus\n}\n#endif\n");
    unit.headers.push((header, h));
    bodies
}

/// A number of `@param` in the `float` of the table (§14.2, until W10-03); a
/// `Bool` is the E0200 of [`wrappers`].
fn table_number(n: Option<ParamNumber>) -> R<Option<f64>> {
    match n {
        Some(ParamNumber::Float(x)) => Ok(Some(x)),
        Some(ParamNumber::Int(x)) => Ok(Some(x as f64)),
        Some(ParamNumber::Bool(_)) => Err(crate::emit::internal("a `Bool` value in the table of the parameters")),
        None => Ok(None),
    }
}

fn flow_header(cx: &mut Cx, e: &FlowExport, header: &str, h: &mut String) -> R<(crate::FlowApi, R<String>)> {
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
    let _ = writeln!(h, "#define {} {}\n", e.name(ParamCount), e.params.len());
    let _ = writeln!(h, "typedef struct {sym} {sym};   /* the state (fast region); opaque */");
    // Params struct with the input names (spec §14.2).
    let mut params_fields = Vec::new();
    if fns.params.is_some() {
        let _ = write!(h, "typedef struct {params_ty} {{");
        for (name, ty, _) in &e.params {
            let tn = scalar_c(cx, *ty, e.at, name);
            let _ = write!(h, " {tn} {};", ident(name));
            params_fields.push(crate::ApiField { name: name.clone(), c_name: ident(name), c_type: tn });
        }
        let _ = writeln!(h, " }} {params_ty};");
    }
    h.push('\n');
    let cfg = config_args(cx, e)?;
    let _ = writeln!(
        h,
        "/* Memory is the caller's: `s` has {size_name} bytes aligned to {align_name}.\n * `bulk` has {bulk_size_name} bytes aligned to {bulk_align_name} (NULL allowed when size is 0).\n * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */"
    );
    let _ = writeln!(
        h,
        "/* 0: ok, 1: `init` panicked (panic = \"poison\" only), 2: required `bulk` is NULL.\n * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */"
    );
    let _ = writeln!(h, "int  {init}({sym}* s, void* bulk, {}float sample_rate);", cfg.decls);
    let _ = writeln!(h, "void {reset}({sym}* s);   /* clears `_poisoned`; no effect on an uninitialized instance */");
    if fns.params_default.is_some() {
        let params_default = e.name(ParamsDefault);
        let _ = writeln!(h, "void {params_default}({params_ty}* p);");
    }
    let io = process_io(cx, e)?;
    let _ = writeln!(
        h,
        "/* 0: ok, 1: poisoned or uninitialized, 2: overlapping buffers that are not an in-place pair (an in-place pair\n * is an input and an output of the same element type at the same pointer). On 1 and 2 all outputs are zero. */"
    );
    let _ = writeln!(h, "int  {process_name}({sym}* s, {}uint32_t frames);", io.decls);
    if !e.params.is_empty() {
        let param_info = e.name(ParamInfo);
        let _ = writeln!(h, "extern const onsa_param_info {param_info}[{}];", e.params.len());
    }
    if cx.plan.alloc {
        let new = e.name(New);
        let free = e.name(Free);
        let _ = writeln!(h, "\n/* Convenience on targets with a heap. */");
        let _ = writeln!(
            h,
            "{sym}* {new}({}float sample_rate);   /* NULL when out of memory or `init` panicked */",
            cfg.decls
        );
        let _ = writeln!(h, "void {free}({sym}* s);");
    }
    let wrappers = wrappers(cx, e, &cfg, &io);
    let process_args = io
        .params
        .into_iter()
        .map(|p| crate::IoArg {
            c_type: cx.names.name(p.elem),
            planar: p.planar,
            name: p.onsa,
            c_name: p.name,
            output: p.output,
        })
        .collect();
    let api = crate::FlowApi {
        flow: meta.name.clone(),
        symbol: sym.to_owned(),
        header: header.to_string(),
        init_args: cfg.api,
        params_fields,
        process_args,
    };
    Ok((api, wrappers))
}

struct ConfigArgs {
    /// `float time, ` (empty when the config has no fields)
    decls: String,
    /// `(name, field)` pairs
    fields: Vec<(String, String)>,
    /// The arguments, for [`crate::FlowApi::init_args`].
    api: Vec<crate::ApiField>,
}

/// The arguments of `_init` and `_new` of the flow of `e`: the inputs of
/// `init`. A C name that is another's there is an E0200 ([`own_names`]).
fn config_args(cx: &mut Cx, e: &FlowExport) -> R<ConfigArgs> {
    let at = e.at;
    let mut decls = String::new();
    let mut out = Vec::new();
    let mut api = Vec::new();
    for (name, ty) in &e.init {
        let tn = scalar_c(cx, *ty, at, name);
        let _ = write!(decls, "{tn} {}, ", ident(name));
        out.push((ident(name), ident(name)));
        api.push(crate::ApiField { name: name.clone(), c_name: ident(name), c_type: tn });
    }
    let of: &[ApiName] = if cx.plan.alloc { &[Init, New] } else { &[Init] };
    let user = api.iter().map(|a| (a.c_name.clone(), format!("the `init` input `{}`", a.name))).collect();
    own_names(e, at, of, e.bulk.is_some(), user)?;
    Ok(ConfigArgs { decls, fields: out, api })
}

fn scalar_c(cx: &mut Cx, ty: CTy, at: onsa_diag::Span, name: &str) -> String {
    if !cx.m.tys.is_scalar(ty) {
        onsa_diag::internal::bug(Some(at), format!("non-scalar type of `{name}` in an exported flow"));
    }
    cx.names.name(ty)
}

/// One signal of `process`: a `Span` / planar parameter of the C API.
struct IoParam {
    name: String,
    /// The Onsa name (of the input or the field of the output).
    onsa: String,
    /// The type of the parameter or field: `Span[T]` or `[Span[T]; n]`.
    ty: CTy,
    elem: CTy,
    planar: Option<u32>,
    output: bool,
}

impl IoParam {
    fn new(signal: &Signal, output: bool) -> Self {
        let Signal { name, elem, channels, view } = signal;
        Self { name: ident(name), onsa: name.clone(), elem: *elem, planar: *channels, ty: *view, output }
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
    decls: String,
    params: Vec<IoParam>,
    groups: Vec<IoGroup>,
}

/// The names the wrappers give their own parameters and locals beside the
/// signals and the inputs of `init` (their other locals begin with `onsa_`,
/// as no name of the program does, [`ident`]): (the wrapper, of a flow with
/// a bulk region alone, the name, what it is). The one list the C names of
/// the user are checked against ([`own_names`]); the `sample_rate` of
/// `_init` and `_new` is a name of the flow (E0304).
const WRAPPER_OWN: &[(ApiName, bool, &str, &str)] = &[
    (Process, false, "s", "the state"),
    (Process, false, "p", "the parameters"),
    (Process, false, "q", "the clamped parameters"),
    (Process, false, "frames", "the number of frames"),
    (Init, false, "s", "the state"),
    (Init, false, "bulk", "the bulk region"),
    (Init, false, "cfg", "the struct of the `init` inputs"),
    (New, false, "s", "the state"),
    (New, true, "b", "the bulk region"),
];

/// The C names `user` (with what the user wrote they are of) of the flow of
/// `e` in its wrappers `of`: a name that is another's in one of them is an
/// E0200 at the flow's name until W10-03 names the C API apart (R-15, §14.2).
fn own_names(e: &FlowExport, at: onsa_diag::Span, of: &[ApiName], bulk: bool, user: Vec<(String, String)>) -> R<()> {
    for &w in of {
        let own = WRAPPER_OWN.iter().filter(|o| o.0 == w && (bulk || !o.1));
        let mut seen: std::collections::HashMap<_, _> =
            own.map(|&(_, _, n, it)| (n.to_string(), format!("{it} `{n}`"))).collect();
        for (c, what) in &user {
            if let Some(other) = seen.insert(c.clone(), what.clone()) {
                let f = e.name(w);
                return Err(unsupported(at, Feature::ApiNames, &[c, f, &other, what]));
            }
        }
    }
    Ok(())
}

/// The local of the channels of the planar signal `p` in the wrapper.
fn spans_local(p: &IoParam) -> String {
    format!("{}_spans", p.name)
}

/// The C parameters in signal order, grouped for the call of `process` (§11.6).
fn process_io(cx: &mut Cx, e: &FlowExport) -> R<ProcessIo> {
    let (mut params, mut groups, mut decls) = (Vec::new(), Vec::new(), String::new());
    if cx.m.flows[e.flow].fns.params.is_some() {
        let _ = write!(decls, "const {}* p, ", e.name(Params));
    }
    for (arg, output) in e.input.iter().map(|i| (i, false)).chain([(&e.output, true)]) {
        let start = params.len();
        for signal in &arg.signals {
            let p = IoParam::new(signal, output);
            let et = scalar_c(cx, p.elem, e.at, &p.name);
            let c = if output { "" } else { "const " };
            let star = if p.planar.is_some() { "* const*" } else { "*" };
            let _ = write!(decls, "{c}{et}{star} {}, ", p.name);
            params.push(p);
        }
        groups.push(IoGroup { signals: start..params.len(), of: arg.of, by_ptr: arg.by_ptr });
    }
    let user = params.iter().flat_map(|p| {
        let spans = p.planar.map(|_| (spans_local(p), format!("the channels of the signal `{}`", p.onsa)));
        std::iter::once((p.name.clone(), format!("the signal `{}`", p.onsa))).chain(spans)
    });
    own_names(e, e.at, &[Process], false, user.collect())?;
    Ok(ProcessIo { decls, params, groups })
}

/// One channel of a signal of `process`: one pointer and its range.
struct IoRange {
    ptr: String,
    output: bool,
    /// The type of its elements, and its C spelling.
    elem: CTy,
    c_type: String,
}

/// Every channel of every signal of `process` (one range per pointer), from
/// the parameters of the Core `process` (R-141: by structure, not by name).
fn io_ranges(cx: &mut Cx, io: &ProcessIo) -> Vec<IoRange> {
    let mut ranges = Vec::new();
    for p in &io.params {
        let elem = p.elem;
        let c_type = cx.names.name(elem);
        let range = |ptr: String| IoRange { ptr, output: p.output, elem, c_type: c_type.clone() };
        match p.planar {
            None => ranges.push(range(p.name.clone())),
            Some(n) => ranges.extend((0..n).map(|k| range(channel_ptr(p, k)))),
        }
    }
    ranges
}

/// The pointer of channel `k` of a planar `[Span[T]; N]` parameter.
fn channel_ptr(p: &IoParam, k: u32) -> String {
    format!("{}[{k}]", p.name)
}

/// `body` guarded by `frames != 0` (S-204: a call of 0 frames reads no signal
/// pointer); nothing when `body` is empty.
fn when_frames(body: &str, indent: &str) -> String {
    if body.is_empty() { String::new() } else { format!("{indent}if (frames != 0) {{\n{body}{indent}}}\n") }
}

/// The statements that zero every channel of every output, all `frames`
/// (R-12, S-199, S-206): every call that does not return 0 outputs silence.
fn zero_lines(cx: &mut Cx, io: &ProcessIo) -> String {
    let mut s = String::new();
    for r in io_ranges(cx, io).iter().filter(|r| r.output) {
        let _ = writeln!(s, "      memset({}, 0, (size_t)frames * sizeof({}));", r.ptr, r.c_type);
    }
    s
}

/// [`zero_lines`] when `frames != 0` (S-204: no pointer is read then).
fn zero_outputs(cx: &mut Cx, io: &ProcessIo) -> String {
    when_frames(&zero_lines(cx, io), "    ")
}

/// The overlap checks (spec §14.2, R-141): every output against every input
/// and every other output, each range measured by its own element type. Two
/// outputs at the same pointer are an error; an input and an output are
/// in place only when their byte ranges are the same. A call that returns 2
/// zeroes every output, where they overlap too, and evaluates nothing (S-206).
fn overlap_checks(cx: &mut Cx, io: &ProcessIo) -> String {
    let ranges = io_ranges(cx, io);
    let mut conds = Vec::new();
    for (i, a) in ranges.iter().enumerate() {
        for b in ranges.iter().skip(i + 1) {
            // S-409: two inputs are not checked (they are only read); every pair with an output is.
            if !(a.output || b.output) {
                continue;
            }
            // S-403: the one pair that may share a pointer is an input and an output of the same
            // element type (in place); any other pair at the same pointer returns 2.
            let in_place = a.output != b.output && a.elem == b.elem;
            let same =
                if in_place { String::new() } else { format!("(const void*){} == (const void*){} || ", a.ptr, b.ptr) };
            conds.push(format!(
                "{same}onsa_overlaps({}, (size_t)frames * sizeof({}), {}, (size_t)frames * sizeof({}))",
                a.ptr, a.c_type, b.ptr, b.c_type
            ));
        }
    }
    if conds.is_empty() {
        return String::new();
    }
    let body = format!("    if ({}) {{\n{}      return 2;\n    }}\n", conds.join(" ||\n        "), zero_lines(cx, io));
    when_frames(&body, "  ")
}

/// The wrappers of one exported flow in the translation unit.
fn wrappers(cx: &mut Cx, e: &FlowExport, cfg: &ConfigArgs, io: &ProcessIo) -> R<String> {
    let meta = &cx.m.flows[e.flow];
    let fns = &meta.fns;
    let sym = e.name(State);
    let params_ty = e.name(Params);
    let init = e.name(Init);
    let reset = e.name(Reset);
    let process_name = e.name(Process);
    let state = cx.names.def(fns.state);
    let config = cx.names.def(fns.config);
    let bulk = e.bulk.map(|(id, _)| id);
    let fields = cx.fields(fns.state);
    let poisoned = ident(&fields[e.marks.poisoned].0);
    let initialized = ident(&fields[e.marks.initialized].0);
    let mut s = String::new();
    let _ = writeln!(s, "/* ---- export: {} ---- */", meta.name);

    // init
    let _ = writeln!(s, "int {init}({sym}* s, void* bulk, {}float sample_rate) {{", cfg.decls);
    let _ = writeln!(s, "  {config} cfg;");
    let _ = writeln!(s, "  memset(&cfg, 0, sizeof cfg);");
    for (arg, field) in &cfg.fields {
        let _ = writeln!(s, "  cfg.{field} = {arg};");
    }
    let arg = if let Some(b) = bulk {
        let _ = writeln!(s, "  if (!bulk) {{ memset(s, 0, sizeof(*s)); return 2; }}");
        format!(", ({}*)bulk", cx.names.def(b))
    } else {
        let _ = writeln!(s, "  (void)bulk;");
        String::new()
    };
    if cx.plan.panic == PanicMode::Poison {
        // The state is being built, so the wrapper's own jmp_buf catches the panic (T4-4).
        // The previous slot is restored on every exit so that a wrapper entered from an
        // interrupt (or a nested host call) does not clear the outer wrapper's target (S-26).
        let _ = writeln!(s, "  jmp_buf onsa_jb;");
        let _ = writeln!(s, "  jmp_buf* volatile onsa_prev = onsa_current_jmp;");
        // S-27: a panic inside `init` leaves the instance uninitialized: the state, both
        // regions of it, is zeroed (§14.2), `_initialized` stays false, 1 is returned.
        let _ = writeln!(s, "  if (setjmp(onsa_jb)) {{");
        let _ = writeln!(s, "    onsa_current_jmp = onsa_prev;");
        let _ = writeln!(s, "    memset(s, 0, sizeof(*s));");
        if let Some(b) = bulk {
            let _ = writeln!(s, "    memset(bulk, 0, sizeof({}));", cx.names.def(b));
        }
        let _ = writeln!(s, "    return 1;");
        let _ = writeln!(s, "  }}");
        let _ = writeln!(s, "  onsa_current_jmp = &onsa_jb;");
        let _ = writeln!(s, "  {}(s, &cfg, sample_rate{arg});", cx.after_setjmp(fns.init));
        let _ = writeln!(s, "  onsa_current_jmp = onsa_prev;");
    } else {
        let _ = writeln!(s, "  {}(s, &cfg, sample_rate{arg});", cx.fn_name(fns.init));
    }
    let _ = writeln!(s, "  return 0;");
    let _ = writeln!(s, "}}\n");

    // reset
    let _ = writeln!(s, "void {reset}({sym}* s) {{ if (!s->{initialized}) return; {}(s); }}\n", cx.fn_name(fns.reset));

    // params_default
    if let Some(pd) = fns.params_default {
        let params_default = e.name(ParamsDefault);
        let _ = writeln!(s, "void {params_default}({params_ty}* p) {{ {}(p); }}\n", cx.fn_name(pd));
    }

    // process
    let _ = writeln!(s, "int {process_name}({sym}* s, {}uint32_t frames) {{", io.decls);
    if let Some(id) = fns.params {
        let _ = writeln!(s, "  {} q;", cx.names.def(id));
    }
    // The order of the entry (spec §14.2, §11.6): a poisoned or uninitialized instance outputs
    // silence and returns 1 (R-12, S-199); the overlap checks (2); then the call. A call of 0
    // frames reads none of the signal pointers (they may be NULL) and checks no overlap (S-204).
    // S-404: an instance that is poisoned or uninitialized returns 1 even when the
    // buffers overlap (the 1 is decided first).
    for p in io.params.iter().filter(|p| p.planar == Some(0)) {
        // `[Span[T]; 0]`: no channel pointer is read (S-407), so the parameter is not referenced.
        let _ = writeln!(s, "  (void){};", p.name);
    }
    if io_ranges(cx, io).is_empty() {
        // No channel at all (S-407): only the Core `process` reads `frames`, through no span.
        let _ = writeln!(s, "  (void)frames;");
    }
    let zero = zero_outputs(cx, io);
    let _ = writeln!(s, "  if (!s->{initialized} || s->{poisoned}) {{");
    let _ = writeln!(s, "{zero}    return 1;\n  }}");
    s.push_str(&overlap_checks(cx, io));
    let mut args = vec!["s".to_string()];
    if fns.params.is_some() {
        let _ = writeln!(s, "  q = *p;");
        args.push("&q".to_string());
    }
    for (name, ty, pm) in &e.params {
        let Some(pm) = pm else { continue };
        let (Some(min), Some(max)) = (table_number(pm.number(ParamKey::Min))?, table_number(pm.number(ParamKey::Max))?)
        else {
            continue;
        };
        match cx.kind(*ty) {
            TyKind::Float(onsa_core::FloatKind::F32) => {
                let _ = writeln!(
                    s,
                    "  q.{} = onsa_clamp_f32(q.{}, {}, {});",
                    ident(name),
                    ident(name),
                    f32_lit(min as f32),
                    f32_lit(max as f32)
                );
            }
            TyKind::Float(onsa_core::FloatKind::F64) => {
                let _ = writeln!(
                    s,
                    "  q.{} = onsa_clamp_f64(q.{}, {}, {});",
                    ident(name),
                    ident(name),
                    crate::emit::f64_lit(min),
                    crate::emit::f64_lit(max)
                );
            }
            _ => {}
        }
    }
    if cx.plan.panic == PanicMode::Poison {
        // T4-4 (spec §9.2): a panic inside `process` lands here; the outputs
        // are zeroed and the instance is poisoned until `reset`. The jmp_buf
        // is the wrapper's own (S-26): the state layout stays host-independent.
        // The previous slot is restored on every exit so that a wrapper entered from an
        // interrupt (or a nested host call) does not clear the outer wrapper's target (S-26).
        let _ = writeln!(s, "  jmp_buf onsa_jb;");
        let _ = writeln!(s, "  jmp_buf* volatile onsa_prev = onsa_current_jmp;");
        let _ = writeln!(s, "  if (setjmp(onsa_jb)) {{");
        let _ = writeln!(s, "    onsa_current_jmp = onsa_prev;");
        s.push_str(&zero);
        let _ = writeln!(s, "    s->{poisoned} = true;");
        let _ = writeln!(s, "    return 1;");
        let _ = writeln!(s, "  }}");
        let _ = writeln!(s, "  onsa_current_jmp = &onsa_jb;");
    }
    args.extend(process_args(cx, io, &mut s));
    let process = fns.process.ok_or_else(|| crate::emit::internal("an exported flow with no `process`"))?;
    // Under poison the call follows the `setjmp`: the guarded twin (R-167).
    let _ = writeln!(s, "  {}({});", cx.after_setjmp(process), args.join(", "));
    if cx.plan.panic == PanicMode::Poison {
        let _ = writeln!(s, "  onsa_current_jmp = onsa_prev;");
    }
    let _ = writeln!(s, "  return 0;");
    let _ = writeln!(s, "}}\n");

    // Parameter metadata table.
    // §14.2: the table writes no truth value as a number; the field of a `Bool` is W10-03's.
    if let Some((name, _, _)) = e.params.iter().find(|(_, _, p)| p.as_ref().is_some_and(|p| p.kind == ParamKind::Bool))
    {
        return Err(unsupported(e.at, Feature::ParamBoolTable, &[name]));
    }
    if !e.params.is_empty() {
        let param_info = e.name(ParamInfo);
        let _ = writeln!(s, "const onsa_param_info {param_info}[{}] = {{", e.params.len());
        for (name, _, pm) in &e.params {
            let f = |k: ParamKey| -> R<String> {
                Ok(table_number(pm.as_ref().and_then(|p| p.number(k)))?
                    .map_or_else(|| "NAN".into(), |x| f32_lit(x as f32)))
            };
            let t = |k: ParamKey| pm.as_ref().and_then(|p| p.text(k)).map(str::to_string);
            let (min, max, def, step, unit, scale, label, id) = match pm {
                Some(_) => (
                    f(ParamKey::Min)?,
                    f(ParamKey::Max)?,
                    f(ParamKey::Default)?,
                    f(ParamKey::Step)?,
                    t(ParamKey::Unit).unwrap_or_default(),
                    t(ParamKey::Scale).unwrap_or_else(|| "linear".into()),
                    t(ParamKey::Label).unwrap_or_default(),
                    t(ParamKey::Id).unwrap_or_else(|| name.clone()),
                ),
                None => (
                    "NAN".into(),
                    "NAN".into(),
                    "NAN".into(),
                    "NAN".into(),
                    String::new(),
                    "linear".into(),
                    String::new(),
                    name.clone(),
                ),
            };
            let _ = writeln!(
                s,
                "  {{ {}, {}, {min}, {max}, {def}, {step}, {}, {}, {} }},",
                crate::emit::c_string(name),
                crate::emit::c_string(&id),
                crate::emit::c_string(&unit),
                crate::emit::c_string(&scale),
                crate::emit::c_string(&label)
            );
        }
        let _ = writeln!(s, "}};\n");
    }

    // _new / _free
    if cx.plan.alloc {
        let new = e.name(New);
        let free = e.name(Free);
        let _ = writeln!(s, "{sym}* {new}({}float sample_rate) {{", cfg.decls);
        let _ = writeln!(s, "  {sym}* s = ({sym}*)malloc(sizeof({state}));");
        let _ = writeln!(s, "  if (!s) return NULL;");
        if bulk.is_some() {
            let bulk_size_name = e.name(BulkSize);
            let _ = writeln!(s, "  {{ void* b = malloc({bulk_size_name}); if (!b) {{ free(s); return NULL; }}");
            let args: Vec<String> = cfg.fields.iter().map(|(a, _)| a.clone()).collect();
            let _ = writeln!(
                s,
                "    if ({init}(s, b, {}sample_rate) != 0) {{ free(b); free(s); return NULL; }} }}",
                args.iter().map(|a| format!("{a}, ")).collect::<String>()
            );
        } else {
            let args: Vec<String> = cfg.fields.iter().map(|(a, _)| a.clone()).collect();
            let _ = writeln!(
                s,
                "  if ({init}(s, NULL, {}sample_rate) != 0) {{ free(s); return NULL; }}",
                args.iter().map(|a| format!("{a}, ")).collect::<String>()
            );
        }
        let _ = writeln!(s, "  return s;");
        let _ = writeln!(s, "}}\n");
        let _ = writeln!(s, "void {free}({sym}* s) {{");
        let _ = writeln!(s, "  if (!s) return;");
        if let Some((_, i)) = e.bulk {
            let _ = writeln!(s, "  free(s->{});", ident(&fields[i].0));
        }
        let _ = writeln!(s, "  free(s);");
        let _ = writeln!(s, "}}\n");
    }
    let _ = state;
    Ok(s)
}

/// The arguments of the Core `process` in its wrapper, after the locals
/// that hold them (written to `s`): the views of the signals, and an `In`
/// or `Out` made of them.
fn process_args(cx: &mut Cx, io: &ProcessIo, s: &mut String) -> Vec<String> {
    let mut views = Vec::new();
    for p in &io.params {
        let elem = p.elem;
        let tag = cx.names.tag(elem);
        let cast = if p.output { String::new() } else { format!("({}*)", cx.names.name(elem)) };
        match p.planar {
            None => views.push(format!("onsa_span_{tag}_of({cast}{}, frames)", p.name)),
            Some(n) => {
                let arr = cx.names.name(p.ty);
                let spans = spans_local(p);
                let _ = writeln!(s, "  {arr} {spans};");
                for k in 0..n {
                    // With 0 frames the array of channel pointers is not read (S-204).
                    let _ = writeln!(
                        s,
                        "  {spans}.a[{k}] = onsa_span_{tag}_of({cast}(frames != 0 ? {} : NULL), frames);",
                        channel_ptr(p, k)
                    );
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
        let local = format!("onsa_io{k}");
        let _ = writeln!(s, "  {} {local};", cx.names.name(id));
        for (p, view) in io.params[g.signals.clone()].iter().zip(&views[g.signals.clone()]) {
            let field = &p.name;
            let _ = writeln!(s, "  {local}.{field} = {view};");
        }
        args.push(format!("&{local}"));
    }
    args
}

fn fn_header(cx: &mut Cx, fns: &[FnExport], header: &str, h: &mut String) -> (Vec<crate::FnApi>, String) {
    let mut apis = Vec::new();
    let mut wrappers = String::new();
    for f in fns {
        let sig = fn_signature(cx, f);
        wrappers.push_str(&fn_wrapper(cx, f, &sig));
        let _ = writeln!(h, "{};", sig.proto);
        apis.push(crate::FnApi {
            fn_: cx.m.fn_(f.fn_).name.clone(),
            symbol: f.symbol.clone(),
            header: header.to_string(),
            params: sig.params,
            ret: sig.ret,
        });
    }
    (apis, wrappers)
}

/// The signature of an exported function.
struct FnSignature {
    proto: String,
    /// The arguments the wrapper forwards to the inner function.
    fwd: Vec<String>,
    params: Vec<crate::FnParam>,
    ret: Option<String>,
}

/// The prototype, the argument forwarding and the API of an exported function.
fn fn_signature(cx: &mut Cx, f: &FnExport) -> FnSignature {
    let sym = &f.symbol;
    let ret = f.ret.map(|ty| cx.names.name(ty));
    let mut decls = Vec::new();
    let mut fwd = Vec::new();
    let mut params = Vec::new();
    for p in &f.params {
        let name = ident(&p.name);
        let et = cx.names.name(p.ty);
        let field = crate::ApiField { name: p.name.clone(), c_name: name.clone(), c_type: et.clone() };
        params.push(crate::FnParam { field, kind: p.kind });
        match p.kind {
            FnParamKind::Scalar | FnParamKind::InoutScalar => {
                let star = if p.kind == FnParamKind::InoutScalar { "*" } else { "" };
                decls.push(format!("{et}{star} {name}"));
                fwd.push(name);
            }
            FnParamKind::Span { inout } => {
                let tag = cx.names.tag(p.ty);
                let c = if inout { "" } else { "const " };
                decls.push(format!("{c}{et}* {name}, uint32_t {name}_len"));
                fwd.push(format!("onsa_span_{tag}_of(({et}*){name}, {name}_len)"));
            }
        }
    }
    let plist = if decls.is_empty() { "void".into() } else { decls.join(", ") };
    let proto = format!("{} {sym}({plist})", ret.as_deref().unwrap_or("void"));
    FnSignature { proto, fwd, params, ret }
}

fn fn_wrapper(cx: &Cx, f: &FnExport, sig: &FnSignature) -> String {
    let FnSignature { proto, fwd, ret, .. } = sig;
    let f = f.fn_;
    let def = cx.m.fn_(f);
    let inner = cx.fn_name(f).to_string();
    let mut s = String::new();
    let _ = writeln!(s, "/* ---- export: {} ---- */", def.name);
    let _ = writeln!(s, "{proto} {{");
    if cx.plan.panic == PanicMode::Poison {
        // T4-4 (spec §9.2): panics do not cross the FFI boundary; the call
        // returns a zero value and `<prefix>take_panic()` reports it.
        // The previous slot is restored on every exit so that a wrapper entered from an
        // interrupt (or a nested host call) does not clear the outer wrapper's target (S-26).
        let _ = writeln!(s, "  jmp_buf onsa_jb;");
        let _ = writeln!(s, "  jmp_buf* volatile onsa_prev = onsa_current_jmp;");
        match ret {
            Some(r) => {
                let _ = writeln!(s, "  {r} onsa_r;");
                let _ = writeln!(
                    s,
                    "  if (setjmp(onsa_jb)) {{ onsa_current_jmp = onsa_prev; onsa_last_panic = 1; memset(&onsa_r, 0, sizeof onsa_r); return onsa_r; }}"
                );
            }
            None => {
                let _ = writeln!(
                    s,
                    "  if (setjmp(onsa_jb)) {{ onsa_current_jmp = onsa_prev; onsa_last_panic = 1; return; }}"
                );
            }
        }
        let _ = writeln!(s, "  onsa_current_jmp = &onsa_jb;");
        match ret {
            Some(_) => {
                let _ = writeln!(s, "  onsa_r = {}({});", cx.after_setjmp(f), fwd.join(", "));
                let _ = writeln!(s, "  onsa_current_jmp = onsa_prev;");
                let _ = writeln!(s, "  return onsa_r;");
            }
            None => {
                let _ = writeln!(s, "  {}({});", cx.after_setjmp(f), fwd.join(", "));
                let _ = writeln!(s, "  onsa_current_jmp = onsa_prev;");
            }
        }
    } else if ret.is_none() {
        let _ = writeln!(s, "  {inner}({});", fwd.join(", "));
    } else {
        let _ = writeln!(s, "  return {inner}({});", fwd.join(", "));
    }
    let _ = writeln!(s, "}}\n");
    s
}

/// The name of `<prefix>take_panic`, how an exported function reports a
/// panic in this version (W10-03 removes it): the one place that makes it,
/// for the headers, the definition and [`crate::CUnit::take_panic`].
pub(crate) fn take_panic_name(opts: &crate::EmitOptions) -> String {
    format!("{}take_panic", opts.prefix())
}

/// `<prefix>take_panic` and its flag (one per translation unit, T4-4).
pub(crate) fn take_panic(cx: &Cx) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "/* ---- panic = \"poison\": the last exported function call panicked (spec §9.2) ---- */");
    let _ = writeln!(s, "static ONSA_THREAD_LOCAL int onsa_last_panic = 0;");
    let _ = writeln!(
        s,
        "int {}(void) {{ int p = onsa_last_panic; onsa_last_panic = 0; return p; }}\n",
        take_panic_name(cx.opts)
    );
    s
}

#[cfg(test)]
mod tests;
