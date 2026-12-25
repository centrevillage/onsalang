//! Drive the public C API of an exported flow.
use super::shape::{FRAMES, SAMPLE_RATE, Shape};
use super::{At, Output, Panic, Run};
use crate::c::{self, Toolchain};
use crate::capi;
use onsa_backend_c::{EmitOptions, FlowApi, test_unit};
use onsa_core::export::{ApiName, PanicMode, name};
use onsa_core::reach::FlowFp;
use onsa_driver::BuildOutput;
use onsa_interp::Value;
use std::fmt::Write as _;
use std::path::Path;

/// The line the C program's panic handler writes to stderr.
const PANIC_LINE: &str = "onsa-conformance-panic:";

/// The panic the C program reported on stderr (`PANIC_LINE at=<n> msg=<m>`;
/// `n` is -1 for `init`, the block otherwise).
pub(super) fn c_panic(stderr: &str) -> Result<Panic, String> {
    let line = stderr
        .lines()
        .find_map(|l| l.strip_prefix(PANIC_LINE))
        .ok_or_else(|| format!("the program exited as panicking but wrote no `{PANIC_LINE}` line:\n{stderr}"))?;
    let rest = line.trim_start().strip_prefix("at=").ok_or("no `at=` in the panic line")?;
    let (at, msg) = rest.split_once(" msg=").ok_or("no ` msg=` in the panic line")?;
    let at = match at.parse::<i64>().map_err(|e| format!("bad `at={at}`: {e}"))? {
        -1 => At::Init,
        b => At::Block(u32::try_from(b).map_err(|_| format!("bad `at={b}`"))?),
    };
    Ok(Panic { at, message: msg.to_string() })
}

/// The C program: reads the `init` values, the `param` values and the inputs
/// from stdin, runs the blocks, writes the outputs to stdout. The names come
/// from the C backend (`FlowApi`); the form of the calls from
/// [`crate::capi`]; the start of the program is [`c::driver_preamble`].
pub(super) fn c_driver(api: &FlowApi, shape: &Shape, panic: PanicMode) -> String {
    let mut d = c::driver_preamble(&[&api.header]);
    // A panic exits with a code (the trap is never reached), and says which check and where.
    let _ = writeln!(d, "static volatile int onsa_conformance_at = -1;   /* -1: init; else the block */");
    let _ = writeln!(
        d,
        "void onsa_conformance_panic(const char* msg, const char* file, uint32_t line) {{\n  \
         fprintf(stderr, \"{PANIC_LINE} at=%d msg=%s\\n(%s:%lu)\\n\", onsa_conformance_at, msg, file, (unsigned long)line);\n  \
         _Exit({});\n}}",
        c::PANIC_EXIT
    );
    if panic == PanicMode::Reset {
        let _ = writeln!(d, "_Noreturn void onsa_reset_hook(void) {{ _Exit({}); }}", c::PANIC_EXIT);
    }
    // The C types are the backend's records (D-15); an undeclared name where
    // a record is missing: the program does not compile (never a silent type).
    let io_type = |name: &str, output: bool| {
        api.process_args.iter().find(|a| a.name == name && a.output == output).map_or_else(
            || format!("onsa_conformance_no_signal_{}", onsa_backend_c::c_ident(name)),
            |a| a.c_type.clone(),
        )
    };
    for (i, s) in shape.inputs.iter().enumerate() {
        let _ = writeln!(d, "static {} in{i}[{}][{FRAMES}];", io_type(&s.name, false), s.channels());
    }
    for (o, s) in shape.outputs.iter().enumerate() {
        let _ = writeln!(d, "static {} out{o}[{}][{FRAMES}];", io_type(&s.name, true), s.channels());
    }
    d.push_str(&capi::storage(api, "mem", "bulk"));
    let _ = writeln!(d, "int main(void) {{");
    let _ = writeln!(d, "  if (!onsa_driver_signals()) return {};", c::SETUP_EXIT);
    if let Some(ty) = capi::params_type(api) {
        let _ = writeln!(d, "  {ty} p;\n  memset(&p, 0, sizeof p);");
    }
    for (i, (name, _)) in shape.config.iter().enumerate() {
        let t = api.config_fields.iter().flatten().find(|f| &f.name == name).map_or_else(
            || format!("onsa_conformance_no_init_input_{}", onsa_backend_c::c_ident(name)),
            |f| f.c_type.clone(),
        );
        let _ = writeln!(d, "  {t} c{i};\n  onsa_driver_need(&c{i}, sizeof c{i});");
    }
    for (name, _, _) in &shape.params {
        // An undeclared field where the record is missing: the program does not compile.
        let f = api.params_fields.iter().flatten().find(|f| &f.name == name).map_or_else(
            || format!("onsa_conformance_no_param_{}", onsa_backend_c::c_ident(name)),
            |f| f.c_name.clone(),
        );
        let _ = writeln!(d, "  onsa_driver_need(&p.{f}, sizeof p.{f});");
    }
    for i in 0..shape.inputs.len() {
        let _ = writeln!(d, "  onsa_driver_need(in{i}, sizeof in{i});");
    }
    capi::events(&mut d, api, shape.events.iter().map(|e| (e.pos, e.input.as_str(), e.payload.is_some())));
    d.push_str("  uint32_t frames; onsa_driver_need(&frames, sizeof frames);\n");
    if !shape.events.is_empty() {
        d.push_str("  uint32_t next = 0;\n");
    }
    let state = capi::state_type(api);
    let _ = writeln!(d, "  memset(bulk, 0xA5, sizeof bulk);");
    let _ = writeln!(d, "  {state}* s = ({state}*)mem;");
    // Without a bulk region the harness passes NULL (spec §14.2).
    let bulk = format!("{} ? bulk : NULL", name(&api.symbol, ApiName::BulkSize));
    let cfg = |f: &onsa_backend_c::ApiField| match shape.config.iter().position(|(n, _)| *n == f.name) {
        Some(i) => format!("c{i}"),
        // An undeclared name: the program does not compile (never a silent value).
        None => format!("onsa_conformance_no_value_for_{}", f.c_name),
    };
    let init = capi::init(&mut d, api, "s", &bulk, &cfg, &format!("{SAMPLE_RATE:.1}f"));
    let _ = writeln!(d, "  if ({init} != 0) return {};", c::API_ERROR_EXIT);
    let _ = writeln!(d, "  for (uint32_t b = 0; b < {FRAMES} / frames; b++) {{");
    let _ = writeln!(d, "    onsa_conformance_at = (int)b;");
    for (i, s) in shape.inputs.iter().enumerate() {
        if let Some(n) = s.planar {
            let chans: Vec<String> = (0..n).map(|c| format!("in{i}[{c}] + b * frames")).collect();
            let _ = writeln!(d, "    const {}* in{i}_ch[{n}] = {{ {} }};", io_type(&s.name, false), chans.join(", "));
        }
    }
    for (o, s) in shape.outputs.iter().enumerate() {
        if let Some(n) = s.planar {
            let chans: Vec<String> = (0..n).map(|c| format!("out{o}[{c}] + b * frames")).collect();
            let _ = writeln!(d, "    {}* out{o}_ch[{n}] = {{ {} }};", io_type(&s.name, true), chans.join(", "));
        }
    }
    let io = |a: &onsa_backend_c::IoArg| {
        let (list, prefix) = if a.output { (&shape.outputs, "out") } else { (&shape.inputs, "in") };
        Some(match list.iter().position(|s| s.name == a.name) {
            Some(i) if list[i].planar.is_some() => format!("{prefix}{i}_ch"),
            Some(i) => format!("{prefix}{i}[0] + b * frames"),
            // An undeclared name: the program does not compile (never a silent NULL).
            None => format!("onsa_conformance_no_signal_{}", a.c_name),
        })
    };
    let events = (!shape.events.is_empty()).then(|| {
        let _ = writeln!(
            d,
            "    uint32_t first = next;
    while (next < {}u && events[next].pos < (b + 1) * frames) {{
        events[next++].pos -= b * frames;
    }}",
            shape.events.len()
        );
        ("events + first", "(next - first)".to_string())
    });
    if shape.event_out.is_some() {
        let n = events.as_ref().map_or("0", |(_, n)| n.as_str());
        let a = name(&api.symbol, ApiName::OutEventsPerFrame);
        capi::events_out(&mut d, api, &format!("{a} * frames + {n}"));
    }
    let process = capi::process(api, "s", "&p", events, &io, "frames");
    let _ = writeln!(d, "    int status = {process};");
    if let Some((scalar, _)) = shape.event_out {
        capi::check_events_out(&mut d);
        d.push_str("    if (events_out.len > events_out.cap) { fprintf(stderr, \"event count exceeds cap\\n\"); return EXIT_FAILURE; }
    onsa_driver_write(&events_out.len, sizeof events_out.len);
    for (uint32_t j = 0; j < events_out.len; j++) {
        onsa_driver_write(&events_out.data[j].pos, sizeof events_out.data[j].pos);\n");
        if scalar.is_some() {
            d.push_str("        onsa_driver_write(&events_out.data[j].value, sizeof events_out.data[j].value);\n");
        }
        d.push_str("    }\n    free(events_mem);\n");
    }
    let _ = writeln!(d, "    if (status != 0) return {};", c::API_ERROR_EXIT);
    let _ = writeln!(d, "  }}");
    for (o, s) in shape.outputs.iter().enumerate() {
        let _ = writeln!(
            d,
            "  for (uint32_t c = 0; c < {}; c++) fwrite(out{o}[c], sizeof out{o}[c][0], {FRAMES}, stdout);",
            s.channels()
        );
    }
    let _ = writeln!(d, "  return 0;\n}}");
    d
}

/// The objects of the package's C (`c::compile_package`), made by the first flow of a build that needs them.
pub(super) type Package = Option<Result<Vec<std::path::PathBuf>, String>>;

const PANIC_HANDLER: &str = "onsa_conformance_panic";

/// Compile the program of one flow; its path. The package's C is the same for every flow of a build: compiled
/// once into `package`, then linked with each driver (X-35). The test build (`soft`) is compiled whole.
pub(super) fn c_build(
    out: &BuildOutput,
    api: &FlowApi,
    shape: &Shape,
    t: &Toolchain,
    (dir, sorted, package): (&Path, &mut Vec<String>, &mut Package),
    soft: Option<(usize, &[FlowFp])>,
) -> Result<std::path::PathBuf, String> {
    let pkg = dir.join("onsa-package"); // not a C name: never the directory of a flow
    let mut dir = dir.join(&api.symbol);
    let mut extra = Vec::new();
    let test;
    let soft_path;
    let (out, api) = if let Some((i, reached)) = soft {
        dir.push("soft");
        // Only this export should require bindings, even in a package with other exports.
        let mut module = out.module.clone();
        module.exports.flows.retain(|&(_, j)| j == i);
        module.exports.fns.clear();
        let settings = out.settings.clone();
        let opts = EmitOptions {
            prefix: out.prefix.clone(),
            fp_ftz: settings.fp_ftz,
            test_soft: true,
            panic_messages: settings.panic_messages,
            hot_section: settings.hot_section.clone(),
            ..Default::default()
        };
        let plan = opts.plan(&module, settings.panic, settings.provides_alloc);
        let unit = onsa_backend_c::emit(&module, &plan, &opts).map_err(|e| format!("{e:?}"))?;
        let bindings = test_unit::emit_soft(&module, &[i], reached, opts.fp_ftz).map_err(|e| format!("{e:?}"))?;
        c::write_files(&dir, &[("soft.c".into(), bindings.source)])?;
        soft_path = dir.join("soft.c");
        extra.push(soft_path.to_str().ok_or("non-UTF-8 path to soft.c")?);
        let files = unit.files(&opts);
        test = BuildOutput { module, settings, prefix: opts.prefix, unit, files };
        (&test, &test.unit.flows[0])
    } else {
        (out, api)
    };
    let driver = c_driver(api, shape, out.settings.panic);
    if soft.is_some() {
        return c::compile_driver(t, out, &dir, "driver.c", &driver, PANIC_HANDLER, &extra, Some(sorted));
    }
    let objects = package.get_or_insert_with(|| c::compile_package(t, out, &pkg, PANIC_HANDLER, sorted)).clone()?;
    c::link(t, out, (&pkg, &objects), (&dir, "driver.c", &driver), (PANIC_HANDLER, &[]), Some(sorted))
}

/// Run the program with `input` on stdin, within [`c::RUN_TIMEOUT`].
pub(super) fn c_exec(exe: &Path, t: &Toolchain, input: &[u8], shape: &Shape, block: u32) -> Result<Run, String> {
    let input = [input, &block.to_le_bytes()].concat();
    let done = c::run_program(exe, &[], t.runner, input, c::RUN_TIMEOUT)?;
    let Some(status) = done.status else {
        return Err(format!("the program ran longer than {}s", c::RUN_TIMEOUT.as_secs()));
    };
    let (bytes, err) = (done.stdout, done.stderr);
    match status.code() {
        Some(0) => {}
        Some(c::PANIC_EXIT) => return Ok(Run::Panicked(c_panic(&err)?)),
        Some(code) => {
            let what = c::exit_meaning(c::DriverKind::Conformance, code)
                .map_or_else(|| format!("exit {code}"), str::to_string);
            return Err(format!("the program failed: {what}\n{err}"));
        }
        None => return Err(format!("the program ended by a signal ({status})\n{err}")),
    }
    decode(&bytes, shape, block, "C")
}

pub(super) fn decode(bytes: &[u8], shape: &Shape, block: u32, backend: &str) -> Result<Run, String> {
    let mut output = Output::default();
    let mut at = 0;
    if let Some((scalar, _)) = shape.event_out {
        let mut take = |n| {
            let b = bytes.get(at..at + n).ok_or_else(|| format!("short event output at byte {at}"))?;
            at += n;
            Ok::<_, String>(b)
        };
        for b in 0..FRAMES / block {
            let n = u32::from_le_bytes(take(4)?.try_into().unwrap());
            for j in 0..n {
                let pos = u32::from_le_bytes(take(4)?.try_into().unwrap());
                if pos >= block {
                    return Err(format!("{backend} event {j} pos {pos} outside block {b}"));
                }
                let v = match scalar {
                    Some(s) => s.read(take(s.size())?).map_err(|e| format!("event {j} value: {e}"))?,
                    None => Value::Unit,
                };
                output.events.push((b * block + pos, v));
            }
        }
    }
    for s in &shape.outputs {
        let n = s.scalar.size();
        for _ in 0..s.channels() {
            let len = n * FRAMES as usize;
            let Some(b) = bytes.get(at..at + len) else {
                return Err(format!("the program wrote {} bytes, fewer than its outputs", bytes.len()));
            };
            output.channels.push(b.chunks_exact(n).map(|x| s.scalar.read(x)).collect::<Result<Vec<_>, _>>()?);
            at += len;
        }
    }
    if at != bytes.len() {
        return Err(format!("the program wrote {} bytes, more than its outputs ({at})", bytes.len()));
    }
    Ok(Run::Done(output))
}
