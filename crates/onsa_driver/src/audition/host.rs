//! The one-frame §14.2 caller for `onsa probe`. Both pipes use native byte order.
use super::{
    Audition, BuildError, CUnit, Loaded, PREFIX,
    probes::{Leaf, Scalar},
};
use crate::build::{self, CcError};
use onsa_core::export::{ApiName::*, FlowArg, FlowExport, ProcessArg};
use std::fmt::Write;
use std::io;
use std::process::{ChildStdin, Command, Output, Stdio};
use std::{fs, thread};

pub(super) const PACKAGE: &str = "probe";

impl Leaf {
    pub fn width(&self) -> usize {
        match self.ty {
            Scalar::Int(k) => k.bits() as usize / 8,
            Scalar::Float(onsa_core::FloatKind::F32) => 4,
            Scalar::Float(onsa_core::FloatKind::F64) => 8,
            Scalar::Bool => 1,
        }
    }
}

impl Audition {
    /// Compile the C returned by Probe::emit, then run it once for the entire input.
    pub fn run_probe(
        &self,
        loaded: &Loaded,
        leaf: &Leaf,
        notes: &[u32],
        send: impl FnOnce(ChildStdin) -> io::Result<()> + Send,
    ) -> Result<Output, BuildError> {
        let fail = |e: io::Error| BuildError::Usage(format!("probe host: {e}"));
        let tmp = std::path::absolute(std::env::temp_dir()).map_err(fail)?;
        let mut n = 0;
        let dir = loop {
            let dir = tmp.join(format!("onsa-probe-{}-{n}", std::process::id()));
            match fs::create_dir(&dir) {
                Ok(()) => break dir,
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => n += 1,
                Err(e) => return Err(fail(e)),
            }
        };
        let result = (|| {
            for (name, bytes) in &self.files {
                fs::write(dir.join(name), bytes).map_err(fail)?;
            }
            let host = dir.join("host.c");
            fs::write(&host, caller(self, leaf, notes)).map_err(fail)?;
            let exe = dir.join("run");
            let mut cc = build::cc();
            cc.args(crate::platform(&crate::host_triple()).unwrap().cflags);
            cc.arg("-DONSA_PANIC_HANDLER=onsa_probe_panic").arg(dir.join(CUnit::source_name(PREFIX, PACKAGE)));
            build::run_cc(cc.arg(host).arg("-o").arg(&exe).arg("-lm"), false).map_err(|e| match e {
                CcError::Environment(s) => BuildError::Usage(s),
                CcError::Rejected(error) => {
                    BuildError::Internal { sources: loaded.sources.clone(), error: Box::new(error) }
                }
            })?;
            let mut child = Command::new(exe)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .map_err(fail)?;
            let input = child.stdin.take().unwrap();
            // Drain both outputs while sending. A panic can close stdin early.
            thread::scope(|scope| {
                let sender = scope.spawn(move || send(input));
                let output = child.wait_with_output().map_err(fail)?;
                let sent = sender.join().unwrap();
                if output.status.code() != Some(1) {
                    sent.map_err(fail)?;
                }
                Ok(output)
            })
        })();
        let _ = fs::remove_dir_all(dir);
        result
    }
}

// Each channel has its own one-element buffer. Build planar pointer
// arrays with a loop, even when a single argument contains many channels.
fn buffers(a: &Audition, arg: &ProcessArg, input: bool, setup: &mut String, step: &mut String) -> String {
    let e = &a.plan.flows[0];
    let (name, row, qual) = if input { ("src", In, "const ") } else { ("dst", Out, "") };
    let mut result = format!("&{name}");
    if arg.of.is_some() {
        writeln!(setup, "  static {} {name};", e.name(row)).unwrap();
    }
    for (i, s) in arg.signals.iter().enumerate() {
        let ty = onsa_backend_c::scalar_c(a.module.tys.kind(s.elem)).unwrap();
        let data = format!("{name}_{i}");
        writeln!(setup, "  static {ty} {data}[{}];", s.channels.unwrap_or(1)).unwrap();
        if input {
            writeln!(step, "    READ({data});").unwrap();
        }
        let field = if arg.of.is_some() { format!("{name}.{}", s.name) } else { name.into() };
        if let Some(n) = s.channels {
            if arg.of.is_none() {
                writeln!(setup, "  static {qual}{ty} *{name}[{n}];").unwrap();
                result = name.into();
            }
            writeln!(setup, "  for (size_t k = 0; k < {n}; ++k) {field}[k] = &{data}[k];").unwrap();
        } else if arg.of.is_some() {
            writeln!(setup, "  {field} = {data};").unwrap();
        } else {
            result = data;
        }
    }
    result
}

fn events(e: &FlowExport, notes: &[u32], setup: &mut String, step: &mut String) {
    let n = notes.len();
    if n > 0 {
        writeln!(setup, "  static {} ev[{n}];", e.name(Event)).unwrap();
        step.push_str("    uint32_t word; READ(word);\n");
        for (i, &k) in notes.iter().enumerate() {
            let field = &e.events[k as usize].0;
            writeln!(step, "    ev[{i}].input = {k}; ev[{i}].v.{field} = word;").unwrap();
        }
        writeln!(step, "    uint32_t ev_count = word ? {n} : 0;").unwrap();
    }
    if e.event_out.is_some() {
        let (item, list, per) = (e.name(OutEvent), e.name(EventsOut), e.name(OutEventsPerFrame));
        writeln!(
            setup,
            "  enum {{ cap = {per} + {n} }};
  static {item} items[cap ? cap : 1];
  {list} out = {{ items, cap, 0 }};"
        )
        .unwrap();
    }
}

fn caller(a: &Audition, leaf: &Leaf, notes: &[u32]) -> String {
    let e = &a.plan.flows[0];
    let mut setup = String::new();
    let mut params = Vec::new();
    e.param_fields(&a.module, |name, _, _, meta| {
        params.push(match meta {
            Some(onsa_core::params::ParamInputMeta::Param(p)) => onsa_backend_c::param_field(p).c_name,
            _ => name.to_owned(),
        });
    });
    for (row, var, fields) in [
        (Config, FlowArg::Config.name(), e.init.iter().map(|x| x.0.clone()).collect()),
        (Params, FlowArg::Params.name(), params),
    ] {
        if !fields.is_empty() {
            writeln!(setup, "  {} {var};", e.name(row)).unwrap();
            for name in fields {
                writeln!(setup, "  READ({var}.{name});").unwrap();
            }
        }
    }
    let rows = onsa_backend_c::plugin::parameter_rows(e);
    let mut snap_decl = "";
    let mut snap = String::new();
    if !rows.is_empty() {
        let var = FlowArg::Params.name();
        for (i, (_, p)) in onsa_core::export::parameters(e).enumerate() {
            let name = onsa_backend_c::param_field(p).c_name;
            writeln!(setup, "  {var}.{name} = snap({i}, {var}.{name});").unwrap();
        }
        snap_decl = "static double snap(size_t, double);\n";
        snap = format!(
            "{}
static double snap(size_t i, double x) {{
  static const onsa__param knobs[] = {{
{rows}  }};
  return onsa__snap(&knobs[i], x);
}}",
            crate::plugin::HEADER
        );
    }
    let mut step = String::new();
    let input = e.input.as_ref().map(|arg| buffers(a, arg, true, &mut setup, &mut step));
    let output = e.output.as_ref().map(|arg| buffers(a, arg, false, &mut setup, &mut step));
    events(e, notes, &mut setup, &mut step);
    let (ev, len) = if notes.is_empty() { ("NULL", "0") } else { ("ev", "ev_count") };
    let cfg = format!("&{}", FlowArg::Config.name());
    let params = format!("i == 0 ? &{} : NULL", FlowArg::Params.name());
    let args = |args: &[FlowArg]| {
        args.iter()
            .map(|arg| match arg {
                FlowArg::State => "state",
                FlowArg::Bulk => "NULL",
                FlowArg::Config => &cfg,
                FlowArg::SampleRate => "rate",
                FlowArg::Params => &params,
                FlowArg::Events => ev,
                FlowArg::EventsLen => len,
                FlowArg::Input => input.as_deref().unwrap(),
                FlowArg::Output => output.as_deref().unwrap_or("&out"),
                FlowArg::Frames => "1",
            })
            .collect::<Vec<_>>()
            .join(", ")
    };
    let [size, align, bulk, init, process] = [Size, Align, BulkSize, Init, Process].map(|r| e.name(r));
    let (init_args, process_args) = (args(e.init_args()), args(&e.process_args()));
    let Leaf { offset, mark, count, stride, .. } = leaf;
    let width = leaf.width();
    let stem = CUnit::stem(PREFIX, PACKAGE);
    // Keep all extra headers below run: their macros can rewrite user fields.
    format!(
        r#"#include "{stem}.h"
{snap_decl}static int read_input(void *, size_t);
static int write_output(const void *, size_t);
#define READ(x) if (!read_input(&(x), sizeof(x))) return 2
static int run(void *state) {{
  _Static_assert({align} <= _Alignof(max_align_t) && {bulk} == 0, "probe state");
  float rate; uint64_t frames;
  READ(rate); READ(frames);
{setup}  if ({init}({init_args})) return 1;
  for (uint64_t i = 0; i < frames; ++i) {{
{step}    if ({process}({process_args})) return 1;
    const unsigned char *bytes = state;
    unsigned char valid = bytes[{mark}];
    if (!write_output(&valid, 1)) return 2;
    for (size_t j = 0; j < {count}; ++j) {{
      const unsigned char zero[{width}] = {{0}};
      const unsigned char *value = valid ? bytes + {offset} + j * {stride} : zero;
      if (!write_output(value, sizeof(zero))) return 2;
    }}
  }}
  return 0;
}}
#include <stdio.h>
#include <stdlib.h>
{snap}
static int read_input(void *p, size_t n) {{ return fread(p, n, 1, stdin) == 1; }}
static int write_output(const void *p, size_t n) {{ return fwrite(p, n, 1, stdout) == 1; }}
void onsa_probe_panic(const char *msg, const char *file, uint32_t line) {{
  fprintf(stderr, "%s:%u: panic: %s\n", file, (unsigned)line, msg);
}}
int main(void) {{
  void *state = malloc({size});
  if (!state) return 2;
  int result = run(state);
  free(state);
  return result ? result : (fflush(stdout) != 0 ? 2 : 0);
}}
"#
    )
}
