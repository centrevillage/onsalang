//! C entries for the render calls of tests (§11.6, §13.4).
use crate::{CUnit, EmitOptions, emit::Cx, emit::unit};
use onsa_core::{
    CTy, Module, TyKind, TypeDefKind, Types,
    export::{ExportPlan, PanicMode},
};
use onsa_diag::Diagnostic;
use std::{collections::HashSet, fmt::Write as _};

/// Emit the selected renderable flows (distinct indices in `m.flows`).
/// Link the source with [`HOST`], defining `ONSA_PANIC_HANDLER=onsa__test_panic`.
pub fn emit(m: &Module, flows: &[usize], opts: &EmitOptions) -> Result<CUnit, Vec<Diagnostic>> {
    unit::check_form(m);
    let plan = ExportPlan { export_prefix: None, panic: PanicMode::Trap, alloc: false, flows: vec![], fns: vec![] };
    let roots: Vec<_> = flows
        .iter()
        .flat_map(|&i| {
            let f = &m.flows[i].fns;
            [f.init, f.process.unwrap()]
        })
        .collect();
    unit::emit_roots(m, &plan, opts, &roots, |cx, _, _| {
        let mut io = Codecs::default();
        let mut entry = String::from("void onsa__test_render(uint32_t flow) {\n  switch (flow) {\n");
        for &i in flows {
            io.case(cx, i, &mut entry);
        }
        entry.push_str("  default: _Exit(4);\n  }\n}\n");
        vec![PRELUDE.into(), io.defs, entry]
    })
}

pub const HOST: &str = include_str!("../../../runtime/c/onsa__test_host.c");

const PRELUDE: &str = r#"
#if !defined(__BYTE_ORDER__) || !defined(__ORDER_LITTLE_ENDIAN__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "render tests require a little-endian host"
#endif
#include <stdlib.h>
_Static_assert(sizeof(bool) == 1, "render Bool width");
void onsa__test_read(void*, size_t, size_t);
void onsa__test_write(const void*, size_t, size_t);
ONSA__INLINE void* onsa__test_alloc(size_t n, size_t size) {
  void* p = calloc(n ? n : 1, size);
  if (!p) _Exit(4);
  return p;
}
"#;

#[derive(Default)]
struct Codecs {
    seen: HashSet<(CTy, bool)>,
    defs: String,
}

impl Codecs {
    /// Emit dependencies first, once per type and direction.
    fn codec(&mut self, cx: &mut Cx, ty: CTy, read: bool) -> String {
        let io = if read { "onsa__test_read" } else { "onsa__test_write" };
        let name = format!("{io}_{}", ty.index());
        if !self.seen.insert((ty, read)) {
            return name;
        }
        let mut s = format!("static void {name}({}* x) {{\n  (void)x;\n", cx.names.name(ty));
        // Validate Bool through bytes before C can read an invalid bool representation.
        let scalars = |t: CTy, p: &str, n: &str| {
            let mut s = format!("  {io}({p}, sizeof *{p}, {n});\n");
            if read {
                let bad = match cx.kind(t) {
                    TyKind::Bool => format!("((const unsigned char*){p})[i] > 1"),
                    TyKind::Char => format!("{p}[i] > 0x10ffff || ({p}[i] >= 0xd800 && {p}[i] <= 0xdfff)"),
                    _ => return s,
                };
                let _ = writeln!(s, "  for (uint32_t i = 0; i != {n}; i++) if ({bad}) _Exit(4);");
            }
            s
        };
        let mut field = |cx: &mut Cx, t, path: String| format!("  {}(&x->{path});\n", self.codec(cx, t, read));
        match *cx.kind(ty) {
            TyKind::Unit => {}
            TyKind::Tuple(ref ts) => {
                for (i, &t) in ts.iter().enumerate() {
                    s.push_str(&field(cx, t, format!("f{i}")));
                }
            }
            TyKind::Struct(id) | TyKind::Enum(id) => match &cx.m.ty(id).kind {
                TypeDefKind::Struct { fields } => {
                    for (i, &(_, t)) in fields.iter().enumerate() {
                        s.push_str(&field(cx, t, cx.names.member(id, i).into()));
                    }
                }
                TypeDefKind::Enum { variants } => {
                    if read {
                        s.push_str("  uint32_t tag;\n  onsa__test_read(&tag, 4, 1);\n  x->tag = tag;\n");
                    } else {
                        s.push_str("  uint32_t tag = x->tag;\n  onsa__test_write(&tag, 4, 1);\n");
                    }
                    s.push_str("  switch (tag) {\n");
                    for (i, (_, ts)) in variants.iter().enumerate() {
                        let _ = writeln!(s, "  case {i}:");
                        for (j, &t) in ts.iter().enumerate() {
                            s.push_str(&field(cx, t, format!("u.{}.f{j}", cx.names.member(id, i))));
                        }
                        s.push_str("    break;\n");
                    }
                    s.push_str("  default: _Exit(4);\n  }\n");
                }
                TypeDefKind::Event { inputs } => {
                    s.push_str("  onsa__test_read(&x->pos, 4, 1);\n  onsa__test_read(&x->input, 4, 1);\n  switch (x->input) {\n");
                    for (i, &(_, t)) in inputs.iter().enumerate() {
                        let _ = writeln!(s, "  case {i}:");
                        if t != Types::UNIT {
                            s.push_str(&field(cx, t, format!("v.{}", cx.names.member(id, i))));
                        }
                        s.push_str("    break;\n");
                    }
                    s.push_str("  default: _Exit(4);\n  }\n");
                }
                TypeDefKind::Opaque => unreachable!(),
            },
            TyKind::Array(t, _) | TyKind::Span(t) => {
                let (p, n) = if let TyKind::Array(_, n) = *cx.kind(ty) {
                    ("x->a", n.to_string())
                } else {
                    let _ = writeln!(s, "  {io}(&x->len, 4, 1);");
                    if read {
                        s.push_str("  x->ptr = onsa__test_alloc(x->len, sizeof *x->ptr);\n");
                    }
                    ("x->ptr", "x->len".into())
                };
                if cx.m.tys.is_scalar(t) {
                    s.push_str(&scalars(t, p, &n));
                } else {
                    let _ = writeln!(s, "  for (uint32_t i = 0; i != {n}; i++) {}(&{p}[i]);", self.codec(cx, t, read));
                }
            }
            _ if cx.m.tys.is_scalar(ty) => {
                s.push_str(&scalars(ty, "x", "1"));
            }
            _ => unreachable!(),
        }
        let _ = writeln!(self.defs, "{s}}}");
        name
    }

    fn case(&mut self, cx: &mut Cx, i: usize, s: &mut String) {
        let flow = &cx.m.flows[i];
        let f = &flow.fns;
        let process = f.process.unwrap();
        let def = cx.m.fn_(process);
        let events = flow.out_per_frame.is_some();
        let args = &cx.m.fn_(f.render.unwrap()).params;
        let rate = args.len() - 1;
        let source = rate - 1;
        let _ = writeln!(s, "  case {i}: {{");
        if events {
            s.push_str("  uint32_t n;\n  onsa__test_read(&n, 4, 1);\n");
        }
        // render([cfg], [params], [events], source, sample_rate). Only events
        // and a sample source own input buffers here (§11.6).
        let config = usize::from(f.config.is_some());
        let views = config + usize::from(f.params.is_some());
        let mut free = String::new();
        for (j, p) in args.iter().enumerate() {
            let name = cx.names.name(p.ty);
            let read = self.codec(cx, p.ty, true);
            let _ = writeln!(s, "  {name} a{j} = {{0}};\n  {read}(&a{j});");
            if (views..rate).contains(&j) && p.ty != Types::U32 {
                buffers(cx, p.ty, &format!("a{j}"), false, &mut free);
            }
        }
        if !events {
            let mut first = format!("a{source}");
            let mut ty = args[source].ty;
            if let TyKind::Struct(id) = *cx.kind(ty) {
                let _ = write!(first, ".{}", cx.names.member(id, 0));
                ty = cx.fields(id)[0].1;
            }
            if cx.m.tys.is_planar(ty) {
                first.push_str(".a[0]");
            }
            if ty != Types::U32 {
                first.push_str(".len");
            }
            let _ = writeln!(s, "  uint32_t n = {first};");
        }
        let output = def.params.last().unwrap().ty;
        let _ = writeln!(s, "  {} out;", cx.names.name(output));
        buffers(cx, output, "out", true, s);
        buffers(cx, output, "out", false, &mut free);
        let _ = writeln!(s, "  {}* state = onsa__test_alloc(1, sizeof *state);", cx.names.def(f.state));
        s.push_str(crate::export::FP_ENTER);
        for j in 0..args.len() {
            let _ = writeln!(s, "  ONSA__FP_VALUE(a{j});");
        }
        let cfg = if f.config.is_some() { "&a0, " } else { "" };
        let _ = writeln!(s, "  {}(state, {cfg}a{rate});\n  ONSA__FP_VALUE(*state);", cx.after_setjmp(f.init));
        // process(s, [params], [events], [input or frames], output) omits
        // frames for sample output. Its signature gives the exact prefix to pass.
        let mut call = vec!["state".to_string()];
        let last = def.params.len() - 1;
        for (k, p) in def.params[1..].iter().enumerate() {
            let ptr = if p.mode.by_address(&cx.m.tys, p.ty) { "&" } else { "" };
            let arg = if k + 1 == last { "out".into() } else { format!("a{}", k + config) };
            call.push(format!("{ptr}{arg}"));
        }
        let store = if events { "uint32_t used = " } else { "" };
        let _ = writeln!(
            s,
            "  ONSA__FP_VALUE(out);\n  {store}{}({});\n  ONSA__FP_VALUE(out);",
            cx.after_setjmp(process),
            call.join(", ")
        );
        if events {
            s.push_str("  ONSA__FP_VALUE(used);\n  out.len = used;\n");
        }
        let _ = writeln!(s, "  {}", crate::export::FP_LEAVE);
        s.push_str("  onsa__test_write(&(uint32_t){0}, 4, 1);\n");
        let _ = writeln!(s, "  {}(&out);\n  free(state);\n{free}  return;\n  }}", self.codec(cx, output, false));
    }
}

/// The views of process: an optional struct of signals, each possibly planar.
fn buffers(cx: &Cx, ty: CTy, x: &str, allocate: bool, s: &mut String) {
    match *cx.kind(ty) {
        TyKind::Struct(id) => {
            for (i, &(_, t)) in cx.fields(id).iter().enumerate() {
                buffers(cx, t, &format!("{x}.{}", cx.names.member(id, i)), allocate, s);
            }
        }
        TyKind::Array(t, n) => {
            let _ = writeln!(s, "  for (uint32_t i = 0; i != {n}; i++) {{");
            buffers(cx, t, &format!("{x}.a[i]"), allocate, s);
            s.push_str("  }\n");
        }
        TyKind::Span(_) if allocate => {
            let _ = writeln!(s, "  {x}.len = n;\n  {x}.ptr = onsa__test_alloc(n, sizeof *{x}.ptr);");
        }
        TyKind::Span(_) => {
            let _ = writeln!(s, "  free({x}.ptr);");
        }
        _ => unreachable!(),
    }
}
