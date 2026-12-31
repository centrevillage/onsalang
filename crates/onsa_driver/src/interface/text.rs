use std::fmt::Write as _;

use super::{FieldIface, FnIface, Interface, Item, SizeDependsOn, TypeIface};

fn type_header(t: &TypeIface, keyword: &str, out: &mut String, indent: &str) {
    let mut line = indent.to_string();
    if !t.vis.is_empty() {
        line.push_str(&t.vis);
        line.push(' ');
    }
    let _ = write!(line, "{keyword} {}", t.name);
    if !t.generics.is_empty() {
        let _ = write!(line, "[{}]", t.generics.join(", "));
    }
    let mut props = Vec::new();
    if let Some(k) = &t.value_kind {
        props.push(k.clone());
    }
    if let (Some(s), Some(a)) = (t.size, t.align) {
        match (t.bulk_size, t.bulk_align) {
            (Some(b), Some(ba)) => props.push(format!("size {s}, bulk {b}, align {a}, bulk align {ba}")),
            _ => props.push(format!("size {s}, align {a}")),
        }
    }
    for condition in &t.size_depends_on {
        match condition {
            SizeDependsOn::Pointer => props.push("size depends on the pointer width".into()),
            SizeDependsOn::Bulk => props.push("differs with bulk memory".into()),
        }
    }
    if let Some(reason) = &t.no_size {
        props.push(format!("no size: {} at {}", reason.code, reason.span));
    }
    if !t.derives.is_empty() {
        props.push(format!("derive {}", t.derives.join(", ")));
    }
    if !props.is_empty() {
        let _ = write!(line, "  // {}", props.join("; "));
    }
    out.push_str(&line);
    out.push('\n');
}

pub(super) fn render_doc(doc: &[String], out: &mut String, indent: &str) {
    for line in doc {
        let _ = writeln!(out, "{indent}{line}");
    }
}

fn render_fp(relaxed: bool, out: &mut String, indent: &str) {
    if relaxed {
        let _ = writeln!(out, "{indent}@fp(relaxed)");
    }
}

fn render_export(export: bool, out: &mut String, indent: &str) {
    if export {
        let _ = writeln!(out, "{indent}@export");
    }
}

fn render_fn(f: &FnIface, out: &mut String, indent: &str) {
    render_doc(&f.doc, out, indent);
    render_fp(f.fp, out, indent);
    render_export(f.export, out, indent);
    let _ = writeln!(out, "{indent}{}", f.signature);
}

fn render_fields(fields: &[FieldIface], out: &mut String, indent: &str) {
    let inner = format!("{indent}  ");
    for f in fields {
        render_field(f, out, &inner);
        if !f.parts.is_empty() {
            render_fields(&f.parts, out, &inner);
        }
    }
}

pub(super) fn render_field(f: &FieldIface, out: &mut String, indent: &str) {
    render_doc(&f.doc, out, indent);
    let v = f.vis.as_deref().filter(|v| !v.is_empty()).map_or(String::new(), |v| format!("{v} "));
    let d = f.default.as_ref().map_or(String::new(), |d| format!(" = {d}"));
    let _ = write!(out, "{indent}{v}{}: {}{d}", f.name, f.ty);
    if let Some(o) = f.offset {
        out.push_str("  // ");
        if f.implicit {
            out.push_str("implicit; ");
        }
        if let Some(region) = f.region {
            let _ = write!(out, "{region}, ");
        }
        let _ = write!(out, "offset {o}");
        if let Some(size) = f.size {
            let _ = write!(out, ", size {size}");
        }
        if let (Some(offset), Some(size)) = (f.bulk_offset, f.bulk_size) {
            let _ = write!(out, "; bulk offset {offset}, size {size}");
        }
    } else if f.implicit {
        out.push_str("  // implicit");
    }
    out.push('\n');
}

pub(super) fn render_variant(v: &super::VariantIface, out: &mut String, indent: &str) {
    render_doc(&v.doc, out, indent);
    if v.fields.is_empty() {
        let _ = writeln!(out, "{indent}{}", v.name);
    } else {
        let _ = writeln!(out, "{indent}{}({})", v.name, v.fields.join(", "));
    }
}

fn render_type(t: &TypeIface, keyword: &str, out: &mut String, indent: &str) {
    render_doc(&t.doc, out, indent);
    type_header(t, keyword, out, indent);
    render_fields(&t.fields, out, indent);
    for v in &t.variants {
        render_variant(v, out, &format!("{indent}  "));
    }
}

pub(super) fn render_item(item: &Item, out: &mut String, indent: &str) {
    match item {
        Item::Fn(f) => render_fn(f, out, indent),
        Item::Struct(t) => render_type(t, "struct", out, indent),
        Item::Enum(t) => render_type(t, "enum", out, indent),
        Item::Alias { doc, name, vis, ty } => {
            render_doc(doc, out, indent);
            let v = if vis.is_empty() { String::new() } else { format!("{vis} ") };
            let _ = writeln!(out, "{indent}{v}type {name} = {ty}");
        }
        Item::Const { doc, name, vis, ty, value } => {
            render_doc(doc, out, indent);
            let v = if vis.is_empty() { String::new() } else { format!("{vis} ") };
            match value {
                Some(val) => {
                    let _ = writeln!(out, "{indent}{v}const {name}: {ty} = {val}");
                }
                None => {
                    let _ = writeln!(out, "{indent}{v}const {name}: {ty}");
                }
            }
        }
        Item::Impl { doc, of, generics, ty, fns, consts } => {
            render_doc(doc, out, indent);
            let of = of.as_ref().map_or(String::new(), |t| format!("{t} for "));
            let params = if generics.is_empty() { String::new() } else { format!("[{}]", generics.join(", ")) };
            let _ = writeln!(out, "{indent}impl{params} {of}{ty}");
            for c in consts {
                render_item(c, out, &format!("{indent}  "));
            }
            for f in fns {
                render_fn(f, out, &format!("{indent}  "));
            }
        }
        Item::Flow(f) => {
            render_doc(&f.doc, out, indent);
            render_fp(f.fp, out, indent);
            if let Some(l) = &f.latency {
                let mut terms = Vec::new();
                if let Some(n) = l.samples {
                    terms.push(format!("samples: {n}"));
                }
                if let Some(t) = l.seconds {
                    let t = onsa_syntax::show_float(t, onsa_syntax::FloatWidth::F32);
                    terms.push(format!("seconds: {t}"));
                }
                let _ = writeln!(out, "{indent}@latency({})", terms.join(", "));
            }
            render_export(f.export, out, indent);
            let v = if f.vis.is_empty() { String::new() } else { format!("{} ", f.vis) };
            let _ = writeln!(out, "{indent}{v}flow {}(", f.name);
            for i in &f.inputs {
                render_doc(&i.doc, out, &format!("{indent}  "));
                if let Some(p) = &i.param {
                    let _ = writeln!(out, "{indent}  @param({})", p.shown.join(", "));
                }
                if let Some(kind) = i.host {
                    let _ = writeln!(out, "{indent}  @host({kind})");
                }
                let ty = if i.parens { format!("({})", i.ty) } else { i.ty.clone() };
                let _ = write!(out, "{indent}  {}: {ty} at {},", i.name, i.clock);
                if let Some(event) = i.event {
                    let _ = write!(out, "  // event {event}");
                }
                out.push('\n');
            }
            let _ = writeln!(out, "{indent}) -> {} at {}", f.out, f.out_clock);
            if let Some(note) = &f.boundary_note {
                let _ = writeln!(out, "{indent}  // {note}");
            }
            for knob in f.knobs.iter().flatten() {
                let _ = write!(out, "{indent}  // knob {}: {}", onsa_syntax::quote_str(&knob.id), knob.ty);
                if let Some(values) = &knob.values {
                    let pairs = values.iter().map(|v| format!("{}: {}", v.name, v.id)).collect::<Vec<_>>();
                    let _ = write!(out, ", values: [{}]", pairs.join(", "));
                }
                let _ = writeln!(out, ", {}", knob.param.shown.join(", "));
            }
            for m in &f.members {
                render_item(m, out, &format!("{indent}  "));
            }
        }
    }
}

/// Deterministic text form, module by module in path order.
pub fn render_text(iface: &Interface) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "package {}", iface.package);
    for m in &iface.modules {
        let _ = writeln!(out, "\nmodule {}", if m.path.is_empty() { "(root)" } else { &m.path });
        render_doc(&m.doc, &mut out, "");
        for item in &m.items {
            out.push('\n');
            render_item(item, &mut out, "");
        }
    }
    out
}
