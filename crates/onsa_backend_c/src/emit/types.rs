//! The C definitions of the types of the unit ([`type_def`]).

use super::*;

// ------------------------------------------------------------ types

pub(super) fn type_def(cx: &mut Cx, entry: &Entry) -> R<String> {
    let mut s = String::new();
    match entry {
        Entry::Synth(ty, name) => match cx.kind(*ty) {
            TyKind::Array(e, n) => {
                let et = cx.names.name(*e);
                let n = (*n).max(1);
                let _ = writeln!(s, "typedef struct {name} {{ {et} a[{n}]; }} {name};");
            }
            TyKind::Tuple(ts) => {
                let _ = write!(s, "typedef struct {name} {{");
                if ts.is_empty() {
                    let _ = write!(s, " uint8_t onsa_empty;");
                }
                for (i, t) in ts.iter().enumerate() {
                    let tn = cx.names.name(*t);
                    let _ = write!(s, " {tn} f{i};");
                }
                let _ = writeln!(s, " }} {name};");
            }
            TyKind::Span(e) => {
                let et = cx.names.name(*e);
                let tag = cx.names.tag(*e);
                let _ = writeln!(s, "ONSA_DEFINE_SPAN({tag}, {et})");
                match cx.kind(*e) {
                    TyKind::Float(FloatKind::F32) => {
                        let _ = writeln!(s, "ONSA_DEFINE_SPAN_ADD_F32({tag})");
                    }
                    TyKind::Float(FloatKind::F64) => {
                        let _ = writeln!(s, "ONSA_DEFINE_SPAN_ADD_F64({tag})");
                    }
                    TyKind::Int(k) => {
                        let _ = writeln!(s, "ONSA_DEFINE_SPAN_ADD_INT({tag}, {})", int_tag(*k));
                    }
                    _ => {}
                }
            }
            TyKind::FnPtr(_) | TyKind::Closure(_) => return Err(unsupported(no_span(), Feature::FnValues, &[])),
            TyKind::Buf(_) => return Err(unsupported(no_span(), Feature::Buf, &[])),
            _ => {}
        },
        Entry::Def(id) => {
            let name = cx.names.defs[id].clone();
            let m = cx.m;
            match &m.ty(*id).kind {
                TypeDefKind::Struct { fields } => {
                    if let Some(hdr) = cx.header_params.get(id).cloned() {
                        let _ = writeln!(s, "typedef {hdr} {name};");
                        return Ok(s);
                    }
                    let tag = cx.names.tags.get(id).cloned().unwrap_or_else(|| name.clone());
                    if let Some(b) = cx.bulk.get(id).cloned() {
                        let _ = write!(s, "typedef struct {} {{", b.struct_name);
                        for (i, (fname, fty)) in fields.iter().enumerate() {
                            if b.fields.contains(&(i as u32)) {
                                let tn = cx.names.name(*fty);
                                let _ = write!(s, " {tn} {};", ident(fname));
                            }
                        }
                        let _ = writeln!(s, " }} {};", b.struct_name);
                        let _ = write!(s, "struct {tag} {{ void* bulk;");
                        for (i, (fname, fty)) in fields.iter().enumerate() {
                            if !b.fields.contains(&(i as u32)) {
                                let tn = cx.names.name(*fty);
                                let _ = write!(s, " {tn} {};", ident(fname));
                            }
                        }
                        let _ = writeln!(s, " }};");
                    } else {
                        let _ = write!(s, "struct {tag} {{");
                        if fields.is_empty() {
                            let _ = write!(s, " uint8_t onsa_empty;");
                        }
                        for (fname, fty) in fields {
                            let tn = cx.names.name(*fty);
                            let _ = write!(s, " {tn} {};", ident(fname));
                        }
                        let _ = writeln!(s, " }};");
                    }
                    let _ = writeln!(s, "typedef struct {tag} {name};");
                }
                TypeDefKind::Enum { variants } => {
                    let tag_ty = cx.tag_c(*id);
                    let _ = write!(s, "typedef struct {name} {{ {tag_ty} tag;");
                    if variants.iter().any(|(_, ts)| !ts.is_empty()) {
                        let _ = write!(s, " union {{");
                        for (vname, ts) in variants {
                            if ts.is_empty() {
                                continue;
                            }
                            let _ = write!(s, " struct {{");
                            for (i, t) in ts.iter().enumerate() {
                                let tn = cx.names.name(*t);
                                let _ = write!(s, " {tn} f{i};");
                            }
                            let _ = write!(s, " }} v_{};", ident(vname));
                        }
                        let _ = write!(s, " }} u;");
                    }
                    let _ = writeln!(s, " }} {name};");
                }
                TypeDefKind::Opaque => {
                    return Err(unsupported(no_span(), Feature::OpaqueType, &[&cx.m.ty(*id).name]));
                }
            }
        }
    }
    Ok(s)
}

/// The variants whose payload covers less than the union `u` of their
/// enum, of an enum with two payloads or more (R-550): a literal of one
/// leaves bytes of `u` that gcc's `-O0` warns of when another variant is
/// read (`-Wmaybe-uninitialized`), so it is built by its tag first
/// (`FnEmitter::apart`). A variant of no payload is not one: its
/// initializer names the tag only already.
pub(super) fn short_variants(m: &Module) -> HashSet<(TypeId, u32)> {
    let mut short = HashSet::new();
    for (i, t) in m.types.iter().enumerate() {
        let TypeDefKind::Enum { variants } = &t.kind else { continue };
        if variants.iter().filter(|(_, ts)| !ts.is_empty()).count() < 2 {
            continue;
        }
        let ext: Vec<(u32, u32)> = variants.iter().map(|(_, ts)| onsa_core::record_extent(m, ts)).collect();
        let (size, align) = ext.iter().fold((0, 1), |(s, a), &(es, ea)| (s.max(es), a.max(ea)));
        let union = size.div_ceil(align) * align;
        let id = TypeId(i as u32);
        short.extend(
            (0..)
                .zip(variants)
                .filter(|(k, (_, ts))| !ts.is_empty() && ext[*k as usize].0 < union)
                .map(|(k, _)| (id, k)),
        );
    }
    short
}
