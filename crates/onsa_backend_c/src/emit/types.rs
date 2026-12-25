//! The C definitions of the types of the unit ([`type_def`]).

use super::*;

// ------------------------------------------------------------ types

/// Some 32-bit C ABIs give 64-bit scalars only four-byte alignment in a record (R-617).
fn field_type(cx: &mut Cx, t: CTy) -> String {
    let name = cx.names.name(t);
    if cx.m.layout.as_ref().is_some_and(|l| l.target.ptr == 4)
        && matches!(cx.kind(t), TyKind::Float(FloatKind::F64) | TyKind::Int(IntKind::U64 | IntKind::I64))
    {
        format!("_Alignas(8) {name}")
    } else {
        name
    }
}

impl Cx<'_> {
    // S-1410: pos, input, then v with only the non-unit fields.
    // Only internal types use the backend's member names and explicit alignment.
    pub(crate) fn event_typedef(
        &mut self,
        s: &mut String,
        name: &str,
        inputs: &[(String, CTy)],
        internal: Option<TypeId>,
    ) {
        let _ = write!(s, "typedef struct {name} {{ uint32_t pos; uint32_t input;");
        let mut fields = inputs.iter().enumerate().filter(|(_, (_, ty))| *ty != Types::UNIT).peekable();
        if fields.peek().is_some() {
            let _ = write!(s, " union {{");
            for (i, (field, ty)) in fields {
                let (tn, member) = match internal {
                    Some(id) => (field_type(self, *ty), self.names.member(id, i)),
                    None => (self.names.name(*ty), field.as_str()),
                };
                let _ = write!(s, " {tn} {member};");
            }
            let _ = write!(s, " }} v;");
        }
        let _ = writeln!(s, " }} {name};");
    }
}

/// The definition of a type accepted by the unit check.
pub(super) fn type_def(cx: &mut Cx, entry: &Entry) -> String {
    let mut s = String::new();
    match entry {
        Entry::Synth(ty, name) => match cx.kind(*ty) {
            TyKind::Array(e, n) => {
                let et = field_type(cx, *e);
                let n = (*n).max(1);
                let _ = writeln!(s, "typedef struct {name} {{ {et} a[{n}]; }} {name};");
            }
            TyKind::Tuple(ts) => {
                let _ = write!(s, "typedef struct {name} {{");
                if ts.is_empty() {
                    let _ = write!(s, " uint8_t onsa__empty;");
                }
                for (i, t) in ts.iter().enumerate() {
                    let tn = field_type(cx, *t);
                    let _ = write!(s, " {tn} f{i};");
                }
                let _ = writeln!(s, " }} {name};");
            }
            TyKind::Span(e) => {
                let et = cx.names.name(*e);
                let tag = cx.names.tag(*e);
                let _ = writeln!(s, "ONSA__DEFINE_SPAN({tag}, {et})");
                match cx.kind(*e) {
                    TyKind::Float(FloatKind::F32) => {
                        let _ = writeln!(s, "ONSA__DEFINE_SPAN_ADD_F32({tag})");
                    }
                    TyKind::Float(FloatKind::F64) => {
                        let _ = writeln!(s, "ONSA__DEFINE_SPAN_ADD_F64({tag})");
                    }
                    TyKind::Int(k) => {
                        let _ = writeln!(s, "ONSA__DEFINE_SPAN_ADD_INT({tag}, {})", int_tag(*k));
                    }
                    _ => {}
                }
            }
            // `typedef R (*name)(params);`, the parameters as a function has them.
            TyKind::FnPtr(sig) => {
                // Its types are declared first: they are defined after it (`Names::registered`).
                let types = sig.params.iter().map(|p| p.1).chain([sig.ret]);
                s.extend(types.filter_map(|t| forward(cx, t)).map(|d| d + "\n"));
                let _ = writeln!(s, "typedef {};", fn_ptr_c(cx, sig, false, name));
            }
            // The pair (§5.3): the function as `void (*)(void)`, which a call
            // converts back to its type (C11 6.3.2.3 8, `FnEmitter::call_text`), and its
            // environment, `NULL` of none.
            TyKind::Closure(_) => {
                let _ = writeln!(s, "typedef struct {name} {{ void (*f)(void); const void* env; }} {name};");
            }
            TyKind::Buf(_) => onsa_diag::internal::bug(None, "Buf after C unit check"),
            _ => {}
        },
        Entry::Def(id) => {
            let name = cx.names.defs[id].clone();
            let m = cx.m;
            match &m.ty(*id).kind {
                // The struct of the header of an exported flow is its typedef alone.
                _ if cx.names.header_types.contains_key(id) => s = def_head(cx, *id) + "\n",
                TypeDefKind::Struct { fields } => {
                    let tag = cx.names.tags.get(id).cloned().unwrap_or_else(|| name.clone());
                    let _ = write!(s, "struct {tag} {{");
                    if fields.is_empty() {
                        let _ = write!(s, " uint8_t onsa__empty;");
                    }
                    for (i, (_, fty)) in fields.iter().enumerate() {
                        let tn = if cx.names.param_marks.get(id) == Some(&i) {
                            "uint8_t".into()
                        } else {
                            field_type(cx, *fty)
                        };
                        let _ = write!(s, " {tn} {};", cx.names.member(*id, i));
                    }
                    let _ = writeln!(s, " }};");
                    let _ = writeln!(s, "{}", def_head(cx, *id));
                }
                TypeDefKind::Event { inputs } => {
                    cx.event_typedef(&mut s, &name, inputs, Some(*id));
                }
                TypeDefKind::Enum { variants } => {
                    let tag_ty = cx.tag_c(*id);
                    let _ = write!(s, "typedef struct {name} {{ {tag_ty} tag;");
                    if variants.iter().any(|(_, ts)| !ts.is_empty()) {
                        let _ = write!(s, " union {{");
                        for (i, (_, ts)) in variants.iter().enumerate() {
                            if ts.is_empty() {
                                continue;
                            }
                            let _ = write!(s, " struct {{");
                            for (i, t) in ts.iter().enumerate() {
                                let tn = field_type(cx, *t);
                                let _ = write!(s, " {tn} f{i};");
                            }
                            let _ = write!(s, " }} {};", cx.names.member(*id, i));
                        }
                        let _ = write!(s, " }} u;");
                    }
                    let _ = writeln!(s, " }} {name};");
                }
                TypeDefKind::Opaque => onsa_diag::internal::bug(None, "opaque type after C unit check"),
            }
        }
    }
    s
}

/// The declaration of the C type `t` before its definition, as [`type_def`]
/// names it; `None` of a scalar, `()` and a function type (defined before).
fn forward(cx: &mut Cx, t: CTy) -> Option<String> {
    Some(match cx.kind(t) {
        TyKind::Struct(id) | TyKind::Enum(id) => def_head(cx, *id),
        TyKind::Array(..) | TyKind::Tuple(_) | TyKind::Span(_) | TyKind::Buf(_) => {
            let name = cx.names.name(t);
            format!("typedef struct {name} {name};")
        }
        _ => return None,
    })
}

/// `typedef <C type> <name>;` of the struct or the enum `id`: the struct of
/// its tag, or the type in the header (config, params or events).
fn def_head(cx: &mut Cx, id: TypeId) -> String {
    let name = cx.names.def(id);
    match cx.names.header_types.get(&id) {
        Some(hdr) => format!("typedef {hdr} {name};"),
        None => format!("typedef struct {} {name};", cx.names.tags.get(&id).unwrap_or(&name)),
    }
}

/// `R (*name)(params)` of a function of the signature `sig`, its result
/// through `out` (`sret`) first, and of `env` a last `const void*` (a
/// function of a closure, [`env_def`]); `name` empty, the type alone.
pub(super) fn fn_ptr_c(cx: &mut Cx, sig: &FnSig, env: bool, name: &str) -> String {
    let sret = cx.m.tys.sret(sig.ret);
    let ret = result_c(cx, sig.ret, sret);
    let out = sret.then(|| format!("{}*", cx.names.name(sig.ret)));
    let ps = sig.params.iter().map(|&(m, t)| param_c(cx, cx.m.passes(m, t), t).0);
    let ps: Vec<String> = out.into_iter().chain(ps).chain(env.then(|| "const void*".to_string())).collect();
    let plist = if ps.is_empty() { "void".to_string() } else { ps.join(", ") };
    format!("{ret} (*{name})({plist})")
}

/// The struct of the environment of `f`, a function of a closure (`env >
/// 0`): a field `ci` of each capture, as the parameter takes it
/// ([`param_c`]); a `Closure` fills one in the frame of its function, and
/// `f` reads it at its head (`FnEmitter::emit`).
pub(super) fn env_def(cx: &mut Cx, f: FnId) -> String {
    let caps = env_split(cx.m.fn_(f)).1;
    let fields: String =
        caps.iter().enumerate().map(|(i, p)| format!(" {} c{i};", param_c(cx, p.mode, p.ty).0)).collect();
    format!("struct {} {{{fields} }};\n", env_tag(f))
}

/// [`FnDef::env_split`] of a function the verifier passed (V-32).
pub(super) fn env_split(def: &FnDef) -> (&[onsa_core::Param], &[onsa_core::Param]) {
    def.env_split()
        .unwrap_or_else(|| onsa_diag::internal::bug(Some(def.span), "an environment of more than its parameters"))
}

/// The tag of the struct of the environment of `f` ([`env_def`]), of its
/// number: no type of the unit has it (theirs are qualified names, with
/// `__`, and `onsa__` and the tag of a form).
pub(super) fn env_tag(f: FnId) -> String {
    format!("onsa__env{}", f.0)
}

/// Variants initialized separately (`FnEmitter::apart`), including:
/// - Nonempty variants smaller than the union when at least two variants
///   carry data. Reading another variant can trigger gcc's
///   `-Wmaybe-uninitialized` at -O0 (R-550).
/// - Empty variants when the union holds an aggregate. Even a tag-only
///   compound literal reserves the whole union on the stack at -O0 (R-655).
pub(super) fn short_variants(m: &Module) -> HashSet<(TypeId, u32)> {
    let mut short = HashSet::new();
    for (i, t) in m.types.iter().enumerate() {
        let TypeDefKind::Enum { variants } = &t.kind else { continue };
        let id = TypeId(i as u32);
        if variants.iter().any(|(_, ts)| ts.iter().any(|&t| m.tys.is_aggregate(t))) {
            short.extend((0..).zip(variants).filter(|(_, (_, ts))| ts.is_empty()).map(|(k, _)| (id, k)));
        }
        if variants.iter().filter(|(_, ts)| !ts.is_empty()).count() < 2 {
            continue;
        }
        let ext: Vec<(u32, u32)> = variants.iter().map(|(_, ts)| onsa_core::target::record_extent(m, ts)).collect();
        let (size, align) = ext.iter().fold((0, 1), |(s, a), &(es, ea)| (s.max(es), a.max(ea)));
        let union = size.div_ceil(align).saturating_mul(align);
        short.extend(
            (0..)
                .zip(variants)
                .filter(|(k, (_, ts))| !ts.is_empty() && ext[*k as usize].0 < union)
                .map(|(k, _)| (id, k)),
        );
    }
    short
}
