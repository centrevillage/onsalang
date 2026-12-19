//! `onsa interface` (T3-11; spec §18.2): the signatures of a package, of the
//! items and members of `pub` and of no word (not `priv`, S-660), each type's kind (§4.6) and size (§12.1), `@latency`, `@param` and `@host` metadata (§11.6–7) and
//! the generated API of every flow in the form of §11.6. The data lives in
//! [`Interface`]; `render_text` / `render_json` print it, so the LSP and the
//! web API can reuse it.
//!
//! JSON shape (stable; `--json`): the document of every `--json` (§18.1,
//! `onsa_diag::to_json_document`), so `diagnostics` is there, empty:
//!
//! ```json
//! { "diagnostics": [],
//!   "package": "voice",
//!   "modules": [ { "path": "dsp.voice", "items": [
//!     { "kind": "fn", "name": "wrap01", "vis": "pub", "rt": true,
//!       "params": [ { "mode": "borrow", "name": "x", "ty": "F32" } ],
//!       "ret": "F32", "effects": [], "signature": "pub rt fn wrap01(x: F32) -> F32" },
//!     { "kind": "struct", "name": "Poly", "vis": "pub", "value_kind": "Affine",
//!       "size": 1234, "align": 8, "generics": [],
//!       "fields": [ { "name": "voices", "vis": "", "ty": "[voice.State; 8]", "offset": 0 },
//!                   { "name": "gain", "vis": "", "ty": "F32", "offset": 1024, "default": "0.5" } ] },
//!     { "kind": "enum", "name": "Shape", ..., "variants": [ { "name": "Circle", "fields": ["F32"] } ] },
//!     { "kind": "const", "name": "MAX_VOICES", "ty": "U32", "value": "8" },
//!     { "kind": "alias", "name": "Samples", "ty": "Buf[F32]" },
//!     { "kind": "impl", "ty": "Poly", "fns": [ ...fn items... ], "consts": [ ...const items... ] },
//!     { "kind": "flow", "name": "voice", "vis": "pub",
//!       "inputs": [ { "name": "f0", "clock": "block", "ty": "F32",
//!                     "param": { "min": 20.0, "max": 2000.0, "default": 110.0, "unit": "Hz", "scale": "log" } } ],
//!       "out": "F32", "members": [
//!         { "kind": "struct", "name": "voice.State", ..., "fields": [
//!           { "name": "a", "ty": "vdelay[F32, 8]", "offset": null, "parts": [
//!             { "name": "a.buf", "ty": "[F32; 9]", "offset": 0, "size": 36, "align": 4 },
//!             { "name": "a.w", "ty": "U32", "offset": 36, "size": 4, "align": 4 } ] },
//!           { "name": "_poisoned", "ty": "Bool", "offset": 40, "size": 1, "align": 1, "implicit": true },
//!           ... ] }, ... ] }
//!   ] } ] }
//! ```
//!
//! Sizes are absent for generic, pointer-dependent and unavailable layouts (§12.1).

use std::collections::HashMap;
use std::fmt::Write as _;

use onsa_core::target::{FieldLayout, NamedLayout, Target};
use onsa_diag::{SourceMap, Span};
use onsa_sema::def::{
    DefKind, Fields, FlowDef, FlowInput, FlowTy, GenericKind, InputMeta, ParamKey, ParamKind, ParamNumber,
};
use onsa_sema::flow::{Field, FieldOf, FieldTy, FlowInfo, Part, PlanKind};
use onsa_sema::flow_names::{Delay, PAR};
use onsa_sema::ty::{BOOL_NAME, FloatKind, IntKind};
use onsa_sema::{Analysis, DefId, Entity, ModId, Ty, TyId};
use onsa_syntax::ast::{Mode, Vis};
use onsa_syntax::cst::{NodeId, NodeKind};
use serde::Serialize;

use crate::{Analyzed, Checked};

#[derive(Debug, Clone, Serialize)]
pub struct Interface {
    pub package: String,
    pub modules: Vec<ModuleIface>,
}

impl Interface {
    /// Keep the module `path` only: the interface of a file passed inside
    /// the package is the declarations of its module (§15.1).
    pub fn narrow(&mut self, path: &str) {
        self.modules.retain(|m| m.path == path);
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ModuleIface {
    pub path: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub doc: Vec<String>,
    pub items: Vec<Item>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Item {
    Fn(FnIface),
    Struct(TypeIface),
    Enum(TypeIface),
    Alias {
        #[serde(skip_serializing_if = "Vec::is_empty")]
        doc: Vec<String>,
        name: String,
        vis: String,
        ty: String,
    },
    Const {
        #[serde(skip_serializing_if = "Vec::is_empty")]
        doc: Vec<String>,
        name: String,
        vis: String,
        ty: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        value: Option<String>,
    },
    Impl {
        #[serde(skip_serializing_if = "Vec::is_empty")]
        doc: Vec<String>,
        /// The trait of `impl Tr for Ty`.
        #[serde(rename = "trait", skip_serializing_if = "Option::is_none")]
        of: Option<String>,
        /// The parameters of the `impl`, which its methods see (§18.2).
        generics: Vec<String>,
        ty: String,
        fns: Vec<FnIface>,
        consts: Vec<Item>,
    },
    Flow(FlowIface),
}

#[derive(Debug, Clone, Serialize)]
pub struct FnIface {
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub doc: Vec<String>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub export: bool,
    pub name: String,
    pub vis: String,
    pub rt: bool,
    pub generics: Vec<String>,
    pub params: Vec<ParamIface>,
    pub ret: String,
    pub effects: Vec<String>,
    /// The whole signature as source (`pub rt fn norm(self) -> F32`).
    pub signature: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct ParamIface {
    pub mode: String,
    pub name: String,
    pub ty: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct NoSize {
    pub code: &'static str,
    pub span: onsa_diag::JsonSpan<'static>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SizeDependsOn {
    Pointer,
    Bulk,
}

#[derive(Debug, Clone, Serialize)]
pub struct TypeIface {
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub doc: Vec<String>,
    pub name: String,
    pub vis: String,
    pub generics: Vec<String>,
    /// Copy / Shared / Affine (§4.6); absent when generic.
    pub value_kind: Option<String>,
    pub size: Option<u32>,
    pub align: Option<u32>,
    /// Bytes of the bulk region of a flow `State` (§12.4); only for `State`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bulk_size: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bulk_align: Option<u32>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub size_depends_on: Vec<SizeDependsOn>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub no_size: Option<NoSize>,
    pub derives: Vec<String>,
    pub fields: Vec<FieldIface>,
    pub variants: Vec<VariantIface>,
    /// `State` / `Config` / `Params` / `Out` of a flow: by its name in the JSON.
    #[serde(skip_serializing_if = "Option::is_none", serialize_with = "flow_ty_name")]
    pub flow_ty: Option<FlowTy>,
}

fn flow_ty_name<S: serde::Serializer>(t: &Option<FlowTy>, s: S) -> Result<S::Ok, S::Error> {
    t.map(FlowTy::name).serialize(s)
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct FieldIface {
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub doc: Vec<String>,
    pub name: String,
    /// `priv` or empty for a declared field, absent for state.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub vis: Option<String>,
    pub ty: String,
    pub offset: Option<u32>,
    // S-1382: state placement and marks, omitting the default region.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub size: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub align: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub region: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bulk_offset: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bulk_size: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bulk_align: Option<u32>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub implicit: bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub parts: Vec<FieldIface>,
    /// The evaluated default (§4.4), omitted for every generic struct
    /// because its defaults belong to individual instances (S-920).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub default: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct VariantIface {
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub doc: Vec<String>,
    pub name: String,
    pub fields: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct LatencyIface {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub samples: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub seconds: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct FlowIface {
    // SPEC-GAP(S-1415): an object containing only the written terms.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub latency: Option<LatencyIface>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub doc: Vec<String>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub export: bool,
    pub name: String,
    pub vis: String,
    pub inputs: Vec<FlowInputIface>,
    pub out: String,
    /// The clock after `->` (§11.6, §11.9), written as that of an input.
    pub out_clock: String,
    /// Why the boundary items are absent (§11.9, S-1215).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub boundary_note: Option<String>,
    pub members: Vec<Item>,
}

#[derive(Debug, Clone, Serialize)]
pub struct FlowInputIface {
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub doc: Vec<String>,
    /// Number among the event inputs of this flow (§14.2).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub event: Option<u32>,
    pub name: String,
    /// The clock after the type (§11.3).
    pub clock: String,
    pub ty: String,
    /// The type is a function type, written in parentheses before `at` in
    /// the text form (S-367).
    #[serde(skip)]
    pub parens: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub param: Option<ParamIfaceMeta>,
    // SPEC-GAP(S-1415): the name of the kind as written.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub host: Option<&'static str>,
}

/// The metadata of `@param`, its values evaluated, in the form of the
/// input's type (S-1120).
#[derive(Debug, Clone, Serialize)]
pub struct ParamIfaceMeta {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub min: Option<ParamNumberIface>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max: Option<ParamNumberIface>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub default: Option<ParamNumberIface>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub step: Option<ParamNumberIface>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unit: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub scale: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub label: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,
    /// The keys written with their values as the text form shows them, in
    /// the order of the list of §11.7.
    #[serde(skip)]
    pub shown: Vec<String>,
}

/// A number of `@param` in the JSON: a number of the kind of the input's
/// type, or a boolean.
#[derive(Debug, Clone, Copy, Serialize)]
#[serde(untagged)]
pub enum ParamNumberIface {
    Float(f64),
    Int(i64),
    Bool(bool),
}

/// Whether an item or a member of `v` is shown: `pub` and no word, not
/// `priv` (§18.2, S-660).
fn shown(v: Vis) -> bool {
    v != Vis::Priv
}

fn vis_str(v: Vis) -> &'static str {
    match v {
        Vis::Default => "",
        Vis::Priv => "priv",
        Vis::Pub => "pub",
    }
}

fn mode_str(m: Mode) -> &'static str {
    match m {
        Mode::Borrow => "borrow",
        Mode::Inout => "inout",
        Mode::Move => "move",
    }
}

fn mode_prefix(m: Mode) -> &'static str {
    match m {
        Mode::Borrow => "",
        Mode::Inout => "inout ",
        Mode::Move => "move ",
    }
}

struct Builder<'a> {
    module: ModId,
    tree: &'a onsa_syntax::Tree,
    text: &'a str,
    a: &'a Analysis,
    values: Option<&'a onsa_core::Module>,
    sources: &'a SourceMap,
    target_selected: bool,
    layouts: &'a HashMap<DefId, Result<NamedLayout, onsa_diag::Diagnostic>>,
}

impl Builder<'_> {
    /// Keep each line as written, including the `///` or `//!` (§2.1).
    fn doc(&self, node: NodeId) -> Vec<String> {
        let cst = &self.tree.cst;
        onsa_syntax::doc_comments(cst, node)
            .into_iter()
            .map(|t| cst.token(t).span.text_in(self.text).to_owned())
            .collect()
    }

    fn item_doc(&self, def: &onsa_sema::Def) -> Vec<String> {
        // Generated members share the flow's span but have no source item.
        def.item.map_or_else(Vec::new, |id| self.doc(self.tree.map.items[id.index()]))
    }

    fn element_doc(&self, span: Span, kind: NodeKind) -> Vec<String> {
        let node = self.tree.cst.covering_node_of(span, kind).unwrap_or_else(|| {
            onsa_diag::internal::bug(Some(span), format!("missing {} in the interface source", kind.name()))
        });
        self.doc(node)
    }

    fn ty(&self, t: onsa_sema::TyId, generics: &[onsa_sema::def::GenericDef]) -> String {
        self.a.types.display(t, &|d| self.display_name(d), &Analysis::param_names(generics))
    }

    /// Keep the flow in a generated name (`voice.State`, §11.6) after any module path.
    fn display_name(&self, d: DefId) -> String {
        let def = self.a.def(d);
        let name = self.a.shown_name(d);
        // SPEC-GAP(S-1418): qualify every nonlocal name except the prelude, even after a use (§18.2).
        if def.module == self.module || self.a.prelude.get(&def.name) == Some(&Entity::Def(d)) {
            return name;
        }
        let mut path = self.a.modules.abs_path(self.module, def.module);
        path.push(name);
        path.join(".")
    }

    fn generics(&self, gs: &[onsa_sema::def::GenericDef]) -> Vec<String> {
        gs.iter()
            .map(|g| match &g.kind {
                GenericKind::Type { bounds, dup, escape, .. } => {
                    let mut s = g.name.clone();
                    let mut bs: Vec<String> = bounds.iter().map(|b| b.name().to_string()).collect();
                    if !*dup {
                        bs.push("?Dup".into());
                    }
                    if !*escape {
                        bs.push("?Escape".into());
                    }
                    if !bs.is_empty() {
                        s.push_str(": ");
                        s.push_str(&bs.join(" + "));
                    }
                    s
                }
                GenericKind::Const(t) => format!("const {}: {}", g.name, self.ty(*t, gs)),
                GenericKind::Effect => g.name.clone(),
            })
            .collect()
    }

    /// The type parameters of the `impl` that owns `d`, none of another
    /// item: what the type of a constant of it names (R-375), and the first
    /// ones of a method's (sig.rs), which the heading of the `impl` shows
    /// (R-382).
    fn owner_generics(&self, d: DefId) -> &[onsa_sema::def::GenericDef] {
        match self.a.def(d).owner {
            Some(o) if matches!(self.a.def(o).kind, DefKind::Impl(_)) => self.a.def(o).generics(),
            _ => &[],
        }
    }

    fn fn_item(&self, d: DefId, display: &str) -> FnIface {
        let def = self.a.def(d);
        let f = def.as_fn().expect("fn def");
        let generics = &f.generics;
        let of_impl = self.owner_generics(d).len();
        let mut params: Vec<ParamIface> = Vec::new();
        if let Some(m) = f.self_mode {
            params.push(ParamIface { mode: mode_str(m).into(), name: "self".into(), ty: "Self".into() });
        }
        params.extend(f.params.iter().map(|p| ParamIface {
            mode: mode_str(p.mode).into(),
            name: p.name.clone(),
            ty: self.ty(p.ty, generics),
        }));
        let ret = self.ty(f.ret, generics);
        let effects = f.effects.names(&|d| self.display_name(d), &|v| {
            generics.get(v as usize).map(|g| g.name.clone()).unwrap_or_default()
        });
        let own_generics = self.generics(&generics[of_impl.min(generics.len())..]);
        // A member of a trait's `impl` has no word (§15.1).
        let of_trait = def.owner.and_then(|o| self.a.def(o).as_impl()).is_some_and(|i| i.of.is_some());
        let vis = if of_trait { Vis::Default } else { def.vis };
        let mut sig = String::new();
        if vis == Vis::Pub {
            sig.push_str(vis_str(vis));
            sig.push(' ');
        }
        if f.target {
            sig.push_str("target ");
        }
        if f.rt {
            sig.push_str("rt ");
        }
        let _ = write!(sig, "fn {display}");
        if !own_generics.is_empty() {
            let _ = write!(sig, "[{}]", own_generics.join(", "));
        }
        let ps: Vec<String> = f
            .self_mode
            .map(|m| format!("{}self", mode_prefix(m)))
            .into_iter()
            .chain(f.params.iter().map(|p| format!("{}{}: {}", mode_prefix(p.mode), p.name, self.ty(p.ty, generics))))
            .collect();
        let _ = write!(sig, "({})", ps.join(", "));
        if self.a.types.parens_before_uses(f.ret, !effects.is_empty()) {
            let _ = write!(sig, " -> ({ret})");
        } else if ret != "()" {
            let _ = write!(sig, " -> {ret}");
        }
        if !effects.is_empty() {
            let _ = write!(sig, " uses {{{}}}", effects.join(", "));
        }
        FnIface {
            doc: self.item_doc(def),
            export: def.export.is_some(),
            name: display.to_string(),
            vis: vis_str(vis).into(),
            rt: f.rt,
            generics: own_generics,
            params,
            ret,
            effects,
            signature: sig,
        }
    }

    fn type_item(&self, d: DefId, display: &str) -> Item {
        let def = self.a.def(d);
        let generics = def.generics().to_vec();
        let kind = generics.is_empty().then(|| onsa_sema::kind::kind_of_named(self.a, d, &[])).flatten();
        // S-1380: only a successful, width-independent layout has
        // numbers without a target. Generic declarations have no result.
        let (layout, size_depends_on, no_size) = match self.layouts.get(&d) {
            None => (None, vec![], None),
            Some(Ok(l)) if !self.target_selected => {
                let mut conditions = Vec::new();
                if l.pointer {
                    conditions.push(SizeDependsOn::Pointer);
                }
                if l.depends_on_bulk {
                    conditions.push(SizeDependsOn::Bulk);
                }
                ((!l.pointer).then_some(l), conditions, None)
            }
            Some(Ok(l)) => (Some(l), vec![], None),
            Some(Err(d)) => {
                let span = onsa_diag::json_span(self.sources, d.span).into_owned();
                (None, vec![], Some(NoSize { code: d.code.as_str(), span }))
            }
        };
        let mut iface = TypeIface {
            doc: self.item_doc(def),
            name: display.to_string(),
            vis: vis_str(def.vis).into(),
            generics: self.generics(&generics),
            value_kind: kind.map(|k| k.name().to_string()),
            size: layout.map(|l| l.size),
            align: layout.map(|l| l.align),
            bulk_size: None,
            bulk_align: None,
            size_depends_on,
            no_size,
            derives: Vec::new(),
            fields: Vec::new(),
            variants: Vec::new(),
            flow_ty: None,
        };
        match &def.kind {
            DefKind::Struct(s) => {
                iface.derives = s.derives.iter().flatten().map(|x| format!("{x:?}")).collect();
                iface.flow_ty = s.flow_ty;
                match &s.fields {
                    Fields::Named(fs) => {
                        for (i, f) in fs.iter().enumerate() {
                            let offset = layout.map(|l| l.offsets[i]);
                            // The word written: `priv` alone (§15.1, S-660).
                            let vis = if f.vis == Vis::Priv { vis_str(Vis::Priv) } else { "" };
                            iface.fields.push(FieldIface {
                                doc: if s.flow_ty.is_none() {
                                    self.element_doc(f.span, NodeKind::Field)
                                } else {
                                    vec![]
                                },
                                name: f.name.clone(),
                                vis: Some(vis.into()),
                                ty: self.ty(f.ty, &generics),
                                offset,
                                default: f.default.and_then(|d| self.const_text(d)),
                                ..Default::default()
                            });
                        }
                    }
                    Fields::Opaque => {}
                }
                if let Some(l) = layout
                    && let Some(fields) = &l.state
                {
                    iface.bulk_size = Some(l.bulk_size);
                    iface.bulk_align = Some(l.bulk_align);
                    let info = self
                        .a
                        .plan(onsa_sema::FlowId::decl(def.owner.expect("owner of State")))
                        .expect("plan of State");
                    let (pointer, placed) = fields.split_at(usize::from(l.bulk_size > 0));
                    iface.fields = self.state_fields(info, &info.fields, Some(placed));
                    if let Some(p) = pointer.first() {
                        iface.fields.insert(0, self.state_field(info, &p.name, None, Some(p)));
                    }
                }
                Item::Struct(iface)
            }
            DefKind::Enum(e) => {
                iface.derives = e.derives.iter().flatten().map(|x| format!("{x:?}")).collect();
                iface.variants = e
                    .variants
                    .iter()
                    .map(|v| VariantIface {
                        doc: self.element_doc(v.span, NodeKind::Variant),
                        name: v.name.clone(),
                        fields: v.fields.iter().map(|&t| self.ty(t, &generics)).collect(),
                    })
                    .collect();
                Item::Enum(iface)
            }
            _ => unreachable!("type_item on a non-type"),
        }
    }

    /// §11.6. The plan keeps each node's fields together, its own first.
    /// A delay with a ring has no own field, so give it a heading at its first part.
    fn state_fields(&self, info: &FlowInfo, fields: &[Field], placed: Option<&[FieldLayout]>) -> Vec<FieldIface> {
        let mut out = Vec::new();
        for (i, f) in fields.iter().enumerate() {
            let mut field = self.state_field(info, &f.name, Some(f.of), placed.map(|p| &p[i]));
            if let FieldOf::Node(id, part) = f.of {
                let node = info.node(id);
                if part != Part::Own {
                    if node.field == Some(i as u32) {
                        let (delay, ty, n) = match node.kind {
                            PlanKind::Delay { ty, n, .. } => (Delay::Fixed, ty, n),
                            PlanKind::Vdelay { ty, max, .. } => (Delay::Variable, ty, max),
                            _ => unreachable!("node without an own field"),
                        };
                        out.push(FieldIface {
                            name: node.field_name().into(),
                            ty: format!("{}[{}, {n}]", delay.name(), self.ty(ty, &[])),
                            ..Default::default()
                        });
                    }
                    out.last_mut().expect("node heading").parts.push(field);
                    continue;
                }
                if let PlanKind::Par { fields, .. } = &node.kind {
                    // S-1382: one replica, without positions relative to it.
                    field.parts = self.state_fields(info, fields, None);
                }
            }
            out.push(field);
        }
        out
    }

    /// §11.6. Only the pointer added at placement has no field in the plan.
    fn state_field(
        &self,
        info: &FlowInfo,
        name: &str,
        of: Option<FieldOf>,
        placed: Option<&FieldLayout>,
    ) -> FieldIface {
        let ty = match of.map(|o| info.field_ty(self.a, o).expect("lowered state field")) {
            None => "pointer".into(),
            Some(FieldTy::F32) => FloatKind::F32.name().into(),
            Some(FieldTy::U32) => IntKind::U32.name().into(),
            Some(FieldTy::Bool) => BOOL_NAME.into(),
            Some(FieldTy::Value(t)) => {
                let value = self.ty(t, &[]);
                if matches!(of, Some(FieldOf::Node(_, Part::Own))) {
                    format!("{}[{value}]", Delay::Prev.name())
                } else {
                    value
                }
            }
            Some(FieldTy::Array(n, part, ty)) => {
                let elem = self.ty(ty, &[]);
                let len = match placed {
                    Some(f) => f.array_len.expect("placed array"),
                    None => onsa_core::lower::flow::replica_array_len(n, part),
                };
                format!("[{elem}; {len}]")
            }
            Some(FieldTy::State(d)) => format!("{}.{}", self.display_name(d.flow), FlowTy::State.name()),
            // S-1382: use the same replica type for a plain par holding only hoists (§11.5).
            Some(FieldTy::Replicas(_, _, count)) => format!("[{PAR}~; {count}]"),
        };
        FieldIface {
            name: name.into(),
            ty,
            offset: placed.map(|f| f.offset),
            size: placed.map(|f| f.size),
            align: placed.map(|f| f.align),
            region: placed.filter(|f| f.bulk).map(|_| "bulk"),
            bulk_offset: placed.and_then(|f| f.peer).map(|p| p.0),
            bulk_size: placed.and_then(|f| f.peer).map(|p| p.1),
            bulk_align: placed.and_then(|f| f.peer).map(|p| p.2),
            implicit: !matches!(of, Some(FieldOf::Let(_) | FieldOf::Node(..))),
            ..Default::default()
        }
    }

    fn const_item(&self, d: DefId, display: &str) -> Item {
        let def = self.a.def(d);
        let DefKind::Const(c) = &def.kind else { unreachable!() };
        let value = self.const_text(d);
        let ty = self.ty(c.ty, self.owner_generics(d));
        Item::Const { doc: self.item_doc(def), name: display.to_string(), vis: vis_str(def.vis).into(), ty, value }
    }

    fn const_text(&self, d: DefId) -> Option<String> {
        let m = self.values?;
        let v = m.const_value(*m.const_ids.get(&d)?)?;
        use onsa_core::Lit;
        use onsa_syntax::{FloatWidth, show_float};
        let name = |d| self.a.modules.lang.of(d).is_none().then(|| self.display_name(d));
        onsa_core::dump::interface_value(m, v, &name, &|d| self.a.modules.lang.fixed_str(d), |l| match l {
            Lit::Int(x) => x.to_string(),
            Lit::F32(x) => show_float(x.into(), FloatWidth::F32),
            Lit::F64(x) => show_float(x, FloatWidth::F64),
            Lit::Bool(x) => x.to_string(),
            Lit::Char(c) => format!("'{}'", c.escape_default()),
            Lit::Unit => "()".into(),
        })
    }

    /// The metadata of the `@param` of `input`: each number in the input's
    /// type ([`onsa_syntax::show_float`]), each text
    /// as a literal ([`onsa_syntax::quote_str`], R-487).
    fn param_meta(&self, input: &FlowInput) -> Option<ParamIfaceMeta> {
        let InputMeta::Param(meta) = input.meta.as_ref()? else { return None };
        let m = self.values.expect("bound parameter roots");
        let ids = onsa_core::params::bind(&input.name, meta, |d| m.const_ids.get(&d).copied().ok_or(d))
            .unwrap_or_else(|d| onsa_diag::internal::bug(Some(self.a.def(d).span), "missing parameter root"));
        let p = onsa_core::params::info(m, &ids);
        let width = match p.kind {
            ParamKind::Float(k) => k.width(),
            ParamKind::Int(_) | ParamKind::Bool => onsa_syntax::FloatWidth::F64,
        };
        let number = |k| {
            p.number(k).map(|n| match n {
                ParamNumber::Float(x) => ParamNumberIface::Float(onsa_syntax::float_shown(x, width)),
                ParamNumber::Int(x) => ParamNumberIface::Int(x as i64),
                ParamNumber::Bool(b) => ParamNumberIface::Bool(b),
            })
        };
        let text = |k| p.text(k).map(str::to_string);
        let numbers = p.numbers.iter().map(|&(k, n)| {
            let shown = match n {
                ParamNumber::Float(x) => onsa_syntax::show_float(x, width),
                ParamNumber::Int(x) => x.to_string(),
                ParamNumber::Bool(x) => x.to_string(),
            };
            (k, shown)
        });
        let mut shown: Vec<(ParamKey, String)> =
            numbers.chain(p.texts.iter().map(|(k, t)| (*k, onsa_syntax::quote_str(t)))).collect();
        // §11.7: show only written keys, even when the implicit ID is the same.
        let id = meta.values.iter().any(|v| v.key == ParamKey::Id).then(|| p.id.clone());
        if let Some(id) = &id {
            shown.push((ParamKey::Id, onsa_syntax::quote_str(id)));
        }
        shown.sort_by_key(|&(k, _)| k as u8);
        Some(ParamIfaceMeta {
            min: number(ParamKey::Min),
            max: number(ParamKey::Max),
            default: number(ParamKey::Default),
            step: number(ParamKey::Step),
            unit: text(ParamKey::Unit),
            scale: text(ParamKey::Scale),
            label: text(ParamKey::Label),
            id,
            shown: shown.into_iter().map(|(k, v)| format!("{}: {v}", k.name())).collect(),
        })
    }

    fn flow_item(&self, d: DefId) -> Item {
        let def = self.a.def(d);
        let f = def.as_flow().expect("flow def");
        let mut inputs: Vec<_> = f
            .inputs
            .iter()
            .map(|i| FlowInputIface {
                doc: self.element_doc(i.span, NodeKind::Param),
                event: None,
                name: i.name.clone(),
                clock: i.caller_clock().written(i.span),
                ty: self.ty(i.ty, &[]),
                parens: self.a.types.parens_before_uses(i.ty, true),
                param: self.param_meta(i),
                host: match &i.meta {
                    Some(InputMeta::Host(k)) => Some(k.name()),
                    _ => None,
                },
            })
            .collect();
        for (k, number, _) in f.event_inputs() {
            inputs[k].event = Some(number);
        }
        let mut members = Vec::new();
        for (name, m) in &f.members {
            // SPEC-GAP(S-1411): show the opaque Event and its constructors like the other generated items.
            if !FlowDef::in_namespace(self.a.def(*m)) {
                continue;
            }
            let display = format!("{}.{}", def.name, name);
            let item = match &self.a.def(*m).kind {
                DefKind::Struct(_) | DefKind::Enum(_) => self.type_item(*m, &display),
                DefKind::Fn(_) => Item::Fn(self.fn_item(*m, &display)),
                _ => continue,
            };
            members.push(item);
        }
        let latency = f.latency.map(|l| {
            let m = self.values.expect("bound latency roots");
            let term = |d| onsa_core::params::attr_literal(m, m.const_ids[&d]);
            LatencyIface {
                samples: l.samples.map(|d| {
                    let onsa_core::Lit::Int(n) = term(d) else { unreachable!() };
                    n as u32
                }),
                seconds: l.seconds.map(|d| {
                    let onsa_core::Lit::F32(t) = term(d) else { unreachable!() };
                    onsa_syntax::float_shown(t.into(), onsa_syntax::FloatWidth::F32)
                }),
            }
        });
        Item::Flow(FlowIface {
            latency,
            doc: self.item_doc(def),
            export: def.export.is_some(),
            name: def.name.clone(),
            vis: vis_str(def.vis).into(),
            inputs,
            out: self.ty(f.out, &[]),
            out_clock: f.out_clock.written(def.name_span),
            boundary_note: f.omitted_boundary().split_last().map(|(last, names)| {
                format!("no {} or {last}: an input or output at another rate (§11.9)", names.join(", "))
            }),
            members,
        })
    }

    /// Whether the type of an `impl` is shown (§18.2, S-660): a builtin type,
    /// or one not `priv` (of a flow, the flow's visibility).
    fn shown_type(&self, t: TyId) -> bool {
        match self.a.types.get(t) {
            Ty::Named(d, _) => shown(self.a.def(*d).vis),
            _ => true,
        }
    }

    fn module_items(&self) -> Vec<Item> {
        let mut defs: Vec<(DefId, &onsa_sema::Def)> =
            self.a.defs_of_module(self.module).filter(|(_, d)| d.owner.is_none()).collect();
        defs.sort_by_key(|(_, d)| d.span.start);
        let mut items = Vec::new();
        for (id, def) in defs {
            let public = shown(def.vis);
            match &def.kind {
                DefKind::Fn(f) if public && f.flow_fn.is_none() => items.push(Item::Fn(self.fn_item(id, &def.name))),
                DefKind::Struct(s) if public && s.flow_ty.is_none() => items.push(self.type_item(id, &def.name)),
                DefKind::Enum(_) if public => items.push(self.type_item(id, &def.name)),
                DefKind::Alias(t) if public => items.push(Item::Alias {
                    doc: self.item_doc(def),
                    name: def.name.clone(),
                    vis: vis_str(def.vis).into(),
                    ty: self.ty(*t, &[]),
                }),
                DefKind::Const(_) if public => items.push(self.const_item(id, &def.name)),
                DefKind::Flow(_) if public => items.push(self.flow_item(id)),
                // The `impl` of a type not shown is not shown (R-265).
                DefKind::Impl(i) if self.shown_type(i.self_ty) => {
                    let fns: Vec<FnIface> = i
                        .fns
                        .iter()
                        .filter(|&&f| shown(self.a.def(f).vis))
                        .map(|&f| self.fn_item(f, &self.a.def(f).name))
                        .collect();
                    let consts: Vec<Item> = i
                        .consts
                        .iter()
                        .filter(|&&c| shown(self.a.def(c).vis))
                        .map(|&c| self.const_item(c, &self.a.def(c).name))
                        .collect();
                    if !fns.is_empty() || !consts.is_empty() {
                        let of = i.of.map(|b| b.name().to_string());
                        let generics = self.generics(&i.generics);
                        let doc = self.item_doc(def);
                        items.push(Item::Impl { doc, of, generics, ty: self.ty(i.self_ty, &i.generics), fns, consts });
                    }
                }
                _ => {}
            }
        }
        items
    }
}

/// Build the interface of the user package of an analyzed build from its
/// check (`checked`, [`crate::check_analyzed_with`]), which its diagnostics
/// stop except for unsupported features of lowering. Each type, including
/// a flow state, gets its layout independently of the bodies (§12.1).
pub fn checked_interface(
    sources: &SourceMap,
    analyzed: &Analyzed,
    checked: &Checked,
) -> Result<Interface, crate::LowerError> {
    checked_interface_for(sources, analyzed, checked, None)
}

/// The selected target affects only the displayed layouts, never the package check (§12.1).
pub fn checked_interface_for(
    sources: &SourceMap,
    analyzed: &Analyzed,
    checked: &Checked,
    selected: Option<&crate::TargetSettings>,
) -> Result<Interface, crate::LowerError> {
    let d = checked.diagnostics();
    if !d.is_empty() {
        // An unsupported layout can be omitted, but an initializer
        // without a value stops every command (§6.6, S-866).
        use onsa_diag::unsupported::{Feature, is_unsupported};
        let d: Vec<_> = d
            .iter()
            .filter(|d| {
                d.stage != onsa_diag::Stage::Build
                    || !is_unsupported(d)
                    || matches!(d.feature, Some(Feature::ConstEvalStdFn))
            })
            .cloned()
            .collect();
        if !d.is_empty() {
            return Err(crate::LowerError::Diagnostics(d));
        }
    }
    crate::guard(|| interface_of(sources, analyzed, checked, selected.map(crate::TargetSettings::layout_target)))?
        .ok_or_else(|| crate::LowerError::Diagnostics(d.to_vec()))
}

fn interface_of(
    sources: &SourceMap,
    analyzed: &Analyzed,
    checked: &Checked,
    selected: Option<Target>,
) -> Option<Interface> {
    let a = &analyzed.analysis;
    let core = checked.core();
    let values = checked.module.as_deref();
    // A missing attribute initializer (even of a private flow) keeps its
    // lowering E0200. A missing layout alone does not stop the interface.
    if core.is_none()
        && a.defs.iter().enumerate().any(|(i, d)| {
            matches!(&d.kind, DefKind::Const(c) if c.is_attr_number())
                && a.modules.is_own(d.module)
                && values.is_none_or(|m| !m.const_ids.contains_key(&DefId(i as u32)))
        })
    {
        return None;
    }
    let ids: Vec<_> = a
        .defs
        .iter()
        .enumerate()
        .filter_map(|(i, def)| {
            let id = DefId(i as u32);
            (a.modules.is_own(def.module)
                && matches!(def.kind, DefKind::Struct(_) | DefKind::Enum(_))
                && def.generics().is_empty()
                && shown(def.vis))
            .then_some(id)
        })
        .collect();
    let target = selected.unwrap_or(Target::UNSELECTED);
    let layouts = onsa_core::lower::type_layouts(&analyzed.pkg, a, &ids, &target, &Default::default());
    let mut modules = Vec::new();
    for m in &analyzed.pkg.modules {
        let Some(id) = a.module_of_file(m.file) else { continue };
        let tree = m.tree.as_ref().unwrap_or_else(|| {
            onsa_diag::internal::bug(Some(Span::empty(m.file, 0)), "missing syntax tree of a user module")
        });
        let b = Builder {
            module: id,
            tree,
            text: &m.text,
            a,
            sources,
            target_selected: selected.is_some(),
            layouts: &layouts,
            values,
        };
        modules.push(ModuleIface { path: m.path(), doc: b.doc(tree.cst.root()), items: b.module_items() });
    }
    modules.sort_by(|a, b| a.path.cmp(&b.path));
    Some(Interface { package: analyzed.pkg.name.clone(), modules })
}

pub fn render_json(iface: &Interface) -> String {
    onsa_diag::to_json_document(&onsa_diag::SourceMap::default(), &[], iface)
}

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

fn render_doc(doc: &[String], out: &mut String, indent: &str) {
    for line in doc {
        let _ = writeln!(out, "{indent}{line}");
    }
}

fn render_export(export: bool, out: &mut String, indent: &str) {
    if export {
        let _ = writeln!(out, "{indent}@export");
    }
}

fn render_fn(f: &FnIface, out: &mut String, indent: &str) {
    render_doc(&f.doc, out, indent);
    render_export(f.export, out, indent);
    let _ = writeln!(out, "{indent}{}", f.signature);
}

fn render_fields(fields: &[FieldIface], out: &mut String, indent: &str) {
    let inner = format!("{indent}  ");
    for f in fields {
        render_doc(&f.doc, out, &inner);
        let v = f.vis.as_deref().filter(|v| !v.is_empty()).map_or(String::new(), |v| format!("{v} "));
        let d = f.default.as_ref().map_or(String::new(), |d| format!(" = {d}"));
        let _ = write!(out, "{indent}  {v}{}: {}{d}", f.name, f.ty);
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
        if !f.parts.is_empty() {
            render_fields(&f.parts, out, &inner);
        }
    }
}

fn render_type(t: &TypeIface, keyword: &str, out: &mut String, indent: &str) {
    render_doc(&t.doc, out, indent);
    type_header(t, keyword, out, indent);
    render_fields(&t.fields, out, indent);
    for v in &t.variants {
        render_doc(&v.doc, out, &format!("{indent}  "));
        if v.fields.is_empty() {
            let _ = writeln!(out, "{indent}  {}", v.name);
        } else {
            let _ = writeln!(out, "{indent}  {}({})", v.name, v.fields.join(", "));
        }
    }
}

fn render_item(item: &Item, out: &mut String, indent: &str) {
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

#[cfg(test)]
mod tests;
