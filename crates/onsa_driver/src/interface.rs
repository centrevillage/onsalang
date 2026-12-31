//! `onsa interface` (T3-11; spec §18.2): the signatures of a package, of the
//! items and members of `pub` and of no word (not `priv`, S-660), each type's kind (§4.6) and size (§12.1),
//! `@fp` (§15.5), `@latency`, `@param`, `@host` (§11.6–7), `@export` (§14.2) and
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
//!       "inputs": [ { "name": "f0", "clock": "param", "ty": "F32",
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
//! Only functions (including methods) and flows marked `@fp(relaxed)` have `"fp": "relaxed"`.
//! Sizes are absent for generic, pointer-dependent and unavailable layouts (§12.1).

use std::collections::HashMap;
use std::fmt::Write as _;

use onsa_core::target::{FieldLayout, NamedLayout, Target};
use onsa_diag::{SourceMap, Span};
use onsa_sema::def::{DefKind, Fields, FlowDef, FlowTy, GenericKind, InputMeta, ParamKey, ParamNumber};
use onsa_sema::flow::{Field, FieldOf, FieldTy, FlowInfo, Part, PlanKind};
use onsa_sema::flow_names::{Delay, PAR};
use onsa_sema::ty::{BOOL_NAME, FloatKind, IntKind};
use onsa_sema::{Analysis, Clock, DefId, ModId, PlanNode, Ty, TyId};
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
    /// Written `@fp(relaxed)`.
    #[serde(skip_serializing_if = "std::ops::Not::not", serialize_with = "serialize_fp")]
    pub fp: bool,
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

// S-1600: only a written `@fp(relaxed)` has a JSON field.
fn serialize_fp<S: serde::Serializer>(_: &bool, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str("relaxed")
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
    /// Written `@fp(relaxed)`.
    #[serde(skip_serializing_if = "std::ops::Not::not", serialize_with = "serialize_fp")]
    pub fp: bool,
    // S-1415: an object containing only the written terms.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub latency: Option<LatencyIface>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub doc: Vec<String>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub export: bool,
    pub name: String,
    pub vis: String,
    pub inputs: Vec<FlowInputIface>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub knobs: Option<Vec<KnobIface>>,
    pub out: String,
    /// The clock after `->` (§11.6, §11.9), written as that of an input.
    pub out_clock: String,
    /// Why the boundary items are absent (§11.9, S-1215).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub boundary_note: Option<String>,
    pub members: Vec<Item>,
}

// SPEC-GAP(S-1625): the effective ID and default, with only the written range and text keys.
#[derive(Debug, Clone, Serialize)]
pub struct KnobIface {
    pub id: String,
    pub ty: String,
    #[serde(flatten)]
    pub param: ParamIfaceMeta,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub values: Option<Vec<KnobVariantIface>>,
}

#[derive(Debug, Clone, Serialize)]
pub struct KnobVariantIface {
    pub name: String,
    pub id: u32,
}

#[derive(Debug, Clone, Serialize)]
#[serde(untagged)]
pub enum ParamDefaultIface {
    Number(ParamNumberIface),
    Text(String),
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
    // S-1415: the name of the kind as written.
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
    pub default: Option<ParamDefaultIface>,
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

pub use onsa_core::params::ParamNumberIface;

fn needs_layout(def: &onsa_sema::Def) -> bool {
    matches!(def.kind, DefKind::Struct(_) | DefKind::Enum(_)) && def.generics().is_empty()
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

/// Keep the flow in a generated name (`voice.State`, §11.6) after any module path.
fn display_name(a: &Analysis, module: ModId, d: DefId) -> String {
    let def = a.def(d);
    let name = a.shown_name(d);
    // S-1418: qualify every nonlocal name except the prelude, even after a use (§18.2).
    if def.module == module || a.is_prelude(d) {
        return name;
    }
    let mut path = a.modules.abs_path(module, def.module);
    path.push(name);
    path.join(".")
}

pub(crate) struct StateTypes<'a> {
    pub a: &'a Analysis,
    pub module: ModId,
}

pub(crate) fn written(clock: Clock) -> bool {
    !matches!(clock, Clock::Ambient | Clock::Error)
}

impl StateTypes<'_> {
    pub fn resolved(&self, t: TyId) -> bool {
        !self.a.types.has_error(t) && !self.a.types.holds_infer_var(t)
    }

    pub fn delay(&self, node: &PlanNode) -> (String, String) {
        (node.field_name().into(), node.delay_state_name(|t| self.ty(t)))
    }

    pub fn ty(&self, t: TyId) -> String {
        self.a.types.display(t, &|d| display_name(self.a, self.module, d), &Analysis::param_names(&[]))
    }

    pub fn field(&self, info: &FlowInfo, of: Option<FieldOf>, placed: Option<&FieldLayout>) -> String {
        match of.map(|o| info.field_ty(self.a, o).expect("lowered state field")) {
            None => "pointer".into(),
            Some(FieldTy::F32) => FloatKind::F32.name().into(),
            Some(FieldTy::U32) => IntKind::U32.name().into(),
            Some(FieldTy::Bool) => BOOL_NAME.into(),
            Some(FieldTy::Value(t)) => {
                let value = self.ty(t);
                if matches!(of, Some(FieldOf::Node(_, Part::Own))) {
                    format!("{}[{value}]", Delay::Prev.name())
                } else {
                    value
                }
            }
            Some(FieldTy::Array(n, part, ty)) => {
                let elem = self.ty(ty);
                let len = match placed {
                    Some(f) => f.array_len.expect("placed array"),
                    None => onsa_core::lower::flow::replica_array_len(n, part),
                };
                format!("[{elem}; {len}]")
            }
            Some(FieldTy::State(d)) => self.a.state_name(d, &display_name(self.a, self.module, d.flow)),
            // S-1382: use the same replica type for a plain par holding only hoists (§11.5).
            Some(FieldTy::Replicas(_, _, count)) => format!("[{PAR}; {count}]"),
        }
    }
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

    fn element_node(&self, span: Span, kind: NodeKind) -> NodeId {
        self.tree.cst.covering_node_of(span, kind).unwrap_or_else(|| {
            onsa_diag::internal::bug(Some(span), format!("missing {} in the interface source", kind.name()))
        })
    }

    fn element_doc(&self, span: Span, kind: NodeKind) -> Vec<String> {
        self.doc(self.element_node(span, kind))
    }

    fn ty(&self, t: onsa_sema::TyId, generics: &[onsa_sema::def::GenericDef]) -> String {
        self.a.types.display(t, &|d| self.display_name(d), &Analysis::param_names(generics))
    }

    fn display_name(&self, d: DefId) -> String {
        display_name(self.a, self.module, d)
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
        if vis != Vis::Default {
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
            fp: f.fp_relaxed,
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

    fn type_heading(&self, d: DefId, display: &str) -> (TypeIface, Option<&NamedLayout>) {
        let def = self.a.def(d);
        let generics = def.generics();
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
            generics: self.generics(generics),
            value_kind: kind.map(|k| k.name().to_string()),
            size: layout.map(|l| l.size),
            align: layout.map(|l| l.align),
            bulk_size: None,
            bulk_align: None,
            size_depends_on,
            no_size,
            derives: def.derives().into_iter().flatten().map(|x| format!("{x:?}")).collect(),
            fields: Vec::new(),
            variants: Vec::new(),
            flow_ty: None,
        };
        if let Some(l) = layout
            && l.state.is_some()
        {
            iface.bulk_size = Some(l.bulk_size);
            iface.bulk_align = Some(l.bulk_align);
        }
        (iface, layout)
    }

    fn field_item(&self, d: DefId, f: &onsa_sema::def::FieldDef, offset: Option<u32>) -> FieldIface {
        let def = self.a.def(d);
        let node = self.a.generating_flow(d).is_none().then(|| self.element_node(f.span, NodeKind::Field));
        // A source field can inherit priv from its struct (§15.1). Print only an explicit word.
        let cst = &self.tree.cst;
        let explicit = |n| cst.child_nodes(n).any(|c| cst.kind(c) == NodeKind::Vis);
        let vis = if f.vis == Vis::Priv && node.is_none_or(explicit) { vis_str(f.vis) } else { "" };
        FieldIface {
            doc: node.map_or_else(Vec::new, |n| self.doc(n)),
            name: f.name.clone(),
            vis: Some(vis.into()),
            ty: self.ty(f.ty, def.generics()),
            offset,
            default: f.default.and_then(|d| self.const_text(d)),
            ..Default::default()
        }
    }

    fn variant_item(&self, d: DefId, v: &onsa_sema::def::VariantDef) -> VariantIface {
        VariantIface {
            doc: self.element_doc(v.span, NodeKind::Variant),
            name: v.name.clone(),
            fields: v.fields.iter().map(|&t| self.ty(t, self.a.def(d).generics())).collect(),
        }
    }

    fn type_item(&self, d: DefId, display: &str) -> Item {
        let def = self.a.def(d);
        let (mut iface, layout) = self.type_heading(d, display);
        match &def.kind {
            DefKind::Struct(s) => {
                iface.flow_ty = s.flow_ty;
                if let Fields::Named(fs) = &s.fields {
                    for (i, f) in fs.iter().enumerate() {
                        iface.fields.push(self.field_item(d, f, layout.map(|l| l.offsets[i])));
                    }
                }
                if let Some(l) = layout
                    && let Some(fields) = &l.state
                {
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
                iface.variants = e.variants.iter().map(|v| self.variant_item(d, v)).collect();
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
                        let (name, ty) = StateTypes { a: self.a, module: self.module }.delay(node);
                        out.push(FieldIface { name, ty, ..Default::default() });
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
        let ty = StateTypes { a: self.a, module: self.module }.field(info, of, placed);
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

    /// For an input show its own attribute. For a knob show the leaf's keys and effective default.
    fn param_meta(&self, p: &onsa_core::Knob, input: Option<&onsa_sema::def::ParamMeta>) -> ParamIfaceMeta {
        let width = onsa_core::params::float_width(p);
        // Only scalar arrays share the range keys of an input with its first leaf.
        let numeric = |k| input.is_none_or(|a| a.kind.is_some() && (p.is_flat() || k != ParamKey::Default));
        let number = |k| numeric(k).then(|| onsa_core::params::json_number(p, k)).flatten();
        let text = |k| match input {
            Some(a) => a.values.iter().find(|v| v.key == k).and_then(|v| v.text.clone()),
            None => p.text(k).map(str::to_string),
        };
        let mut shown = Vec::new();
        for &(k, n) in &p.numbers {
            if !numeric(k) {
                continue;
            }
            let value = match n {
                ParamNumber::Float(x) => onsa_syntax::show_float(x, width),
                ParamNumber::Int(x) => x.to_string(),
                ParamNumber::Bool(x) => x.to_string(),
            };
            shown.push((k, value));
        }
        let mut default = number(ParamKey::Default).map(ParamDefaultIface::Number);
        if let Some(a) = input {
            if !p.is_flat()
                && let Some(v) = a.values.iter().find(|v| v.key == ParamKey::Default)
                && let Some(s) = v.def.and_then(|d| self.const_text(d))
            {
                shown.push((ParamKey::Default, s.clone()));
                default = Some(ParamDefaultIface::Text(s));
            }
        } else if let Some(e) = &p.enumeration
            && let Some(onsa_core::params::KnobDefault::Variant(tag)) = p.default_value(self.values.unwrap())
        {
            let name = &e.variants[tag as usize].name;
            shown.push((ParamKey::Default, format!("{}.{name}", self.ty(p.ty, &[]))));
            default = Some(ParamDefaultIface::Text(name.clone()));
        }
        let mut written = |k| {
            let s = text(k)?;
            shown.push((k, onsa_syntax::quote_str(&s)));
            Some(s)
        };
        let unit = written(ParamKey::Unit);
        let scale = written(ParamKey::Scale);
        let label = written(ParamKey::Label);
        let id = written(ParamKey::Id);
        shown.sort_by_key(|&(k, _)| k as u8);
        ParamIfaceMeta {
            min: number(ParamKey::Min),
            max: number(ParamKey::Max),
            default,
            step: number(ParamKey::Step),
            unit,
            scale,
            label,
            id,
            shown: shown.into_iter().map(|(k, v)| format!("{}: {v}", k.name())).collect(),
        }
    }

    fn flow_signature(&self, d: DefId) -> FlowIface {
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
                param: None,
                host: None,
            })
            .collect();
        for (k, number, _) in f.event_inputs() {
            inputs[k].event = Some(number);
        }
        FlowIface {
            fp: f.fp_relaxed,
            latency: None,
            doc: self.item_doc(def),
            export: false,
            name: def.name.clone(),
            vis: vis_str(def.vis).into(),
            inputs,
            knobs: None,
            out: self.ty(f.out, &[]),
            out_clock: f.out_clock.written(def.name_span),
            boundary_note: None,
            members: Vec::new(),
        }
    }

    fn flow_item(&self, d: DefId) -> Item {
        let def = self.a.def(d);
        let f = def.as_flow().expect("flow def");
        let mut signature = self.flow_signature(d);
        let inputs = &mut signature.inputs;
        if def.export.is_some() {
            signature.knobs = Some(Vec::new());
        }
        if let Some(table) = self.values.and_then(|m| m.knobs.get(&d)) {
            for p in table.rows.iter().flatten() {
                let input = &mut inputs[p.input];
                if input.param.is_none()
                    && let Some(InputMeta::Param(a)) = &f.inputs[p.input].meta
                {
                    input.param = Some(self.param_meta(p, Some(a)));
                }
                if let Some(knobs) = &mut signature.knobs {
                    let values = p.enumeration.as_ref().map(|e| {
                        e.variants
                            .iter()
                            .map(|v| KnobVariantIface { name: v.name.clone(), id: v.id.expect("evaluated variant ID") })
                            .collect()
                    });
                    knobs.push(KnobIface {
                        id: p.id.clone(),
                        ty: self.ty(p.ty, &[]),
                        param: self.param_meta(p, None),
                        values,
                    });
                }
            }
        }
        for (input, i) in inputs.iter_mut().zip(&f.inputs) {
            if let Some(InputMeta::Host(k)) = &i.meta {
                input.host = Some(k.name());
            }
        }
        let mut members = Vec::new();
        for (name, m) in &f.members {
            // S-1411: show the opaque Event and its constructors like the other generated items.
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
            export: def.export.is_some(),
            boundary_note: f.omitted_boundary().split_last().map(|(last, names)| {
                format!("no {} or {last}: an input or output at another rate (§11.9)", names.join(", "))
            }),
            members,
            ..signature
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

    fn declared_item(&self, id: DefId) -> Option<Item> {
        let def = self.a.def(id);
        let display = if self.a.generating_flow(id).is_some() { self.a.shown_name(id) } else { def.name.clone() };
        Some(match &def.kind {
            DefKind::Fn(_) => Item::Fn(self.fn_item(id, &display)),
            DefKind::Alias(t) => Item::Alias {
                doc: self.item_doc(def),
                name: display,
                vis: vis_str(def.vis).into(),
                ty: self.ty(*t, &[]),
            },
            DefKind::Const(_) => self.const_item(id, &display),
            _ => return None,
        })
    }

    fn module_items(&self) -> Vec<Item> {
        let mut defs: Vec<(DefId, &onsa_sema::Def)> =
            self.a.defs_of_module(self.module).filter(|(_, d)| d.owner.is_none()).collect();
        defs.sort_by_key(|(_, d)| d.span.start);
        let mut items = Vec::new();
        for (id, def) in defs {
            let public = shown(def.vis);
            match &def.kind {
                DefKind::Fn(f) if f.flow_fn.is_some() => continue,
                DefKind::Struct(s) if s.flow_ty.is_some() => continue,
                DefKind::Struct(_) | DefKind::Enum(_) if public => items.push(self.type_item(id, &def.name)),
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
                _ if public => items.extend(self.declared_item(id)),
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
    let analyzed = checked.revised.as_deref().unwrap_or(analyzed);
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
        && a.own_defs().any(|(id, d)| {
            matches!(&d.kind, DefKind::Const(c) if c.is_attr_number())
                && values.is_none_or(|m| !m.const_ids.contains_key(&id))
        })
    {
        return None;
    }
    let ids: Vec<_> =
        a.own_defs().filter_map(|(id, def)| (needs_layout(def) && shown(def.vis)).then_some(id)).collect();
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
    serde_json::to_string_pretty(&json(iface, &SourceMap::default())).expect("interface serializes")
}

pub fn json<'a>(iface: &'a Interface, sources: &'a SourceMap) -> impl Serialize + 'a {
    onsa_diag::json_document(sources, &[], iface)
}

mod hover;
pub use hover::hover;
mod text;
pub use text::render_text;

/// Check the whole package, then narrow the result to the requested module (§15.1).
pub fn interface_loaded(
    loaded: &mut crate::Loaded,
    selected: Option<&crate::TargetSettings>,
) -> Result<Interface, crate::BuildError> {
    let (analyzed, checked) = crate::checked_loaded(loaded, crate::Purpose::Interface)
        .map_err(|e| crate::build::build_error(loaded, e.into()))?;
    let mut iface = checked_interface_for(&loaded.sources, &analyzed, &checked, selected)
        .map_err(|e| crate::build::build_error(loaded, e))?;
    crate::guard(|| {
        if let Some(module) = loaded.focus_module() {
            iface.narrow(&module);
        }
        iface
    })
    .map_err(|e| crate::build::build_error(loaded, e.into()))
}

#[cfg(test)]
mod tests;
