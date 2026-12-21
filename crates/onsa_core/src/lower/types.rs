//! The maker of the instances of the types (W8-14): the first `type_id` of
//! an instance fills its closure, on a stack of its own, before it returns,
//! so that a chain of declarations takes no stack of Rust (R-319).
//!
//! A field is converted until it meets an instance not made yet: that one is
//! made, put on the stack and filled, and then the field is converted again,
//! when it finds the instance made. So the ids are given, and the limits
//! judged (§4.4, §4.5), in the order of a recursion through the fields, and
//! an instance a field meets is made, on the stack (a function type reaches
//! back), or one lowering does not lower ([`BadTy`]): none is left half made.

use onsa_diag::unsupported::Feature;
use onsa_diag::{Diagnostic, Span, Stage};
use onsa_sema::Kind;
use onsa_sema::def::{DefKind, Fields, FlowInput, FlowTy};
use onsa_sema::ty::{Measure, TyId};
use onsa_sema::{Analysis, DefId, Package};

use super::{Fail, FailKind, GenericArg, LowerOptions, Lowerer, R, gated, internal};
use crate::ir::*;
use crate::target::{NamedLayout, Target, bulk_states, place_module};
use std::collections::HashMap;

/// The alternatives of the generated Event, in the order of §14.2.
fn event_inputs(a: &Analysis, d: DefId) -> impl Iterator<Item = &FlowInput> {
    let flow = a.def(d).owner.and_then(|o| a.def(o).as_flow()).expect("Event belongs to a flow");
    flow.event_inputs().map(|(_, _, i)| i)
}

/// Lay out non-generic type declarations (including generated States) for
/// `interface` alone (§12.1). No function bodies or ordinary lowering roots.
pub fn type_layouts(
    pkg: &Package,
    a: &Analysis,
    ids: &[DefId],
    target: &Target,
    opts: &LowerOptions,
) -> HashMap<DefId, Result<NamedLayout, Diagnostic>> {
    let mut layouts = HashMap::new();
    let mut ids = ids.iter().copied().peekable();
    while ids.peek().is_some() {
        let mut lw = Lowerer::new(pkg, a, opts, 0);
        let mut ready = Vec::new();
        for d in ids.by_ref() {
            let def = a.def(d);
            // Each root has the limit of the instances (§4.5) to itself.
            lw.instances = 0;
            let id = match lw.named_ty(d, Vec::new(), def.name_span) {
                Ok(id) => id,
                Err(f) => {
                    let diagnostic = match (f.kind, f.report) {
                        (_, Some(report)) => *report,
                        (FailKind::Stopped, None) => {
                            lw.unsupported.pop().unwrap_or_else(|| onsa_diag::internal::bug(Some(f.span), f.msg))
                        }
                        _ => onsa_diag::internal::bug(Some(f.span), f.msg),
                    };
                    layouts.insert(d, Err(diagnostic));
                    // A limit can leave unfinished types. Place only the completed
                    // roots, then start fresh so the failure stays local.
                    break;
                }
            };
            let t = lw.ty(if def.as_enum().is_some() { TyKind::Enum(id) } else { TyKind::Struct(id) });
            lw.m.fill_facts(t);
            ready.push((d, id, t));
        }
        // write_state finishes each flow with its root after its replicas.
        // Follow the completed types, not the insertion order of flows.
        let mut by_root: HashMap<_, _> = lw.flow_states.into_values().map(|fs| (fs.last().unwrap().0, fs)).collect();
        let m = &mut lw.m;
        place_module(m, &Target::UNSELECTED);
        ready.retain(|&(d, id, t)| {
            if m.layouts().too_large(t) {
                let def = a.def(d);
                layouts.insert(d, Err(m.layouts().error(m, id, def, &def.name)));
                return false;
            }
            true
        });
        let flows: Vec<_> = m
            .facts
            .order
            .iter()
            .filter_map(|&t| {
                let TyKind::Struct(id) = *m.tys.kind(t) else { return None };
                Some((t, id, by_root.remove(&id)?))
            })
            .collect();
        let (_, bulk) = bulk_states(m, flows.iter().map(|(t, _, fs)| (*t, fs)));
        if target.bulk && flows.iter().any(|(t, _, _)| bulk[t.index()].is_some()) {
            // A failed root can leave unfinished types. Refill only completed
            // roots and their bulk records (reached by pointer, not by value).
            m.clear_facts();
            for (t, id, mut fs) in flows {
                crate::bulk::types(m, id, &mut fs);
                if let Some(b) = m.bulk_of(t) {
                    m.fill_facts(b.ty);
                }
            }
            for &(_, _, t) in &ready {
                m.fill_facts(t);
            }
        }
        if !target.is_base() {
            place_module(m, target);
        }
        for (d, id, t) in ready {
            layouts.insert(d, m.layouts().named(m, t, id, a.def(d), bulk[t.index()]));
        }
    }
    layouts
}

/// Why an instance of a type is not lowered: a type of a feature this
/// version does not lower (E0200). The instances that hold it, and those it
/// was made in, are not lowered either. One unsupported part of a unit's
/// bindings is one E0200 (§18.1, S-67): two of the same value are one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct BadTy {
    pub feature: Feature,
    pub detail: Option<&'static str>,
    /// The field of a declaration of a type it is written in; none when it
    /// is written where it is used (`s: Str`, `Option[Str]`).
    pub field: Option<FieldOf>,
}

/// A field of the declaration of a type: where its type is written, the
/// type, and its place among the fields of every variant in order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct FieldOf {
    pub at: Span,
    pub of: DefId,
    pub part: u32,
}

impl BadTy {
    /// The E0200 of a use at `span`, with the field it is written in as a
    /// note: the one way to a [`FailKind::UnsupportedType`].
    pub(super) fn fail(self, lw: &Lowerer, span: Span) -> Fail {
        let mut d = self.feature.diagnostic(Stage::Build, span, self.detail.as_slice());
        if let Some(f) = self.field {
            d = d.with_note(f.at, lw.field_text(f));
        }
        Fail { kind: FailKind::UnsupportedType(self), ..gated(d) }
    }
}

/// An instance on the stack of the maker.
pub(super) struct Fill {
    id: TypeId,
    d: DefId,
    gargs: Vec<GenericArg>,
    span: Span,
    /// The types of the fields, of every variant in order, and where each is written.
    parts: Vec<(TyId, Span)>,
    /// The Core types of the fields converted.
    done: Vec<CTy>,
    /// The field being converted: where a type over the limits is reported.
    pub(super) at: Option<Span>,
}

/// The failure of a field that met an instance not made yet: it is made, and
/// the field converted again. Never out of [`Lowerer::fill_types`].
fn pending(span: Span) -> Fail {
    Fail { kind: FailKind::Pending, ..internal(span, "an instance of a type made out of the maker") }
}

impl Lowerer<'_> {
    /// The instance of the struct or enum `d` at `gargs`, made and filled if
    /// it is new: the one way to it, which fails as its first use did if it
    /// holds a type lowering does not lower.
    pub(crate) fn named_ty(&mut self, d: DefId, gargs: Vec<GenericArg>, span: Span) -> R<TypeId> {
        let id = self.bare_ty(d, gargs, span)?;
        if self.fills.is_empty() {
            self.ensure_states()?;
        }
        Ok(id)
    }

    /// [`Self::named_ty`], but of the `State` of a flow with no fields yet
    /// (for the flow itself, which writes them with [`Self::flow_state`]).
    pub(super) fn bare_ty(&mut self, d: DefId, gargs: Vec<GenericArg>, span: Span) -> R<TypeId> {
        self.available(d, span)?;
        let id = self.type_id(d, gargs, span)?;
        match self.bad_types.get(&id) {
            Some(&bad) => Err(bad.fail(self, span)),
            None => Ok(id),
        }
    }

    /// Write the fields of each `State` made since the last call, also of one
    /// inside another type: a type is made with its fields, whoever reads its
    /// facts and whatever item is lowered first (R-613).
    fn ensure_states(&mut self) -> R<()> {
        while self.states_checked_to < self.m.types.len() {
            let i = self.states_checked_to;
            self.states_checked_to += 1;
            if matches!(self.m.types[i].kind, TypeDefKind::Opaque)
                && let Some(&(def, _)) = self.type_defs.get(&TypeId(i as u32))
                && let Some(flow) = self.a.generating_flow(def)
            {
                self.flow_state(onsa_sema::FlowId::decl(flow))?;
            }
        }
        Ok(())
    }

    /// An E0200 of the type at `span` of `feature`: written in the field
    /// being converted, if any.
    pub(super) fn bad_type(&self, span: Span, feature: Feature, detail: Option<&'static str>) -> Fail {
        BadTy { feature, detail, field: self.field_at() }.fail(self, span)
    }

    /// The field of a type being converted, the innermost (`limits` reports
    /// a type over the limits there too).
    pub(super) fn field_at(&self) -> Option<FieldOf> {
        let f = self.fills.iter().rev().find(|f| f.at.is_some())?;
        Some(FieldOf { at: f.at?, of: f.d, part: f.done.len() as u32 })
    }

    /// The note of a type held by the field `f`: ``the field `name` of `Mm`
    /// has the type `Str` ``, of a variant ``a field of the variant `A` of `E`
    /// has the type `Str` ``.
    fn field_text(&self, f: FieldOf) -> String {
        let def = self.a.def(f.of);
        let shown = |t: TyId| self.a.display_under(t, def.generics());
        let mut part = f.part as usize;
        let field = match &def.kind {
            DefKind::Struct(s) => match &s.fields {
                Fields::Named(fs) => fs.get(part).map(|x| (format!("the field `{}`", x.name), x.ty)),
                Fields::Opaque => None,
            },
            DefKind::Enum(e) => e.variants.iter().find_map(|v| match v.fields.get(part) {
                Some(&t) => Some((format!("a field of the variant `{}`", v.name), t)),
                None => {
                    part -= v.fields.len();
                    None
                }
            }),
            _ => None,
        };
        match field {
            Some((field, t)) => format!("{field} of `{}` has the type `{}`", def.name, shown(t)),
            // A field is of a struct or an enum only (`type_id`).
            None => format!("a field of `{}`", def.name),
        }
    }

    /// A new type of the module (the one place that makes one), Copy of
    /// its declaration when `copy` ([`crate::layout::Facts::declare`]).
    pub(super) fn new_type(&mut self, name: String, kind: TypeDefKind, copy: bool) -> TypeId {
        let id = TypeId(self.m.types.len() as u32);
        self.m.types.push(TypeDef { name, kind });
        self.m.facts.declare(id, copy);
        id
    }

    /// The instance of `d` at `gargs`: of the table, or made, judged and
    /// counted here once, before its fields. A new one in a field being
    /// converted is put on the stack and stops that field ([`pending`]).
    fn type_id(&mut self, d: DefId, gargs: Vec<GenericArg>, span: Span) -> R<TypeId> {
        if let Some(&id) = self.type_ids.get(&(d, gargs.clone())) {
            return Ok(id);
        }
        let a = self.a;
        let parts: Option<Vec<(TyId, Span)>> = match &a.def(d).kind {
            DefKind::Struct(s) => match &s.fields {
                Fields::Named(fs) => Some(fs.iter().map(|f| (f.ty, f.ty_span)).collect()),
                Fields::Opaque if s.flow_ty == Some(FlowTy::Event) => {
                    Some(event_inputs(a, d).map(|i| (i.ty, i.span)).collect())
                }
                // A flow's state: its fields are written after (`set_state_fields`).
                Fields::Opaque => None,
            },
            DefKind::Enum(e) => Some(
                e.variants.iter().flat_map(|v| v.fields.iter().copied().zip(v.field_spans.iter().copied())).collect(),
            ),
            _ => return Err(internal(span, "not a type def")),
        };
        // Before the fields are read: they are where a type grows.
        let args = self.args_measure(&gargs);
        let measure = self.within(args, span)?;
        self.count_instance(d, span)?;
        let name = self.instance_name(d, &gargs);
        let own = onsa_sema::kind::of_decl(a, d);
        let id = self.new_type(name, TypeDefKind::Opaque, !matches!(own, Some(Kind::Shared | Kind::Affine)));
        if measure != Measure::LEAF {
            self.type_measures.insert(id, measure);
        }
        if let Some(kind) = a.modules.lang.event(d) {
            self.m.std_events.insert(id, kind);
        }
        self.type_ids.insert((d, gargs.clone()), id);
        self.type_defs.insert(id, (d, gargs.clone()));
        let Some(parts) = parts else { return Ok(id) };
        let outermost = self.fills.is_empty();
        self.fills.push(Fill { id, d, gargs, span, parts, done: Vec::new(), at: None });
        if !outermost {
            return Err(pending(span));
        }
        self.fill_types().map(|()| id)
    }

    /// Fill the instances of the stack, the top first. A failure empties it:
    /// of a type lowering does not lower, its instances are bad ([`BadTy`]),
    /// so that no use finds them made. An internal error or a limit stops
    /// lowering (`lower_item`), and no use comes after.
    fn fill_types(&mut self) -> R<()> {
        while let Some(top) = self.fills.last_mut() {
            let Some(&(t, at)) = top.parts.get(top.done.len()) else {
                if let Some(fill) = self.fills.pop() {
                    self.finish(fill);
                }
                continue;
            };
            top.at = Some(at);
            let (span, gargs) = (top.span, std::mem::take(&mut top.gargs));
            let i = self.fills.len() - 1;
            let r = self.core_ty(t, &gargs, span);
            self.fills[i].gargs = gargs;
            match r {
                Ok(ty) => self.fills[i].done.push(ty),
                Err(f) if f.kind == FailKind::Pending => {}
                Err(f) => {
                    for fill in std::mem::take(&mut self.fills) {
                        if let FailKind::UnsupportedType(bad) = f.kind {
                            self.bad_types.entry(fill.id).or_insert(bad);
                        } else if f.kind == FailKind::Stopped {
                            self.type_ids.remove(&(fill.d, fill.gargs));
                        }
                    }
                    return Err(f);
                }
            }
        }
        Ok(())
    }

    /// Write the fields of the instance `fill`, all converted.
    fn finish(&mut self, fill: Fill) {
        let a = self.a;
        self.m.field_spans.insert(fill.id, fill.parts.iter().map(|p| p.1).collect());
        let mut done = fill.done.into_iter();
        let kind = match &a.def(fill.d).kind {
            DefKind::Struct(s) => match &s.fields {
                Fields::Named(fs) => {
                    use onsa_syntax::ast::{ItemKind, Repr};
                    let def = a.def(fill.d);
                    if let Some(item) = def.item
                        && let Some(ast) = a.ast(self.pkg, def.module)
                        && matches!(&ast.parsed.ast.item(item).kind, ItemKind::Struct(s) if s.repr == Repr::C)
                    {
                        self.m.repr_c.insert(fill.id);
                    }
                    TypeDefKind::Struct { fields: fs.iter().map(|f| f.name.clone()).zip(done).collect() }
                }
                Fields::Opaque if s.flow_ty == Some(FlowTy::Event) => {
                    let stored = done.map(|ty| self.m.event_storage(ty));
                    TypeDefKind::Event { inputs: event_inputs(a, fill.d).map(|i| i.name.clone()).zip(stored).collect() }
                }
                Fields::Opaque => TypeDefKind::Opaque,
            },
            DefKind::Enum(e) => {
                let variants =
                    e.variants.iter().map(|v| (v.name.clone(), done.by_ref().take(v.fields.len()).collect()));
                TypeDefKind::Enum { variants: variants.collect() }
            }
            _ => TypeDefKind::Opaque,
        };
        self.m.types[fill.id.0 as usize].kind = kind;
    }
}
