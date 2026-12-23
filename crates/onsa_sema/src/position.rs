//! Resolve one editor position from the same uses as rename (§2.3, §15.1).
use onsa_diag::{FileId, Span};
use onsa_syntax::ast::ItemKind;
use serde::{Deserialize, Serialize};

use crate::def::{Fields, FlowTy};
use crate::{Analysis, BodyInfo, DefId, DefKind, Entity, FlowId, LocalId, ModId, Package, TyId};

/// Keep the resolved identity when several names have the same source span
/// (generated flow members), or no source declaration (modules).
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub(crate) enum Reference {
    Binding(Span),
    Module(ModId),
    Item(DefId),
    Element(DefId, usize),
    // A method of a bound has only a representative, not a declaration.
    Bound(DefId),
}

impl Reference {
    pub(crate) fn rename_span(self, a: &Analysis) -> Option<Span> {
        Some(match self {
            Self::Binding(s) => s,
            Self::Module(_) => return None,
            Self::Item(d) | Self::Bound(d) => a.def(d).name_span,
            Self::Element(d, i) => match &a.def(d).kind {
                DefKind::Struct(s) => {
                    let Fields::Named(fs) = &s.fields else { return None };
                    fs.get(i)?.span
                }
                DefKind::Enum(e) => e.variants.get(i)?.span,
                _ => return None,
            },
        })
    }
}

/// A source name or a use of one. Element indices are in declaration order.
#[derive(Clone, Copy, Debug)]
pub enum Name {
    Module(ModId),
    Item(DefId),
    Element(DefId, usize),
    Input(DefId, usize),
    Param(DefId, usize),
    Local(DefId, LocalId),
}

impl Analysis {
    pub(crate) fn note_use(&self, decl: Span, at: Span) {
        self.uses.borrow_mut().push((Reference::Binding(decl), at));
    }

    pub(crate) fn note_method(&self, d: DefId, of: Option<TyId>, at: Span) {
        let r = if of.is_some() { Reference::Bound(d) } else { Reference::Item(d) };
        self.uses.borrow_mut().push((r, at));
    }

    pub(crate) fn note_field(&self, d: DefId, i: usize, at: Span) {
        self.uses.borrow_mut().push((Reference::Element(d, i), at));
    }

    pub(crate) fn note_entity(&self, e: Entity, at: Span) {
        let r = match e {
            Entity::Def(d) | Entity::Member(d) => Reference::Item(d),
            Entity::Variant(d, i) => Reference::Element(d, i as usize),
            Entity::Module(m) => Reference::Module(m),
            Entity::Builtin(_) => return,
        };
        self.uses.borrow_mut().push((r, at));
    }

    /// The name touching the cursor (including its end) and its range here.
    /// Look up uses first, then declarations. A flow input in the body is a
    /// local, whose type and clock can differ from the signature (§11.9).
    pub fn name_at(&self, pkg: &Package, file: FileId, offset: u32) -> Option<(Name, Span)> {
        let touches = |s: Span| s.file == file && s.start < s.end && s.start <= offset && offset <= s.end;
        let uses = self.uses.borrow();
        let binding = match uses.iter().find(|(_, at)| touches(*at)).copied() {
            Some((reference, at)) => match reference {
                Reference::Module(m) => return Some((Name::Module(m), at)),
                Reference::Item(d) => return Some((Name::Item(d), at)),
                Reference::Element(d, i) => return Some((Name::Element(d, i), at)),
                Reference::Bound(_) => return None,
                Reference::Binding(s) => Some((s, at)),
            },
            None => None,
        };
        let m = self.module_of_file(file)?;
        let ast = &self.ast(pkg, m)?.parsed.ast;
        for (d, def) in self.defs_of_module(m) {
            if !touches(def.span) {
                continue;
            }
            if binding.is_none()
                && let Some(item) = def.item
                // Attribute constants borrow the flow's item and span the value.
                // Only the locals in their bodies have declarations here.
                && !matches!(&def.kind, DefKind::Const(c) if c.of_attr.is_some())
            {
                let kind = &ast.item(item).kind;
                if touches(def.name_span)
                    && matches!(
                        kind,
                        ItemKind::Fn(_)
                            | ItemKind::Flow(_)
                            | ItemKind::Struct(_)
                            | ItemKind::Enum(_)
                            | ItemKind::TypeAlias { .. }
                            | ItemKind::Const { .. }
                    )
                {
                    return Some((Name::Item(d), def.name_span));
                }
                let element = match kind {
                    ItemKind::Struct(s) => s.fields.iter().map(|f| f.name.span).enumerate().find(|(_, s)| touches(*s)),
                    ItemKind::Enum(e) => e.variants.iter().map(|v| v.name.span).enumerate().find(|(_, s)| touches(*s)),
                    _ => None,
                };
                if let Some((i, span)) = element {
                    return Some((Name::Element(d, i), span));
                }
                if let Some(f) = def.as_flow()
                    && let Some((i, p)) = f.inputs.iter().enumerate().find(|(_, p)| touches(p.name_span))
                {
                    return Some((Name::Input(d, i), p.name_span));
                }
                if let Some(f) = def.as_fn()
                    && let Some((i, p)) =
                        f.params.iter().enumerate().find(|(_, p)| touches(p.name_span) && p.name != "_")
                {
                    return Some((Name::Param(d, i), p.name_span));
                }
            }
            if let Some(body) = self.source_body(d)
                && let Some((i, l)) = body
                    .locals
                    .iter()
                    .enumerate()
                    .find(|(_, l)| binding.map_or_else(|| touches(l.span), |(s, _)| s == l.span))
            {
                return Some((Name::Local(d, LocalId(i as u32)), binding.map_or(l.span, |(_, at)| at)));
            }
        }
        None
    }

    fn source_body(&self, d: DefId) -> Option<&BodyInfo> {
        self.bodies.get(&d).or_else(|| self.plan(FlowId::decl(d)).map(|f| &f.body))
    }

    /// The declaration name, or the start of a module's file (§15.1).
    pub fn definition_at(&self, pkg: &Package, file: FileId, offset: u32) -> Option<Span> {
        let (name, at) = self.name_at(pkg, file, offset)?;
        Some(match name {
            Name::Module(m) => Span::new(self.ast(pkg, m)?.file, 0, 0),
            Name::Item(d) => self.def(d).name_span,
            Name::Input(..) | Name::Param(..) => at,
            Name::Local(d, id) => self.source_body(d)?.locals.get(id.0 as usize)?.span,
            Name::Element(d, i) => {
                let def = self.def(d);
                if let Some(item) = def.item {
                    // The semantic field and variant spans include more than the name.
                    let ast = &self.ast(pkg, def.module)?.parsed.ast;
                    return match &ast.item(item).kind {
                        ItemKind::Struct(s) => Some(s.fields.get(i)?.name.span),
                        ItemKind::Enum(e) => Some(e.variants.get(i)?.name.span),
                        _ => None,
                    };
                }
                // A generated field comes from an input or from the flow itself (§11.6).
                let s = def.as_struct()?;
                let ty = s.flow_ty?;
                if ty.input_clock().is_some() || ty == FlowTy::In {
                    let Fields::Named(fields) = &s.fields else { return None };
                    let field = fields.get(i)?;
                    let flow = self.def(def.owner?).as_flow()?;
                    return Some(flow.inputs.iter().find(|p| p.name == field.name)?.name_span);
                }
                def.name_span
            }
        })
    }
}
