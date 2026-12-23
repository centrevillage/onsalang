//! A single name, without lowering bodies or evaluating values (§2.1).
use onsa_diag::{FileId, SourceMap, Span};
use onsa_sema::{Clock, DefId, DefKind, FlowId, Name, TyId};
use onsa_syntax::cst::NodeKind;

use super::{Analyzed, Builder, Fields, Item, Target, text};

/// Return the range under the cursor and the corresponding plaintext.
pub fn hover(sources: &SourceMap, analyzed: &Analyzed, file: FileId, offset: u32) -> Option<(Span, String)> {
    let a = &analyzed.analysis;
    let (name, at) = a.name_at(&analyzed.pkg, file, offset)?;
    let module = match name {
        Name::Module(m) => m,
        Name::Item(d) | Name::Element(d, _) | Name::Local(d, _) | Name::Input(d, _) | Name::Param(d, _) => {
            a.def(d).module
        }
    };
    let mut out = String::new();
    let source = a.ast(&analyzed.pkg, module);
    let module_text = if let Name::Module(m) = name {
        let path = a.modules.abs_path(a.module_of_file(file)?, m).join(".");
        if path.is_empty() {
            return None;
        }
        Some(format!("module {path}"))
    } else {
        None
    };
    let Some(source) = source else { return Some((at, module_text?)) };
    // A deserialized std module has no CST. Reparse only the one whose doc we need.
    let parsed;
    let tree = match &source.tree {
        Some(tree) => tree,
        None => {
            parsed = onsa_syntax::parse(source.file, &source.text).split().1;
            &parsed
        }
    };
    let mut layouts = Default::default();
    if let Name::Item(d) | Name::Element(d, _) = name
        && matches!(a.def(d).kind, DefKind::Struct(_) | DefKind::Enum(_))
        && a.def(d).generics().is_empty()
        && (analyzed.diagnostics.is_empty() || !a.held().defs.contains(&d))
    {
        layouts = onsa_core::lower::type_layouts(&analyzed.pkg, a, &[d], &Target::UNSELECTED, &Default::default());
    }
    let b = Builder {
        module,
        tree,
        text: &source.text,
        a,
        sources,
        target_selected: false,
        layouts: &layouts,
        values: None,
    };
    match name {
        Name::Module(_) => {
            text::render_doc(&b.doc(tree.cst.root()), &mut out, "");
            out.push_str(&module_text?);
        }
        Name::Item(d) => {
            // SPEC-GAP(S-1528): only the signature, without evaluated values.
            let item = if let Some(f) = a.def(d).as_flow() {
                if !written(f.out_clock) || f.inputs.iter().any(|i| !written(i.caller_clock())) {
                    return None;
                }
                Item::Flow(b.flow_signature(d))
            } else if matches!(a.def(d).kind, DefKind::Struct(_) | DefKind::Enum(_)) {
                let (t, _) = b.type_heading(d, &a.shown_name(d));
                if a.def(d).as_struct().is_some() { Item::Struct(t) } else { Item::Enum(t) }
            } else {
                b.declared_item(d)?
            };
            text::render_item(&item, &mut out, "");
        }
        Name::Element(d, i) => match &a.def(d).kind {
            DefKind::Struct(s) => {
                let Fields::Named(fs) = &s.fields else { return None };
                let (_, layout) = b.type_heading(d, &a.shown_name(d));
                let field = b.field_item(d, fs.get(i)?, layout.map(|l| l.offsets[i]));
                text::render_field(&field, &mut out, "");
            }
            DefKind::Enum(e) => text::render_variant(&b.variant_item(d, e.variants.get(i)?), &mut out, ""),
            _ => return None,
        },
        Name::Input(d, i) => {
            let p = a.def(d).as_flow()?.inputs.get(i)?;
            text::render_doc(&b.element_doc(p.span, NodeKind::Param), &mut out, "");
            b.binding(&mut out, d, &p.name, p.ty, Some(p.caller_clock()))?;
        }
        Name::Param(d, i) => {
            let p = a.def(d).as_fn()?.params.get(i)?;
            b.binding(&mut out, d, &p.name, p.ty, None)?;
        }
        Name::Local(d, id) => {
            let flow = a.plan(FlowId::decl(d));
            let body = flow.map(|f| &f.body).or_else(|| a.bodies.get(&d))?;
            let local = body.locals.get(id.0 as usize)?;
            let clock = if let Some(f) = flow {
                if let Some(i) = f.inputs.iter().position(|&input| input == id) {
                    let p = a.def(d).as_flow()?.inputs.get(i)?;
                    text::render_doc(&b.element_doc(p.span, NodeKind::Param), &mut out, "");
                }
                Some(*f.clocks.locals.get(&id)?)
            } else {
                None
            };
            b.binding(&mut out, d, &local.name, local.ty, clock)?;
        }
    }
    if out.ends_with('\n') {
        out.pop();
    }
    Some((at, out))
}

fn written(clock: Clock) -> bool {
    !matches!(clock, Clock::Ambient | Clock::Error)
}

impl Builder<'_> {
    fn binding(&self, out: &mut String, d: DefId, name: &str, ty: TyId, clock: Option<Clock>) -> Option<()> {
        if self.a.types.has_error(ty) || self.a.types.holds_infer_var(ty) {
            return None;
        }
        let t = self.ty(ty, self.a.def(d).generics());
        out.push_str(&format!("{name}: {t}"));
        if let Some(c) = clock
            && c != Clock::Const
        {
            if !written(c) {
                return None;
            }
            out.push_str(" at ");
            out.push_str(&c.written(self.a.def(d).name_span));
        }
        Some(())
    }
}
