//! Public field names and the types of an exported function and of an exported flow's `init`
//! inputs (§14.2, S-640, S-1124). The signal channels are §11.6's.

use super::*;
use crate::walk::Walk;
use onsa_diag::C_KEYWORDS as KEYWORDS;

enum Crossing {
    Scalar,
    Span,
    Unit,
    Str,
    /// A Copy aggregate to come (S-1383), and a `Span` of one.
    Later,
    LaterSpan,
    Never,
    Error,
}

impl Analysis {
    /// The scalars of §11.6 and §14.2. A channel whose element is in error
    /// may be scalar (§18.1), an export with an error is not judged.
    pub(super) fn is_scalar(&self, t: TyId) -> bool {
        matches!(self.types.get(t), Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char)
    }
}

fn crossing(a: &Analysis, ty: TyId) -> Crossing {
    if a.types.has_error(ty) {
        return Crossing::Error;
    }
    let (t, span) = match a.types.get(ty) {
        Ty::Unit => return Crossing::Unit,
        Ty::Builtin(BuiltinTy::Str, _) => return Crossing::Str,
        Ty::Builtin(BuiltinTy::Span, args) => match args.as_slice() {
            [elem] => (*elem, true),
            _ => return Crossing::Error,
        },
        _ => (ty, false),
    };
    if a.is_scalar(t) {
        return if span { Crossing::Span } else { Crossing::Scalar };
    }
    if !matches!(a.types.get(t), Ty::Named(..) | Ty::Tuple(_) | Ty::Array(..))
        || crate::kind::not_copy(a, t).is_some()
        || crate::signal::holds_fn(a, t)
        || no_kind_argument(&crate::bounds::Bounds { a, generics: &[] }, t, false)
    {
        return Crossing::Never;
    }

    // A pointer is Copy but cannot cross, even inside an aggregate. Read
    // each type and declaration once, with arguments at the use (§4.4).
    let walk = Walk::new(a);
    let mut seen = HashSet::default();
    let mut decls = HashSet::default();
    let mut todo = vec![t];
    while let Some(part) = todo.pop() {
        if !seen.insert(part) {
            continue;
        }
        if a.types.has_error(part) {
            return Crossing::Error;
        }
        match a.types.get(part) {
            Ty::Builtin(BuiltinTy::Ptr, _) => return Crossing::Never,
            Ty::Named(d, args) => {
                todo.extend(args);
                if decls.insert(*d)
                    && let Some((held, _)) = walk.enter(*d, 0)
                {
                    todo.extend(held.parts());
                }
            }
            Ty::Tuple(ts) | Ty::Builtin(_, ts) => todo.extend(ts),
            Ty::Array(e, _) => todo.push(*e),
            _ => {}
        }
    }
    if span { Crossing::LaterSpan } else { Crossing::Later }
}

#[derive(Clone, Copy)]
enum Place {
    Argument(Mode),
    Result,
    Init,
}

fn error(a: &Analysis, ty: TyId, at: Span, place: Place) -> Option<Diagnostic> {
    let later = match (crossing(a, ty), place) {
        (Crossing::Error | Crossing::Scalar, _)
        | (Crossing::Span, Place::Argument(_))
        | (Crossing::Unit, Place::Result) => return None,
        (Crossing::Later, _)
        | (Crossing::LaterSpan, Place::Argument(_))
        | (Crossing::Str, Place::Argument(Mode::Borrow)) => true,
        _ => false,
    };
    let (stage, code, what, rule) = match place {
        Place::Argument(_) => {
            (Stage::Types, Code::E1012, "a function parameter", "pass the data in a `Span` of scalars")
        }
        Place::Result => (
            Stage::Types,
            Code::E1012,
            "a function result",
            "write the result to an `inout` parameter of type `Span` of scalars",
        ),
        Place::Init => {
            (Stage::Flow, Code::E0810, "an `init` input", "split the value into separate scalar inputs at `init`")
        }
    };
    let shown = a.display_type(ty);
    Some(if later {
        Feature::ExportAggregate.diagnostic(stage, at, &[&shown, what]).with_rule(rule)
    } else {
        Diagnostic::new(stage, code, at, format!("`{shown}` cannot be exported as {what} (§14.2)"))
    })
}

impl Sema<'_> {
    // SPEC-GAP(S-1509): save these errors for audition without failing the declaration.
    // No command names a flow of std, whose analysis is read back without them.
    pub(super) fn flow_export_error(&mut self, flow: DefId, d: Diagnostic) -> bool {
        let def = self.a.def(flow);
        if def.export.is_some() {
            self.report(flow, d);
            return true;
        }
        if !self.a.modules.is_std(def.module) {
            self.a.export_errors.entry(flow).or_default().push(d);
        }
        false
    }

    // Visit fields in declaration order, opening each shared shape only once.
    fn keyword_field(&self, ty: TyId) -> Option<&FieldDef> {
        let mut seen = HashSet::default();
        let mut stack = vec![(ty, None::<&FieldDef>)];
        while let Some((t, field)) = stack.pop() {
            if field.is_some_and(|f| KEYWORDS.contains(f.name.as_str())) {
                return field;
            }
            if !seen.insert(t) {
                continue;
            }
            let Some(Ok(shape)) = self.a.knobs.get(&t) else { continue };
            match &shape.kind {
                KnobKind::Array(elem, _) => stack.push((*elem, None)),
                KnobKind::Struct(id, ts) => {
                    let Fields::Named(fs) = &self.a.def(*id).as_struct().unwrap().fields else { unreachable!() };
                    stack.extend(ts.iter().zip(fs).rev().map(|(&t, f)| (t, Some(f))));
                }
                _ => {}
            }
        }
        None
    }

    pub(super) fn check_export_fields(&mut self, flow: DefId, out: Option<Span>) {
        let def = self.a.def(flow);
        let Some(f) = def.as_flow() else { return };
        let message = "a public field of an exported flow cannot be a C or C++ keyword (§14.2)";
        let is_keyword = |name: &str| KEYWORDS.contains(&name);
        if let Some(i) = f.inputs.iter().find(|i| is_keyword(&i.name)) {
            let d = Diagnostic::new(Stage::Names, Code::E0320, i.name_span, message)
                .with_found(i.name.clone())
                .with_fix(Fix::replace("rename by the naming rule", i.name_span, format!("{}_", i.name)));
            self.flow_export_error(flow, d);
        } else if let Some((i, field)) = f
            .inputs
            .iter()
            .filter(|i| i.clock == Clock::Param)
            .find_map(|i| self.keyword_field(i.ty).map(|field| (i, field)))
        {
            // SPEC-GAP(S-1622): no rename candidate for a field of the input.
            let d = Diagnostic::new(Stage::Types, Code::E0320, i.name_span, message)
                .with_note(field.span, format!("rename the field `{}`", field.name));
            self.flow_export_error(flow, d);
        } else if let Some(span) = out
            && f.out_clock == Clock::SAMPLE
            && let Ty::Named(id, _) = self.a.types.get(f.out)
            && let Some(StructDef { fields: Fields::Named(fs), .. }) = self.a.def(*id).as_struct()
            && let names =
                fs.iter().filter(|x| is_keyword(&x.name)).map(|x| format!("`{}`", x.name)).collect::<Vec<_>>()
            && !names.is_empty()
        {
            let s = if names.len() == 1 { "" } else { "s" };
            let d = Diagnostic::new(Stage::Types, Code::E0320, span, message)
                .with_rule(format!("rename the output field{s} {}", names.join(", ")));
            self.flow_export_error(flow, d);
        }
    }

    pub(super) fn check_exported_fns(&mut self) {
        for id in self.a.new_defs() {
            let def = self.a.def(id);
            if def.export.is_none() || self.a.heading_failed(id) {
                continue;
            }
            let (Some(fd), Some(item), Some(module)) = (def.as_fn(), def.item, self.module(def.module)) else {
                continue;
            };
            let ast = &module.parsed.ast;
            let ItemKind::Fn(f) = decls::item_kind(&ast.item(item).kind) else { continue };
            if let Some(g) = fd.generics.iter().find(|g| !matches!(g.kind, GenericKind::Effect)) {
                let at = module
                    .tree
                    .as_ref()
                    .and_then(|tree| {
                        let list = tree.cst.covering_node_of(g.span, onsa_syntax::cst::NodeKind::GenericParams)?;
                        Some(tree.cst.span(list))
                    })
                    .unwrap_or(g.span);
                let d = Diagnostic::new(Stage::Types, Code::E1012, at, "a generic function cannot be exported (§14.2)");
                self.report(id, d.with_rule("export a function with concrete types that calls the generic function"));
                continue;
            }
            let params = f.params.iter().filter(|p| !matches!(p.name, ParamName::SelfParam(_)));
            let args = params
                .zip(&fd.params)
                .filter_map(|(p, sig)| Some((sig.ty, ast.ty(p.ty?).span, Place::Argument(sig.mode))));
            let result = fd.ret_span.map(|at| (fd.ret, at, Place::Result));
            let errors: Vec<_> =
                args.chain(result).filter_map(|(ty, at, place)| error(self.a, ty, at, place)).collect();
            for d in errors {
                self.report(id, d);
            }
        }
    }

    pub(super) fn check_export_init(&mut self, flow: DefId, ty: TyId, span: Span) {
        if let Some(d) = error(self.a, ty, span, Place::Init) {
            self.flow_export_error(flow, d);
        }
    }
}
