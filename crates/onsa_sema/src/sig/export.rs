//! Public field names and the types of an exported function and of an exported flow's `init`
//! inputs (§14.2, S-640, S-1124). The signal channels are §11.6's.

use super::*;
use crate::walk::Walk;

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

// C through C23 and C++ through C++23, including alternative tokens, fixed per edition (§14.2).
#[rustfmt::skip]
const KEYWORDS: &[&str] = &[
    "_Alignas", "_Alignof", "_Atomic", "_BitInt", "_Bool", "_Complex", "_Decimal128", "_Decimal32", "_Decimal64",
    "_Generic", "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local",
    "alignas", "alignof", "and", "and_eq", "asm", "auto", "bitand", "bitor", "bool", "break",
    "case", "catch", "char", "char8_t", "char16_t", "char32_t", "class", "co_await", "co_return", "co_yield",
    "compl", "concept", "const", "const_cast", "consteval", "constexpr", "constinit", "continue",
    "decltype", "default", "delete", "do", "double", "dynamic_cast", "else", "enum", "explicit", "export", "extern",
    "false", "float", "for", "friend", "goto", "if", "inline", "int", "long", "mutable", "namespace", "new",
    "noexcept", "not", "not_eq", "nullptr", "operator", "or", "or_eq", "private", "protected", "public",
    "register", "reinterpret_cast", "requires", "restrict", "return", "short", "signed", "sizeof", "static",
    "static_assert", "static_cast", "struct", "switch", "template", "this", "thread_local", "throw", "true", "try",
    "typedef", "typeid", "typename", "typeof", "typeof_unqual", "union", "unsigned", "using", "virtual", "void",
    "volatile", "wchar_t", "while", "xor", "xor_eq",
];

impl Sema<'_> {
    pub(super) fn check_exported_fields(&mut self, flow: DefId, out: Option<Span>) {
        let def = self.a.def(flow);
        if def.export.is_none() {
            return;
        }
        let Some(f) = def.as_flow() else { return };
        let message = "a public field of an exported flow cannot be a C or C++ keyword (§14.2)";
        if let Some(i) = f.inputs.iter().find(|i| KEYWORDS.contains(&i.name.as_str())) {
            let d = Diagnostic::new(Stage::Names, Code::E0320, i.name_span, message)
                .with_found(i.name.clone())
                .with_fix(Fix::replace("rename by the naming rule", i.name_span, format!("{}_", i.name)));
            self.report(flow, d);
        } else if let Some(span) = out
            && f.out_clock == Clock::SAMPLE
            && let Ty::Named(id, _) = self.a.types.get(f.out)
            && let Some(StructDef { fields: Fields::Named(fs), .. }) = self.a.def(*id).as_struct()
            && let Some(field) = fs.iter().find(|x| KEYWORDS.contains(&x.name.as_str()))
        {
            let d = Diagnostic::new(Stage::Types, Code::E0320, span, message)
                .with_rule(format!("rename the output field `{}`", field.name));
            self.report(flow, d);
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

    pub(super) fn check_exported_init(&mut self, flow: DefId, ty: TyId, span: Span) {
        if self.a.def(flow).export.is_some()
            && let Some(d) = error(self.a, ty, span, Place::Init)
        {
            self.report(flow, d);
        }
    }
}
