//! The kinds of the names of a body (§15.1, §7, S-103, S-713, S-719,
//! S-721): the E0308 of a name the walk finds at a place that does not take
//! its kind (the error is [`ResolveError::Kind`], the one wording of it, which
//! the types of a signature give too), of a method named through its type,
//! of a `.` after a name that is no namespace, and the E0020 of a constant
//! called (the row `value_call`).

use onsa_diag::unsupported::Feature;
use onsa_diag::{Code, Diagnostic, Edit, Fix, Span, Stage};
use onsa_syntax::ast::{CallKind, ExprId, ExprKind, Lit};
use onsa_syntax::foreign::{self, RowId};

use super::paths::{Names, Place};
use super::{Fail, Walker};
use crate::def::{Bound, Declared, DefKind, TRAITS};
use crate::names::{BuiltinMember, PathEnd};
use crate::resolve::{Builtin, Callee, Entity, NameKind, ResolveError, no_members};
use crate::traits::member_rep;

/// What the place of a value takes, in the words of its E0308.
const A_VALUE: &str = "a value";

/// What a path of a pattern or a struct literal names (§7, §15.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Want {
    /// A struct literal and a struct pattern.
    Type,
    /// The path of a pattern with nothing after it.
    VariantOrConstant,
    /// The path of a pattern with fields after it (`Some(x)`): a constant
    /// takes none (`LIMIT(y)`, §7, S-931).
    Variant,
}

impl Walker<'_> {
    /// E0308 for a `.` after a name of the kind `kind`, neither a value nor
    /// a namespace (a trait, a kind constraint, a handler; §15.1, S-713 (e),
    /// S-719, S-721), with no candidate; after a trait or a kind constraint
    /// (`entity`), a note shows where an associated function is named, and
    /// the method form only of a member of the trait that takes `self`
    /// (`Show`, which has none, shows an interpolation; S-1014).
    pub(super) fn no_namespace(&self, n: Names, kind: NameKind, entity: Entity) -> Diagnostic {
        let (name, member) = (n.segs[n.segs.len() - 2], n.last());
        let span = n.span(self.ast);
        let d = no_members(&name.name, kind, span).with_found(self.src(span));
        if !matches!(kind, NameKind::Trait | NameKind::KindConstraint | NameKind::Escape) {
            return d;
        }
        let bound = match entity {
            Entity::Builtin(Builtin::Trait(row)) => TRAITS[row as usize].1,
            _ => None,
        };
        // A trait declared, whose members are not read (§18.1): whether
        // `member` is one is not known.
        let declared =
            matches!(entity, Entity::Def(t) if matches!(self.a.def(t).kind, DefKind::Unsupported(Declared::Trait)));
        const NAMED: &str = "an associated function or constant is named after a type (`F32.from_bits(b)`, §6.6)";
        // The method form of a member that takes `self` alone (`Float.PI`, `Default.default` are none).
        let method =
            |b| crate::traits::member(self.a, &[b], &member.name).and_then(|d| self.a.def(d).as_fn()?.self_mode);
        let note = match bound {
            Some(b) if method(b).is_some() => {
                format!("a method is called on a value (`x.{}()`), and {NAMED}", member.name)
            }
            Some(b) if member_rep(&[b], &member.name).is_some() => {
                format!("`{}` is no method; {NAMED}", member.name)
            }
            Some(Bound::Show) => format!(
                "`{}` has no members: a value is shown by an interpolation, `\"{{x}}\"` (§2.4, §6.3)",
                name.name
            ),
            _ if declared => NAMED.to_string(),
            _ => format!("`{}` is no member of `{}`; {NAMED}", member.name, name.name),
        };
        d.with_note(name.span, note)
    }

    /// E0308 when the name `n` of the kind `kind` is no value at the place
    /// of a value, and neither a value nor a flow at the callee of a call
    /// (the call of a flow is the E0811 of `flow.rs` in a flow body, the
    /// E0821 outside); the callee of an instance is `flow.rs`'s.
    pub(super) fn kind_fail(&self, kind: NameKind, n: Names, place: Place) -> Option<Fail> {
        let want = match place {
            Place::Value | Place::DotCallee(_) => A_VALUE,
            Place::Callee(call) => match kind.at_callee(self.bang(call)) {
                Callee::Called | Callee::Flow | Callee::NoFunction => return None,
                Callee::Value => return self.value_called(n, call),
                Callee::NoValue => "a function",
            },
            Place::Instance(_) | Place::TypeOrValue => return None,
        };
        (!kind.is_value()).then(|| self.kind_error(kind, n, want))
    }

    /// E0308 for the name `n` of the kind `kind`, at a place that takes
    /// `want` (§15.1).
    fn kind_error(&self, kind: NameKind, n: Names, want: &'static str) -> Fail {
        let span = n.span(self.ast);
        let shown = self.src(span);
        let d = ResolveError::Kind { shown: shown.clone(), span, kind, want }.into_diagnostic();
        // A flow at the place of a value (`lp.(x)`, `lp[F32](x)`), no
        // constant: how a flow is used there instead (§15.1, S-816, S-822, R-422).
        Fail::Report(match (kind, want == A_VALUE && !self.in_const, self.flow) {
            (NameKind::Flow, true, true) => {
                d.with_rule(format!("in a flow body, a flow is called as an instance, `{shown}~(…)` (§11.5)"))
            }
            (NameKind::Flow, true, false) => d.with_rule(format!(
                "outside a flow body, a flow is used through the functions of its namespace (`{shown}.init`, \
                 `{shown}.process`, §11.6)"
            )),
            _ => d,
        })
    }

    /// The error of a method `cur` named through its type at `place` (§15.1,
    /// [`Self::method_at`]): `P.get(p)`, `let f = P.get` (S-205), `P.get~(p)`.
    pub(super) fn method_form(&self, cur: Entity, n: Names, place: Place) -> Option<Fail> {
        let bang = PathEnd::Entity(cur).method(self.a)?;
        Some(Fail::Report(self.method_at(place, n, bang)))
    }

    /// E0308 for a method `n` named through its type at `place`: at the
    /// callee of a call (with the candidate of [`Self::method_call`]), at
    /// the place of a value (where it is no value) and in the `[…]` of
    /// `p.m[P.get](1)` (no type and no value either); at the callee of an
    /// instance (in a flow body), the E0812 of `flow.rs` (S-814).
    fn method_at(&self, place: Place, n: Names, bang: bool) -> Diagnostic {
        match place {
            // S-1103: `P.get!(p)` in a flow body is the E0806 of its `!` (S-811:
            // before the E0308 of §15.1), with no candidate: the one that takes the
            // `!` off leaves the E0308.
            Place::Callee(call) if self.flow && self.bang(call) => {
                let span = self.ast.expr(call).span;
                self.bang_in_flow(call).with_found(self.src(span))
            }
            Place::Callee(call) => self.method_call(Some(call), n, bang),
            Place::Instance(call) => self.tilde_on_method(call, n.segs),
            Place::Value | Place::DotCallee(_) | Place::TypeOrValue => self.method_call(None, n, bang),
        }
    }

    /// The error of the last name of `n` after the builtin type `of`: a
    /// method of its table called in the function form (`Option.unwrap(o)`)
    /// or named as a value (`Option.unwrap`), E0308 (§6.1, §15.1). Of std's
    /// members (`Str.len(s)`, `F32.PI()`), as of a user type's.
    pub(super) fn builtin_called(&self, of: Entity, n: Names, place: Place) -> Option<Fail> {
        Some(Fail::Report(match crate::names::builtin_member(self.a, of, &n.last().name)? {
            BuiltinMember::Method { bang } => self.method_at(place, n, bang),
            BuiltinMember::Missing { feature } => self.missing_name(feature, n),
        }))
    }

    /// E0200 for the name `n` of a builtin type this version has not, as
    /// written (R-294).
    pub(super) fn missing_name(&self, feature: Feature, n: Names) -> Diagnostic {
        let (span, shown) = (n.span(self.ast), n.dotted());
        feature.diagnostic(Stage::Names, span, &[&shown]).with_found(shown)
    }

    /// E0020 for the value `n` called as `x(...)` ([`value_called`],
    /// [`Self::call_form`]).
    pub(super) fn value_called(&self, n: Names, call: ExprId) -> Option<Fail> {
        let span = n.span(self.ast);
        // After the type arguments of the callee (`K::[I32].(1)`).
        let at = match self.ast.expr(call).kind {
            ExprKind::Call { callee, .. } => self.ast.expr(callee).span,
            _ => span,
        };
        self.call_form(RowId::ValueCall, span, value_call_fix(at)).map(Fail::Report)
    }

    /// Whether the call `call` is `f!(x)`.
    pub(super) fn bang(&self, call: ExprId) -> bool {
        matches!(self.ast.expr(call).kind, ExprKind::Call { kind: CallKind::Bang, .. })
    }

    /// E0308 for the method `n` named through its type (§15.1), at the
    /// callee of `call` or as a value (none). The candidate calls it on the
    /// first argument (`p.get()`, `b.m!(x)` for an `inout self` method, with
    /// the `!` added or taken off as the receiver is declared); none with no
    /// argument, no call, or type arguments in the chain (`Pr::[U8].first`),
    /// and none of an `inout self` method in a flow body, whose `!` is its
    /// E0806 (§11.2, S-811).
    fn method_call(&self, call: Option<ExprId>, n: Names, bang: bool) -> Diagnostic {
        let (span, name) = (n.span(self.ast), &n.last().name);
        let d = method_named(n.dotted(), name, span);
        let ast = self.ast;
        let Some(call) = call.filter(|_| self.listed.is_empty() && !(self.flow && bang)) else { return d };
        let ExprKind::Call { args, kind, .. } = &ast.expr(call).kind else { return d };
        let Some((first, rest)) = args.split_first() else { return d };
        let recv = self.src(ast.expr(first.expr).span);
        // What `.` follows with the same reading (a number literal does not:
        // `1.len` is no name after it), parentheses too.
        let postfix = ast.parenthesized(first.expr)
            || matches!(
                ast.expr(first.expr).kind,
                ExprKind::Lit(Lit::Str(_) | Lit::Char(_) | Lit::Bool(_))
                    | ExprKind::Path(_)
                    | ExprKind::Tuple(_)
                    | ExprKind::Array(_)
                    | ExprKind::Call { .. }
                    | ExprKind::Field { .. }
                    | ExprKind::TupleIndex { .. }
                    | ExprKind::Index { .. }
            );
        let recv = if postfix { recv } else { format!("({recv})") };
        // The type becomes the receiver, and the first argument goes (the
        // edits change only what changes, §18.1, S-251).
        // The type in its parentheses, which stay around the receiver (§3.1:
        // `(p).get()` is no path of names).
        let ty = n.first(n.segs.len() - 1);
        let ty = ty.node().map_or_else(|| ty.span(ast), |e| ast.inside(e));
        let last = n.last().span;
        // Up to the next argument, or to the `)` past a trailing `,`.
        let end = rest.first().map_or(ast.token(call).end - 1, |a| a.span.start);
        // A receiver that starts with the type (`P.new(x)` of `P.get(P.new(x))`)
        // keeps it.
        let kept =
            recv.strip_prefix(&self.src(ty)).filter(|r| !r.starts_with(|c: char| c.is_alphanumeric() || c == '_'));
        let mut edits = vec![Edit::replace(Span::new(span.file, first.span.start, end), "")];
        match kept {
            Some("") => {}
            Some(r) => edits.push(Edit::replace(Span { start: ty.end, ..ty }, r)),
            None => edits.push(Edit::replace(ty, recv)),
        }
        match (bang, *kind == CallKind::Bang) {
            (true, false) => edits.push(Edit::replace(Span::new(span.file, last.end, last.end), "!")),
            (false, true) => edits.push(Edit::replace(Span::new(span.file, last.end, last.end + 1), "")),
            _ => {}
        }
        // The title is one line: the receiver may span lines (§18.1).
        d.with_fix(Fix::new(format!("call `{name}` on the first argument"), edits))
    }

    /// E0308 when the name `n` of the kind `kind` is not what a path of a
    /// pattern or a struct literal takes (`want`).
    pub(super) fn want(&self, kind: NameKind, n: Names, want: Want) -> Option<Fail> {
        let (takes, noun) = match want {
            Want::Type => (kind == NameKind::Type, "a type"),
            Want::VariantOrConstant => {
                (matches!(kind, NameKind::Variant | NameKind::Constant), "a variant or a constant")
            }
            Want::Variant => (kind == NameKind::Variant, "a variant"),
        };
        (!takes).then(|| self.kind_error(kind, n, noun))
    }
}

/// The candidate of the E0020 of a value at `span` called as `x(...)`: `.(`.
pub(super) fn value_call_fix(span: Span) -> Fix {
    Fix::new(foreign::CALL_WITH_DOT, vec![Edit::replace(Span { start: span.end, ..span }, ".")])
}

/// The note that a method is no value (§6.1, S-205).
pub(crate) const METHOD_IS_CALLED: &str = "a method is only called, on a value; it is no value of its own (§6.1)";

/// E0308 for the method `shown`, whose name is `name`, named through its
/// type at `span` (§15.1), with no candidate; a note says that a method is
/// only called (§6.1, S-205).
pub(crate) fn method_named(shown: String, name: &str, span: Span) -> Diagnostic {
    let msg = format!("`{shown}` is a method, which is called on a value (`value.{name}(…)`, §6.2, §15.1)");
    Diagnostic::new(Stage::Names, Code::E0308, span, msg).with_found(shown).with_rule(METHOD_IS_CALLED)
}
