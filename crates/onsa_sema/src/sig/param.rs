//! Metadata of a flow (`@latency`, §11.6) and its `param` inputs (`@param`, §11.7).

use super::*;
use onsa_syntax::ast::ExprId;

/// The value types of an input with `@param` (§11.7, S-87): the one list.
const PARAM_KINDS: [ParamKind; 9] = [
    ParamKind::Float(FloatKind::F32),
    ParamKind::Float(FloatKind::F64),
    ParamKind::Int(IntKind::I8),
    ParamKind::Int(IntKind::I16),
    ParamKind::Int(IntKind::I32),
    ParamKind::Int(IntKind::U8),
    ParamKind::Int(IntKind::U16),
    ParamKind::Int(IntKind::U32),
    ParamKind::Bool,
];

impl ParamKind {
    pub(super) fn ty(self) -> Ty {
        match self {
            ParamKind::Float(k) => Ty::Float(k),
            ParamKind::Int(k) => Ty::Int(k),
            ParamKind::Bool => Ty::Bool,
        }
    }
}

/// The kind of the value type `ty` of an input (an alias is lowered by
/// then), `None` of a type `@param` does not go on (E0809).
pub(crate) fn param_kind(ty: &Ty) -> Option<ParamKind> {
    PARAM_KINDS.into_iter().find(|k| k.ty() == *ty)
}

/// What a key of `@param` takes: a value of the input's type, a `Str`, or
/// one of the words listed.
#[derive(Clone, Copy)]
enum Takes {
    Number,
    Text,
    Word(&'static [&'static str]),
}

/// A key of `@param`: what it takes, whether an attribute needs it, and
/// whether a `Bool` input takes it.
struct Key {
    key: ParamKey,
    takes: Takes,
    required: bool,
    of_bool: bool,
}

impl ParamInfo {
    pub const LOG_SCALE: &'static str = "log";
}

const SCALES: &[&str] = &["linear", ParamInfo::LOG_SCALE];

/// The keys of `@param` (§11.7, a closed list): the one table.
const KEYS: [Key; 8] = [
    Key { key: ParamKey::Min, takes: Takes::Number, required: true, of_bool: false },
    Key { key: ParamKey::Max, takes: Takes::Number, required: true, of_bool: false },
    Key { key: ParamKey::Default, takes: Takes::Number, required: true, of_bool: true },
    Key { key: ParamKey::Step, takes: Takes::Number, required: false, of_bool: false },
    Key { key: ParamKey::Unit, takes: Takes::Text, required: false, of_bool: true },
    Key { key: ParamKey::Scale, takes: Takes::Word(SCALES), required: false, of_bool: false },
    Key { key: ParamKey::Label, takes: Takes::Text, required: false, of_bool: true },
    Key { key: ParamKey::Id, takes: Takes::Text, required: false, of_bool: true },
];

impl ParamKey {
    pub fn is_number(self) -> bool {
        KEYS.iter().any(|k| k.key == self && matches!(k.takes, Takes::Number))
    }
}

/// Text of a string literal with no hole, under parentheses (§11.7).
pub(crate) fn literal(ast: &Ast, e: ExprId) -> Option<String> {
    match &ast.expr(e).kind {
        ExprKind::Lit(Lit::Str(s)) => s.value(),
        _ => None,
    }
}

/// The candidate of the E0401 at an attribute value `e` of expected
/// type `ty` (§11.6–7, S-200): when the whole of `e` is a number literal
/// (under a prefix `-` and parentheses too, §3.1) of the other kind, the
/// literal of the kind of `ty` with the same value (`1` → `1.0`, `0x10` →
/// `16.0`, `2.00` → `2`), and none for a fraction, a value out of the
/// type, `-` on an unsigned type or `-0` on a float type. It replaces the
/// literal, keeping `-`.
pub(crate) fn candidate(ast: &Ast, e: ExprId, ty: &Ty) -> Option<(Span, Fix)> {
    let (lit, negative) = match &ast.expr(e).kind {
        ExprKind::Unary { op: UnOp::Neg, expr } => (*expr, true),
        _ => (e, false),
    };
    let text = match (&ast.expr(lit).kind, ty) {
        // `-0` is 0, and `-0.0` another value: no candidate.
        (ExprKind::Lit(Lit::Int { value, .. }), Ty::Float(_)) if *value != 0 || !negative => format!("{value}.0"),
        (ExprKind::Lit(Lit::Float { text }), Ty::Int(k)) if k.signed() || !negative => {
            let n = whole_value(text)?;
            k.in_range(if negative { -n } else { n }).then(|| n.to_string())?
        }
        _ => return None,
    };
    // In the parentheses written around the literal, which stay (§18.1).
    let at = ast.inside(lit);
    Some((ast.expr(e).span, Fix::replace(format!("write `{text}`"), at, text)))
}

/// The value of the float literal `text` when it is a whole number
/// (`2.00`, `1e3`), read exactly from its digits (no rounding makes
/// `2.0000000000000001` whole); `None` for one of more than 30 digits.
fn whole_value(text: &str) -> Option<i128> {
    let t = text.replace('_', "").to_ascii_lowercase();
    let (mantissa, exp) = match t.split_once('e') {
        Some((m, x)) => (m, x.parse::<i64>().ok()?),
        None => (t.as_str(), 0),
    };
    let (int, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = format!("{int}{frac}");
    let digits = digits.trim_start_matches('0');
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return digits.is_empty().then_some(0);
    }
    // The value is `digits` times ten to `shift`; the digits after the point are zeros.
    let shift = exp.checked_sub(frac.len() as i64)?;
    let kept = usize::try_from(digits.len() as i64 + shift.min(0)).ok()?;
    let zeros = usize::try_from(shift.max(0)).ok()?;
    if digits[kept..].bytes().any(|b| b != b'0') || zeros.saturating_add(kept) > 30 {
        return None;
    }
    format!("{}{}", &digits[..kept], "0".repeat(zeros)).parse().ok()
}

fn e0809(span: Span, msg: String) -> Diagnostic {
    Diagnostic::new(Stage::Flow, Code::E0809, span, msg)
}

/// Check the closed list and keep the keys in source order (§11.6–7).
fn keyed_args<'a>(
    attr: &'a Attr,
    names: &[&str],
    section: &str,
    seen: &mut [Option<Span>],
    errs: &mut Vec<Diagnostic>,
) -> Vec<(usize, &'a onsa_syntax::ast::Ident, ExprId)> {
    let name = &attr.name.name;
    let mut args = Vec::new();
    for arg in &attr.args {
        let AttrArg::Named { key, value } = arg else {
            errs.push(e0809(attr.span, format!("`@{name}` takes `key: value` pairs")));
            continue;
        };
        let Some(k) = names.iter().position(|&n| n == key.name) else {
            let msg = format!("unknown `@{name}` key `{}`; keys are {} ({section})", key.name, names.join(" "));
            errs.push(e0809(key.span, msg).with_found(key.name.clone()));
            continue;
        };
        if let Some(first) = seen[k] {
            let msg = format!("the `@{name}` key `{}` is written twice; a key is written once ({section})", key.name);
            errs.push(e0809(key.span, msg).with_note(first, "written first here"));
            continue;
        }
        seen[k] = Some(key.span);
        args.push((k, key, *value));
    }
    args
}

impl<'p> Sema<'p> {
    pub(super) fn lower_latency_attr(&mut self, cx: &Cx<'p>, flow: DefId, attr: &Attr) -> Option<LatencyMeta> {
        let names = ["samples", "seconds"];
        let mut errs = Vec::new();
        let args = keyed_args(attr, &names, "§11.6", &mut [None; 2], &mut errs);
        // S-1415: bare and empty declarations both lack a term.
        if attr.args.is_empty() {
            errs.push(e0809(attr.span, "`@latency` needs `samples` or `seconds` (§11.6)".into()));
        }
        if !errs.is_empty() || self.a.failed.contains_key(&flow) {
            errs.into_iter().for_each(|d| self.report(flow, d));
            return None;
        }
        let mut meta = LatencyMeta { samples: None, seconds: None };
        for (k, key, value) in args {
            let (term, ty) = match k {
                0 => (&mut meta.samples, Ty::Int(IntKind::U32)),
                _ => (&mut meta.seconds, Ty::Float(FloatKind::F32)),
            };
            let name = format!("__latency_{}", key.name);
            let ty = self.a.types.intern(ty);
            *term = Some(self.attr_value_def(cx, flow, name, AttrValue::Latency, value, ty));
        }
        Some(meta)
    }

    /// The metadata of the `@param` `attr` of an input of the flow `id`, of
    /// the clock `clock` and of the value type `ty` written at `ty_span`
    /// (§11.7), and its E0809s. An attribute with an E0809 is not read
    /// further and gives no metadata (§6.5): its values are no defs, so that
    /// no later stage reports them first. Missing keys are the last
    /// check, made only when the keys written have no E0809. Each value of
    /// a number or a text is a def of a `const` of its type, which the later
    /// stages check as an initializer (§11.7: the rules of a `const`).
    pub(super) fn lower_param_attr(
        &mut self,
        cx: &Cx<'p>,
        (id, input): (DefId, &str),
        attr: &Attr,
        clock: Clock,
        (ty, ty_span): (TyId, Span),
    ) -> Option<ParamMeta> {
        if clock != Clock::Param {
            self.report(id, e0809(attr.span, "`@param` goes on `param` inputs only (§11.7)".into()));
            return None;
        }
        // S-1121: a value type out of the list is the one E0809 of the attribute.
        let Some(kind) = param_kind(self.a.types.get(ty)) else {
            let d = self.wrong_param_type(ty, ty_span);
            self.report(id, d);
            return None;
        };
        let mut seen: [Option<Span>; KEYS.len()] = [None; KEYS.len()];
        let (mut errs, mut values) = (Vec::new(), Vec::new());
        let names = KEYS.each_ref().map(|k| k.key.name());
        for (k, key, value) in keyed_args(attr, &names, "§11.7", &mut seen, &mut errs) {
            if kind == ParamKind::Bool && !KEYS[k].of_bool {
                let of_bool: Vec<&str> = KEYS.iter().filter(|k| k.of_bool).map(|k| k.key.name()).collect();
                let msg = format!("a `Bool` input takes the `@param` keys {} alone (§11.7)", of_bool.join(" "));
                errs.push(e0809(key.span, msg).with_found(key.name.clone()));
                continue;
            }
            let text = literal(cx.ast, value);
            if let Takes::Word(words) = KEYS[k].takes
                && !text.as_deref().is_some_and(|t| words.contains(&t))
            {
                let listed: Vec<String> = words.iter().map(|c| format!("\"{c}\"")).collect();
                let msg = format!("`@param` `{}` must be {}", key.name, listed.join(" or "));
                errs.push(e0809(cx.ast.expr(value).span, msg));
                continue;
            }
            values.push((k, key.span, value, text));
        }
        if errs.is_empty() {
            let mut missing: Vec<_> = KEYS
                .iter()
                .zip(seen)
                .filter(|(k, s)| k.required && (kind != ParamKind::Bool || k.of_bool) && s.is_none())
                .map(|(k, _)| k.key)
                .collect();
            missing.sort_by_key(|&key| key != ParamKey::Default);
            if missing == [ParamKey::Default] {
                errs.push(e0809(attr.span, "`@param` needs the key `default` (§11.7)".into()));
            } else if let Some(last) = missing.pop() {
                let mut keys = missing.iter().map(|k| format!("`{}`", k.name())).collect::<Vec<_>>().join(", ");
                if !keys.is_empty() {
                    keys.push_str(" and ");
                }
                let msg = format!("`@param` of `{}` needs {keys}`{}`", self.a.display_type(ty), last.name());
                errs.push(e0809(attr.span, msg));
            }
        }
        // A flow cut by a syntax error or `@mem` is not checked further (§18.1).
        if !errs.is_empty() || self.a.failed.contains_key(&id) {
            errs.into_iter().for_each(|d| self.report(id, d));
            return None;
        }
        let values = values.into_iter().map(|(k, key_span, value, text)| {
            let ty = match KEYS[k].takes {
                Takes::Number => ty,
                Takes::Text => self.a.types.intern(Ty::Builtin(BuiltinTy::Str, Vec::new())),
                Takes::Word(_) => return ParamValue { key: KEYS[k].key, key_span, def: None, text },
            };
            let name = format!("__param_{input}_{}", KEYS[k].key.name());
            let def = self.attr_value_def(cx, id, name, AttrValue::Param(KEYS[k].key), value, ty);
            ParamValue { key: KEYS[k].key, key_span, def: Some(def), text }
        });
        Some(ParamMeta { kind, values: values.collect(), span: attr.span })
    }

    /// The def of an attribute value of the flow `flow`: a `const` of the type `ty`, of the flow's
    /// item and unit (§18.1), in the scope of its module.
    fn attr_value_def(
        &mut self,
        cx: &Cx<'p>,
        flow: DefId,
        name: String,
        of_attr: AttrValue,
        value: ExprId,
        ty: TyId,
    ) -> DefId {
        let span = cx.ast.expr(value).span;
        let kind = DefKind::Const(ConstDef {
            ty,
            ty_span: None,
            value: Some(value),
            int_value: None,
            param: None,
            of_attr: Some(of_attr),
            hot: false,
        });
        let (module, item) = (cx.m, self.a.def(flow).item);
        self.add_def(Def {
            name,
            module,
            vis: Vis::Priv,
            span,
            name_span: span,
            kind,
            item,
            owner: Some(flow),
            export: None,
        })
    }

    /// The E0809 of an input with `@param` whose value type `ty`, written at
    /// `span`, is not in the list (§11.7).
    pub(super) fn wrong_param_type(&mut self, ty: TyId, span: Span) -> Diagnostic {
        let listed: Vec<String> = PARAM_KINDS
            .iter()
            .map(|k| {
                let t = self.a.types.intern(k.ty());
                self.a.display_type(t)
            })
            .collect();
        let msg = format!(
            "`@param` goes on an input whose value type is one of {}; this one is `{}` (§11.7)",
            listed.join(" "),
            self.a.display_type(ty)
        );
        e0809(span, msg)
    }
}
