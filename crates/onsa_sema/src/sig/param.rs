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

/// The scalar kind of a knob, after lowering aliases (§11.7).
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

impl ParamKey {
    pub const LOG_SCALE: &'static str = "log";
}

const SCALES: &[&str] = &["linear", ParamKey::LOG_SCALE];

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
            let mut d = e0809(key.span, msg).with_found(key.name.clone());
            if name == onsa_syntax::attrs::PARAM && key.name == "group" {
                d = d.with_rule("group knobs by placing their fields in a struct (§11.7)");
            }
            errs.push(d);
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
    pub(super) fn lower_latency_attr(&mut self, flow: DefId, attr: &Attr) -> Option<LatencyMeta> {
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
        for (i, (k, _, value)) in args.into_iter().enumerate() {
            let (term, ty) = match k {
                0 => (&mut meta.samples, Ty::Int(IntKind::U32)),
                _ => (&mut meta.seconds, Ty::Float(FloatKind::F32)),
            };
            let ty = self.a.types.intern(ty);
            *term = Some(self.attr_value_def((flow, attr.span, i), AttrValue::Latency, value, ty));
        }
        Some(meta)
    }

    /// The metadata of the `@param` `attr` of an input of the flow `id`, of
    /// the clock `clock` and of the value type `ty` written at `ty_span`
    /// (§11.7), and its E0809s. An attribute with an E0809 is not read
    /// further and gives no metadata (§6.5): its values have no initializer, so that
    /// no later stage reports them first. Missing keys are the last
    /// check, made only when the keys written have no E0809. Each value of
    /// a number or a text is a def of a `const` of its type, which the later
    /// stages check as an initializer (§11.7: the rules of a `const`).
    pub(super) fn lower_param_attr(
        &mut self,
        cx: &Cx<'p>,
        attr: &Attr,
        clock: Clock,
        (ty, ty_span): (TyId, Span),
    ) -> Option<ParamMeta> {
        let id = cx.def;
        if clock != Clock::Param {
            self.report(id, e0809(attr.span, "`@param` goes on `param` inputs only (§11.7)".into()));
            return None;
        }
        // S-1121: a value type out of the list is the one E0809 of the attribute.
        let (kind, group) = self.param_type(cx, ty, ty_span, KnobUse::Input)?;
        let values = self.param_values(cx, attr, Some(ty), kind, ParamPlace::Input { group })?;
        self.check_param_text(&values, ParamPlace::Input { group });
        Some(ParamMeta { kind, values, span: attr.span })
    }

    fn param_values(
        &mut self,
        cx: &Cx<'p>,
        attr: &Attr,
        ty: Option<TyId>,
        kind: Option<ParamKind>,
        place: ParamPlace,
    ) -> Option<Vec<ParamValue>> {
        let flow = matches!(place, ParamPlace::Input { .. });
        let required_default = matches!(place, ParamPlace::Input { group: false });
        let id = cx.def;
        let accepts = |k: &Key| match kind {
            Some(ParamKind::Bool) => k.of_bool,
            Some(_) => true,
            None => matches!(k.key, ParamKey::Label | ParamKey::Id) || ty.is_some() && k.key == ParamKey::Default,
        };
        let mut seen: [Option<Span>; KEYS.len()] = [None; KEYS.len()];
        let (mut errs, mut values) = (Vec::new(), Vec::new());
        let names = KEYS.each_ref().map(|k| k.key.name());
        for (k, key, value) in keyed_args(attr, &names, "§11.7", &mut seen, &mut errs) {
            if !accepts(&KEYS[k]) {
                let of_bool: Vec<&str> = KEYS.iter().filter(|k| accepts(k)).map(|k| k.key.name()).collect();
                let place = if flow && kind.is_some() { "a `Bool` input" } else { "this declaration" };
                let msg = format!("{place} takes the `@param` keys {} alone (§11.7)", of_bool.join(" "));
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
                .filter(|(k, s)| {
                    k.required && accepts(k) && (required_default || k.key != ParamKey::Default) && s.is_none()
                })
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
                let msg = format!("`@param` of `{}` needs {keys}`{}`", self.a.display_type(ty.unwrap()), last.name());
                errs.push(e0809(attr.span, msg));
            }
        }
        // A flow cut by a syntax error or `@mem` is not checked further (§18.1).
        if attr.args.is_empty() && errs.is_empty() {
            errs.push(e0809(attr.span, "`@param` needs at least one key (§11.7)".into()));
        }
        if !flow && !errs.is_empty() {
            self.a.diagnostics.extend(errs);
            return None;
        }
        if !errs.is_empty() || flow && self.a.failed.contains_key(&id) {
            errs.into_iter().for_each(|d| self.report(id, d));
            return None;
        }
        let values = values.into_iter().enumerate().map(|(i, (k, key_span, value, text))| {
            let key = KEYS[k].key;
            let mut of = AttrValue::Param(key);
            let ty = match KEYS[k].takes {
                Takes::Number if key == ParamKey::Default => ty.unwrap(),
                Takes::Number => self.a.types.intern(kind.unwrap().ty()),
                Takes::Text if ty.is_none() && key == ParamKey::Id => {
                    of = AttrValue::VariantId;
                    self.a.types.intern(Ty::Int(IntKind::U32))
                }
                Takes::Text => self.a.types.intern(Ty::Builtin(BuiltinTy::Str, Vec::new())),
                Takes::Word(_) => return ParamValue { key: KEYS[k].key, key_span, def: None, text },
            };
            let def = self.attr_value_def((id, attr.span, i), of, value, ty);
            ParamValue { key: KEYS[k].key, key_span, def: Some(def), text }
        });
        Some(values.collect())
    }

    /// Walk the written declarations, even failed headings, before any checks of
    /// the attributes. Keep the old order of constants: flows, then members.
    /// Words such as `scale` never had constants, so reserve them after both.
    pub(super) fn reserve_attr_values(&mut self) {
        let (mut flows, mut members, mut words) = (Vec::new(), Vec::new(), Vec::new());
        for owner in self.a.new_defs() {
            let d = self.a.def(owner);
            if d.owner.is_some() {
                continue;
            }
            let (Some(item), Some(module)) = (d.item, self.module(d.module)) else { continue };
            let ast = &module.parsed.ast;
            let item = ast.item(item);
            let mut reserve = |attrs: &[Attr], input: Option<&str>, flow: bool| {
                let kind = if input.is_some() { onsa_syntax::attrs::PARAM } else { onsa_syntax::attrs::LATENCY };
                for (a, attr) in attrs.iter().filter(|a| a.name.name == kind).enumerate() {
                    for (i, arg) in attr.args.iter().enumerate() {
                        let (key, span) = match arg {
                            AttrArg::Named { key, value } => (key.name.as_str(), ast.expr(*value).span),
                            _ => ("", attr.span),
                        };
                        let name = match input {
                            // Bound copies of a long input name even on arbitrarily many bad arguments.
                            Some(n) if a == 0 && i < KEYS.len() => format!("__param_{n}_{key}"),
                            Some(_) => String::new(),
                            None => format!("__latency_{key}"),
                        };
                        let word = |k: &Key| k.key.name() == key && matches!(k.takes, Takes::Word(_));
                        let slots = if input.is_some() && KEYS.iter().any(word) {
                            &mut words
                        } else if flow {
                            &mut flows
                        } else {
                            &mut members
                        };
                        slots.push(((owner, attr.span, i), name, span));
                    }
                }
            };
            match item_kind(&item.kind) {
                ItemKind::Flow(f) => {
                    reserve(&item.attrs, None, true);
                    for p in &f.params {
                        let name = match &p.name {
                            ParamName::Ident(n) => n.name.as_str(),
                            _ => "_",
                        };
                        reserve(&p.attrs, Some(name), true);
                    }
                }
                ItemKind::Struct(s) => {
                    for f in &s.fields {
                        reserve(&f.attrs, Some(&f.name.name), false);
                    }
                }
                ItemKind::Enum(e) => {
                    for v in &e.variants {
                        reserve(&v.attrs, Some(&v.name.name), false);
                    }
                }
                _ => {}
            }
        }
        for (slot, name, span) in flows.into_iter().chain(members).chain(words) {
            let owner = slot.0;
            let kind = DefKind::Const(ConstDef {
                ty: self.a.types.error(),
                ty_span: None,
                value: None,
                int_value: None,
                param: None,
                of_attr: Some(AttrValue::Reserved),
                hot: false,
            });
            let d = self.a.def(owner);
            let id = self.add_def(Def {
                name,
                module: d.module,
                vis: Vis::Priv,
                span,
                name_span: span,
                kind,
                item: d.item,
                owner: Some(owner),
                export: None,
            });
            self.attr_slots.insert(slot, id);
        }
    }

    /// Only a complete, accepted argument list reaches here, in source order.
    fn attr_value_def(&mut self, slot: (DefId, Span, usize), of_attr: AttrValue, value: ExprId, ty: TyId) -> DefId {
        let id = self.attr_slots[&slot];
        let DefKind::Const(c) = &mut self.a.defs[id.0 as usize].kind else { unreachable!() };
        c.ty = ty;
        c.value = Some(value);
        c.of_attr = Some(of_attr);
        id
    }
}

fn param(attrs: &[Attr]) -> Option<&Attr> {
    Attr::find(attrs, onsa_syntax::attrs::PARAM)
}

#[derive(Clone, Copy)]
enum ParamPlace {
    Input { group: bool },
    Field { group: bool },
    Variant,
}

pub(super) enum KnobUse {
    Input,
    Audition,
    Field(Span),
}

impl KnobNeeds {
    pub(super) fn under<K>(mut self, meta: Option<&ParamMeta<K>>) -> Self {
        if let Some(m) = meta {
            // An accepted numeric attribute always has both endpoints.
            self.range &= !m.values.iter().any(|v| v.key == ParamKey::Min);
            self.default &= !m.values.iter().any(|v| v.key == ParamKey::Default);
        }
        self
    }
}

impl<'p> Sema<'p> {
    /// Use the dependency order of wellformed so even a later declaration's
    /// attributes are settled before a containing type reads its shape.
    pub(super) fn member_params(&mut self, ordered: Vec<DefId>) {
        for id in ordered {
            let def = self.a.def(id);
            if def.owner.is_some() || !matches!(def.kind, DefKind::Struct(_) | DefKind::Enum(_)) {
                continue;
            }
            let (Some(item), Some(cx)) = (def.item, self.cx_for(id, vec![], None)) else { continue };
            match &cx.ast.item(item).kind {
                ItemKind::Struct(s) => {
                    for (i, f) in s.fields.iter().enumerate() {
                        let Some(attr) = param(&f.attrs) else { continue };
                        let Fields::Named(fs) = &self.a.def(id).as_struct().unwrap().fields else { continue };
                        let Some(field) = fs.get(i) else { continue };
                        let meta = self.member_param(&cx, attr, Some((field.ty, field.ty_span, f.vis)));
                        let owner = &mut self.a.defs[id.0 as usize].kind;
                        if let DefKind::Struct(StructDef { fields: Fields::Named(fs), .. }) = owner {
                            fs[i].param = meta;
                        }
                    }
                }
                ItemKind::Enum(e) => {
                    let Some(first) = e.variants.iter().find_map(|v| param(&v.attrs)) else { continue };
                    let (mut written, mut missing) = (None, None);
                    for (i, v) in e.variants.iter().enumerate() {
                        let a = param(&v.attrs);
                        let has_id = a
                            .into_iter()
                            .flat_map(|a| &a.args)
                            .any(|arg| matches!(arg, AttrArg::Named { key, .. } if key.name == ParamKey::Id.name()));
                        let slot = if has_id { &mut written } else { &mut missing };
                        slot.get_or_insert(v.name.span);
                        let Some(attr) = a else { continue };
                        let meta = self.member_param(&cx, attr, None);
                        if let DefKind::Enum(ed) = &mut self.a.defs[id.0 as usize].kind {
                            ed.variants[i].param = meta;
                        }
                    }
                    let mut d = if !e.generics.is_empty() {
                        continue;
                    } else if !self.ordinal(id) {
                        self.unread_knobs.insert(id);
                        e0809(first.span, "an enum with `@param` must derive `Ordinal` (§11.7)".into())
                    } else if let Some((at, other)) = missing.zip(written) {
                        e0809(at, "write `id` on every variant or none (§11.7)".into())
                            .with_note(other, "this variant has an ID")
                    } else {
                        continue;
                    };
                    d.unit_start = Some(e.name.span.start);
                    self.report(id, d);
                }
                _ => {}
            }
        }
    }

    fn ordinal(&self, id: DefId) -> bool {
        self.a.def(id).derives().is_some_and(|ds| ds.contains(&Derive::Ordinal))
    }

    fn member_param(
        &mut self,
        cx: &Cx<'p>,
        attr: &Attr,
        field: Option<(TyId, Span, Vis)>,
    ) -> Option<Box<ParamMeta<Option<ParamKind>>>> {
        let id = cx.def;
        // SPEC-GAP(S-1624): do not look inside a generic declaration's attribute.
        if !self.a.def(id).generics().is_empty() {
            self.unread_knobs.insert(id);
            self.report_mod(Feature::MemberParam.diagnostic(Stage::Names, attr.span, &[]));
            return None;
        }
        let (mut kind, mut group) = (None, false);
        if let Some((ty, span, vis)) = field {
            if vis == Vis::Priv {
                self.unread_knobs.insert(id);
                self.report_mod(e0809(attr.span, "a private field cannot take `@param` (§11.7)".into()));
                return None;
            }
            let Some(shape) = self.param_type(cx, ty, span, KnobUse::Field(attr.span)) else {
                self.unread_knobs.insert(id);
                return None;
            };
            (kind, group) = shape;
        }
        // Bad keys or values leave the shape readable at independent uses (§18.1).
        let place = if field.is_some() { ParamPlace::Field { group } } else { ParamPlace::Variant };
        let values = self.param_values(cx, attr, field.map(|f| f.0), kind, place)?;
        self.check_param_text(&values, place);
        Some(Box::new(ParamMeta { kind, values, span: attr.span }))
    }

    /// The one type test and diagnostic for §11.7.
    pub(super) fn param_type(
        &mut self,
        cx: &Cx<'p>,
        ty: TyId,
        span: Span,
        place: KnobUse,
    ) -> Option<(Option<ParamKind>, bool)> {
        self.ensure_knob(ty);
        let mut shape = self.a.knobs[&ty].as_ref();
        while let Ok(KnobShape { kind: KnobKind::Array(t, _), .. }) = shape {
            shape = self.a.knobs[t].as_ref();
        }
        match shape {
            Ok(KnobShape { kind: KnobKind::Leaf(k), .. }) => Some((Some(*k), false)),
            Ok(s) => Some((None, matches!(s.kind, KnobKind::Struct(..)))),
            Err(KnobError::Unread) => None,
            other => {
                let msg = format!("`{}` cannot be used as a knob here (§11.7)", self.a.display_type(ty));
                let mut d = e0809(span, msg);
                if let KnobUse::Field(at) = place {
                    d.unit_start = Some(at.start);
                }
                if let KnobUse::Input | KnobUse::Field(_) = place {
                    if let Err(KnobError::MissingOrdinal(owner)) = other {
                        let def = self.a.def(*owner);
                        let module = self.module(def.module)?;
                        let ItemKind::Enum(e) = &module.parsed.ast.item(def.item?).kind else {
                            return None;
                        };
                        if self.a.modules.pkg_of(cx.m) == self.a.modules.pkg_of(def.module)
                            && e.variants.len() >= 2
                            && e.variants.iter().all(|v| v.fields.is_empty())
                        {
                            let insertion = if let Some(p) = e.derives.listed().last() {
                                Some((p.span, " + "))
                            } else if let Some(g) = def.generics().first() {
                                module.tree.as_ref().and_then(|tree| {
                                    let kind = onsa_syntax::cst::NodeKind::GenericParams;
                                    let list = tree.cst.covering_node_of(g.span, kind)?;
                                    Some((tree.cst.span(list), ": "))
                                })
                            } else {
                                Some((e.name.span, ": "))
                            };
                            if let Some((at, sep)) = insertion {
                                let text = format!("{sep}{}", Bound::Ordinal.name());
                                d = d.with_fix(Fix::insert("derive `Ordinal`", at.file, at.end, text));
                            }
                        }
                    }
                }
                if matches!(place, KnobUse::Field(_)) {
                    self.report_mod(d);
                } else if matches!(place, KnobUse::Audition) {
                    self.flow_export_error(cx.def, d);
                } else {
                    self.report(cx.def, d);
                }
                None
            }
        }
    }

    fn check_param_text(&mut self, values: &[ParamValue], place: ParamPlace) {
        for v in values {
            let (Some(text), Some(def)) = (&v.text, v.def) else { continue };
            let rule = match v.key {
                ParamKey::Unit | ParamKey::Label if text.contains('\0') => {
                    if matches!(place, ParamPlace::Input { .. }) {
                        let key = v.key.name();
                        format!("`@param` `{key}` must not contain U+0000, which ends a string of the C API")
                    } else {
                        "a label or unit cannot contain U+0000".into()
                    }
                }
                ParamKey::Label
                    if matches!(place, ParamPlace::Field { group: true } | ParamPlace::Input { group: true })
                        && text.contains('/') =>
                {
                    "a group label cannot contain `/`".into()
                }
                ParamKey::Label if matches!(place, ParamPlace::Variant) && text.trim() != text => {
                    "trim whitespace around the label".into()
                }
                _ => continue,
            };
            self.report_mod(e0809(self.a.def(def).span, format!("{rule} (§11.7)")));
        }
    }

    /// Finish children before parents. A back edge reads the provisional
    /// Unread. Each concrete type is opened once, including failed shapes.
    pub(super) fn ensure_knob(&mut self, ty: TyId) {
        if self.a.knobs.contains_key(&ty) {
            return;
        }
        let mut stack = vec![(ty, None)];
        while let Some((t, pending)) = stack.pop() {
            if let Some(kind) = pending {
                let shape = self.knob_shape(kind);
                self.a.knobs.insert(t, shape);
                continue;
            }
            if self.a.knobs.contains_key(&t) {
                continue;
            }
            match self.knob_kind(t) {
                Err(e) => {
                    self.a.knobs.insert(t, Err(e));
                }
                Ok(kind) => {
                    self.a.knobs.insert(t, Err(KnobError::Unread));
                    let pos = stack.len();
                    match &kind {
                        KnobKind::Struct(_, ts) => stack.extend(ts.iter().map(|&t| (t, None))),
                        KnobKind::Array(t, _) => stack.push((*t, None)),
                        _ => {}
                    }
                    stack.insert(pos, (t, Some(kind)));
                }
            }
        }
    }

    fn knob_shape(&self, kind: KnobKind) -> Result<KnobShape, KnobError> {
        let child = |t: &TyId| self.a.knobs[t].as_ref().map_err(|e| *e);
        let mut leaves = 1u64;
        let mut needs = KnobNeeds { range: false, default: true };
        match &kind {
            KnobKind::Leaf(k) => needs.range = *k != ParamKind::Bool,
            KnobKind::Enum(_) => {}
            KnobKind::Array(t, n) => {
                let s = child(t)?;
                leaves = s.leaves.saturating_mul(u64::from(*n));
                needs = s.needs;
            }
            KnobKind::Struct(id, ts) => {
                let Fields::Named(fs) = &self.a.def(*id).as_struct().unwrap().fields else { unreachable!() };
                leaves = 0;
                needs = KnobNeeds::default();
                for (f, t) in fs.iter().zip(ts) {
                    let s = child(t).map_err(|e| match e {
                        KnobError::MissingOrdinal(_) => KnobError::Invalid,
                        other => other,
                    })?;
                    leaves = leaves.saturating_add(s.leaves);
                    let n = s.needs.under(f.param.as_deref());
                    needs.range |= n.range;
                    needs.default |= n.default;
                }
            }
        }
        Ok(KnobShape { kind, leaves, needs })
    }

    /// An unread type or a declaration with its own shape error gives no E0809 at its use (§18.1).
    // SPEC-GAP(S-1618): the shape conditions of a group are one predicate, reported at the field's `@param`.
    fn knob_kind(&mut self, ty: TyId) -> Result<KnobKind, KnobError> {
        use KnobError::*;
        if self.a.types.has_error(ty) {
            return Err(Unread);
        }
        match self.a.types.get(ty).clone() {
            Ty::Array(t, n) => match self.a.types.get(n) {
                Ty::ConstVal(0) => Err(Invalid),
                Ty::ConstVal(n) => Ok(KnobKind::Array(t, *n)),
                _ => Err(Unread),
            },
            Ty::Named(id, args) => {
                if self.a.decls.cyclic.contains(&id) || self.unread_knobs.contains(&id) {
                    return Err(Unread);
                }
                let def = self.a.def(id);
                let item = self.module(def.module).zip(def.item).map(|(m, i)| &m.parsed.ast.item(i).kind);
                if let Some(e) = def.as_enum() {
                    if !self.ordinal(id) {
                        return Err(MissingOrdinal(id));
                    }
                    return (e.variants.len() >= 2).then_some(KnobKind::Enum(id)).ok_or(Invalid);
                }
                let Some(StructDef { fields: Fields::Named(fs), flow_ty: None, .. }) = def.as_struct() else {
                    return Err(Invalid);
                };
                let hidden = match item {
                    Some(ItemKind::Struct(s)) => s.fields.iter().any(|f| f.vis == Vis::Priv),
                    _ => fs.iter().any(|f| f.vis == Vis::Priv),
                };
                if fs.is_empty() || hidden {
                    return Err(Invalid);
                }
                let ts = fs.iter().map(|f| f.ty).collect::<Vec<_>>();
                Ok(KnobKind::Struct(id, ts.into_iter().map(|t| self.a.types.subst(t, &args)).collect()))
            }
            t => param_kind(&t).map(KnobKind::Leaf).ok_or(Invalid),
        }
    }
}
