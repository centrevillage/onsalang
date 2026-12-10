//! The entry points: the body of a function with its parameters, a `const`,
//! and the end of a body.

use super::*;
use crate::kind::Placed;
use crate::prim::Scalar;

impl<'a> Checker<'a> {
    // ------------------------------------------------------------ entry points

    pub(super) fn check_fn_body(&mut self, body: ExprId, ret: TyId) {
        self.frames.push(Frame { ret, loop_depth: 0, par: false, exits: false });
        let r = (|| -> R<()> {
            self.bind_params()?;
            self.with_why("the result of the function".to_string(), ret, |ck| ck.check_expr(body, Some(ret)))?;
            Ok(())
        })();
        let _ = r;
        self.frames.pop();
    }

    /// The types of the parameters, from the signature (the bindings are
    /// the record's).
    fn bind_params(&mut self) -> R<()> {
        let def = self.a.defs[self.def.0 as usize].clone();
        let DefKind::Fn(f) = &def.kind else { return Ok(()) };
        let Some(item) = def.item else { return Ok(()) };
        let params: Vec<Param> = match &self.ast.item(item).kind {
            onsa_syntax::ast::ItemKind::Fn(fd) => fd.params.clone(),
            onsa_syntax::ast::ItemKind::Target(inner) => match inner.as_ref() {
                onsa_syntax::ast::ItemKind::Fn(fd) => fd.params.clone(),
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        let mut sig_params = (0..).zip(f.params.iter());
        for p in &params {
            match &p.name {
                ParamName::SelfParam(span) => {
                    let Some(st) = self.self_ty else { continue };
                    let id = self.local_of(Origin::SelfParam)?;
                    self.bind_local(id, st, *span)?;
                }
                ParamName::Ident(name) => {
                    let Some((k, sig)) = sig_params.next() else { continue };
                    let id = self.local_of(Origin::Param(k))?;
                    self.bind_local(id, sig.ty, name.span)?;
                }
                // A `move _` owns its value with no name (§5.4).
                ParamName::Wild(_) => {
                    let Some((index, sig)) = sig_params.next() else { continue };
                    if p.mode == Mode::Move {
                        self.unbound(Unbound::Param { closure: None, index }, p.span, vec![sig.ty]);
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn check_const(&mut self, value: ExprId, ty: TyId) {
        let of_attr = match &self.a.def(self.def).kind {
            DefKind::Const(c) => c.of_attr,
            _ => None,
        };
        // The declared type first, of itself: its error stops the unit (§6.6, S-755).
        // A value of an attribute has the type of what it describes (§11.7).
        if let Some(d) = self.const_type(ty).filter(|_| of_attr.is_none()) {
            self.diag(d);
            return;
        }
        if let Some(crate::def::AttrValue::Param(_)) = of_attr {
            self.literal_fix = crate::sig::param::candidate(self.ast, value, self.a.types.get(ty));
        }
        self.frames.push(Frame { ret: ty, loop_depth: 0, par: false, exits: false });
        let _ = self.check_expr(value, Some(ty));
        self.frames.pop();
        // The literals first (E0408, E0401 of `-` on an unsigned type): the evaluation
        // below reads the values they denote.
        if !self.failed {
            self.check_deferred_end();
        }
        // A value of `@param` other than a literal waits for the evaluation of W9-03; one
        // that reads a failed constant reports nothing more, as a `const` does (§18.1).
        if let Some(crate::def::AttrValue::Param(key)) = of_attr
            && !self.failed
            && crate::sig::param::literal(self.ast, value).is_none()
            && !crate::consteval::reads_failed(self)
        {
            let span = self.ast.outer_span(value);
            self.unsupported(span, Feature::ParamValues, &[key.name()]);
            return;
        }
        // Only the first read has a value: a candidate's form reads no `const_values`.
        if !self.failed
            && matches!(self.how, How::First)
            && let Some(v) = crate::consteval::eval(self, value)
        {
            // A negation of a value is evaluated, not folded into a literal (S-227), so it can
            // leave the type (`-(-2147483648)`, `-LOW`): the evaluation panics, E0419 (§6.6).
            // A stopgap for the value of the whole initializer until the evaluator of W9-03
            // (R-155) checks every operation; an out-of-range value must not reach Core.
            if let Some(k) = self.const_overflow(&v, ty) {
                let span = self.expr(value).span;
                self.err(
                    Code::E0419,
                    span,
                    format!(
                        "the compile-time evaluation of this {} overflows `{}` (§6.6, §3.4)",
                        if of_attr.is_some() { "value of `@param`" } else { "`const`" },
                        k.name()
                    ),
                );
                return;
            }
            self.a.const_values.insert(self.def, v);
        }
    }

    /// The E0407 of a `const` whose declared type `ty` is never placed
    /// statically, or the E0200 of one placed from the second phase (a Shared
    /// value, a type parameter not `Copy`; §6.6, S-610, R-85, W4-05 table 5),
    /// at the type written (S-755). Of the default of a field, also the E0200
    /// of a type with a parameter of the struct (§4.4), all at the default:
    /// the type is in the unit of the struct, and each default has its own
    /// (§18.1).
    fn const_type(&mut self, ty: TyId) -> Option<Diagnostic> {
        let params = 0..self.generics.len() as u32;
        let params: Vec<TyId> = params.map(|i| self.a.types.intern(Ty::Param(i))).collect();
        let copy: Vec<bool> = params.into_iter().map(|p| self.satisfies(p, Bound::Copy)).collect();
        let placed = crate::kind::placed(self.a, ty, &copy)?;
        let (span, field) = match crate::sig::item_kind(&self.ast.item(self.a.def(self.def).item?).kind) {
            onsa_syntax::ast::ItemKind::Const(c) => (self.ast.ty(c.ty).span, None),
            onsa_syntax::ast::ItemKind::FieldDefault { value } => {
                (self.expr(*value).span, Some(self.declared_field_type()))
            }
            _ => return None,
        };
        let shown = self.display(ty);
        let d = match placed {
            Placed::Static if field.is_some() && self.a.types.mentions_param(ty) => {
                Feature::ParamFieldDefaults.diagnostic(Stage::Types, span, &[&shown])
            }
            Placed::Static | Placed::Unread => return None,
            Placed::Later => Feature::SharedConsts.diagnostic(Stage::Types, span, &[&shown]),
            Placed::Never => {
                let msg = format!(
                    "a `const` cannot be of the type `{shown}`: a `Map`, a `Set` or an Affine value in it is not placed in the static area (§6.6)"
                );
                Diagnostic::new(Stage::Types, Code::E0407, span, msg)
            }
        };
        let d = d.with_found(self.src(span));
        Some(match field {
            Some(at) => d.with_note(at, "the default of a field is a `const` of the type of the field (§4.4)"),
            None => d,
        })
    }

    /// The place of the type written of the field whose default is the def
    /// being checked.
    fn declared_field_type(&self) -> Span {
        let def = self.a.def(self.def);
        let of_struct = def.owner.and_then(|o| self.a.def(o).item).map(|i| &self.ast.item(i).kind);
        let fields = match of_struct.map(crate::sig::item_kind) {
            Some(onsa_syntax::ast::ItemKind::Struct(s)) => &s.fields[..],
            _ => &[],
        };
        let field = fields.iter().find(|f| f.default == def.item);
        field.map_or(def.span, |f| self.ast.ty(f.ty).span)
    }

    /// E0406 at the first expression whose type still has a variable that is not a
    /// literal's at the end of the body (§4.7). The origins of `deferred.rs` name the
    /// expression that made a variable; this net catches every variable no origin covers,
    /// so that no open type reaches the lowering.
    // S-262: a variable that only diverging expressions decide has no type: E0406 at that
    // expression. The diverging `let` (S-268) and a diverging part that is always evaluated
    // (S-291) are the E0503 before it, so the net is for what no rule before it reports.
    fn open_variable_net(&mut self) {
        let mut open: Vec<(Span, ExprId)> = Vec::new();
        for (&e, &t) in &self.info.expr_types {
            if self.infer.has_open_vars(&self.a.types, t) {
                open.push((self.expr(e).span, e));
            }
        }
        // The first in the source; of nested ones starting together, the outermost.
        open.sort_by_key(|(s, e)| (s.start, std::cmp::Reverse(s.end), e.0));
        if let Some(&(span, _)) = open.first() {
            self.diag(
                Diagnostic::new(
                    Stage::Types,
                    Code::E0406,
                    span,
                    "the type of this expression cannot be determined by the end of the function; annotate it (§4.7)",
                )
                .with_found(self.src(span)),
            );
        }
    }

    /// The integer type an evaluated `const` value leaves, looking into arrays, tuples and
    /// structs (the stopgap of `check_const`).
    fn const_overflow(&mut self, v: &crate::consteval::ConstValue, ty: TyId) -> Option<IntKind> {
        use crate::consteval::ConstValue as V;
        match (v, self.ty(ty)) {
            (V::Int(n), Ty::Int(k)) => (!(k.range().0..=k.range().1).contains(n)).then_some(k),
            (V::Array(xs), Ty::Array(e, _)) => xs.iter().find_map(|x| self.const_overflow(x, e)),
            (V::Tuple(xs), Ty::Tuple(ts)) => xs.iter().zip(ts).find_map(|(x, t)| self.const_overflow(x, t)),
            (V::Struct(xs), Ty::Named(d, args)) => {
                let s = self.a.def(d).as_struct().cloned()?;
                let Fields::Named(fs) = &s.fields else { return None };
                let tys: Vec<TyId> = fs.iter().map(|f| self.a.types.subst(f.ty, &args)).collect();
                xs.iter().zip(tys).find_map(|(x, t)| self.const_overflow(x, t))
            }
            _ => None,
        }
    }

    /// A use of a `std` `target` declaration at type arguments its row has no
    /// primitive for (spec §15.2, S-69): E0200 at the use, with the types.
    /// One whose arguments are still open (a type parameter of a generic
    /// body) is not judged here, nor one of a member of a type parameter,
    /// whose `def` is not of the type it calls: lowering instantiates them.
    fn check_prim_uses(&mut self) {
        let of_param: HashSet<u32> = (self.info.targets.values())
            .filter_map(|t| match t {
                Target::Fn { of: Some(_), inst: Some(i), .. } | Target::Method { of: Some(_), inst: Some(i), .. } => {
                    Some(i.0)
                }
                _ => None,
            })
            .collect();
        for i in 0..self.info.instances.len() {
            let Instance { def, args, span } = self.info.instances[i].clone();
            let Some(&row) = self.a.prims.get(&def).filter(|_| !of_param.contains(&(i as u32))) else { continue };
            let args: Vec<TyId> = args.iter().map(|&t| self.infer.resolve(&mut self.a.types, t)).collect();
            let scalars = Scalar::of_use(self.a, def, &args);
            if scalars.is_some_and(|s| !row.provides(&s)) {
                let name = format!("std.{}", crate::prim::key_of(self.a, def));
                let shown: Vec<String> = args.iter().map(|&t| self.display(t)).collect();
                self.unsupported(span, Feature::StdTargetType, &[&name, &shown.join(", ")]);
                return;
            }
        }
    }

    /// The checks at the end of the body (`deferred.rs`), until the first error.
    pub(super) fn end_checks(&mut self) {
        if !self.failed {
            self.check_deferred_end();
        }
        if !self.failed {
            self.open_variable_net();
        }
        if !self.failed {
            self.open_operator_net();
        }
        if !self.failed {
            self.check_prim_uses();
        }
    }

    /// Of the comparisons of `assert`s ([`BodyInfo::shown_asserts`]), those
    /// whose two operands have resolved types that satisfy `Show` (§18.1,
    /// S-1261): of a type parameter, by its bounds and not by an instance.
    fn keep_shown_asserts(&mut self) {
        let shown = |ck: &Self, cmp: ExprId| {
            let ExprKind::Binary { lhs, rhs, .. } = ck.expr(cmp).kind else { return false };
            [lhs, rhs].iter().all(|x| ck.info.expr_types.get(x).is_some_and(|&t| ck.satisfies(t, Bound::Show)))
        };
        let mut asserts = std::mem::take(&mut self.info.shown_asserts);
        asserts.retain(|_, &mut c| shown(self, c));
        self.info.shown_asserts = asserts;
    }

    /// The end of the body and the resolution of the tables.
    pub(super) fn finish(mut self) -> BodyInfo {
        self.no_trial_goes_on();
        self.end_checks();
        #[cfg(test)]
        crate::deferred::LOOKED.with(|c| c.set(c.get() + self.waits.looked));
        // Resolve the tables.
        let keys: Vec<ExprId> = self.info.expr_types.keys().copied().collect();
        for e in keys {
            let t = self.info.expr_types[&e];
            let r = self.infer.resolve(&mut self.a.types, t);
            self.info.expr_types.insert(e, r);
        }
        for v in self.info.views.values_mut() {
            v.to = self.infer.resolve(&mut self.a.types, v.to);
        }
        self.keep_shown_asserts();
        for from in self.info.closure_rows.values_mut() {
            if let RowFrom::Expected(t) = from {
                *t = self.infer.resolve(&mut self.a.types, *t);
            }
        }
        for d in self.info.discards.values_mut() {
            d.tys.iter_mut().for_each(|t| *t = self.infer.resolve(&mut self.a.types, *t));
        }
        for l in 0..self.info.locals.len() {
            let t = self.info.locals[l].ty;
            self.info.locals[l].ty = self.infer.resolve(&mut self.a.types, t);
        }
        for i in 0..self.info.instances.len() {
            for j in 0..self.info.instances[i].args.len() {
                let t = self.info.instances[i].args[j];
                self.info.instances[i].args[j] = self.infer.resolve(&mut self.a.types, t);
            }
        }
        self.info.complete = !self.failed;
        self.info
    }
}
