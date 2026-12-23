//! The names of a body as the names stage resolved them
//! ([`crate::names::body::BodyNames`]): the values they name, the type of a
//! field, and the types written in the body. The types stage reads the
//! record and resolves no name of its own (D-15), except the errors the
//! flow stage reports after `^` (W7-04: `flow/check.rs`).

use super::*;
use crate::deferred::DeferredKind;
use crate::names::body::{METHOD_IS_CALLED, PathRes};
use crate::requirement::Required;

impl<'a> Checker<'a> {
    // ------------------------------------------------------------ names

    /// The value a name or a chain of names (`a.b.c`) ends at, as the
    /// record has it; a node with no record is a field of the value before
    /// it (`p.x`), or a node of a chain with a name held as an error (§18.1,
    /// S-692), which has no record down to its head, where the check stops.
    pub(super) fn check_name(&mut self, e: ExprId, expected: Option<TyId>) -> R<TyId> {
        let Some(r) = self.names.paths.get(&e).cloned() else {
            let ExprKind::Field { base, name } = &self.expr(e).kind else { return Err(self.held_stop()) };
            let bt = self.field_base(e, *base)?;
            return self.field_type(bt, name);
        };
        self.type_args_of(e)?;
        if matches!(r, PathRes::Item { .. }) {
            self.namespaces_before(e)?;
        }
        let name = self.last_name(e);
        let t = self.value_of_record(r, e, &name, self.expr(e).span, expected)?;
        Ok(self.record(e, t))
    }

    /// The type of `base`, the value before the field `e`, in its shape.
    pub(super) fn field_base(&mut self, e: ExprId, base: ExprId) -> R<TyId> {
        // The span of the operand: of the chain so far when it is one of
        // names (`p.x.y`), else of the value (`f().x`).
        let at = if self.ast.chain(base).is_some() { e } else { base };
        let bt = self.check_expr(base, None)?;
        self.known_shape(bt, self.expr(at).span, "value")
    }

    /// The type of the value the record `r` of the name `name` names, at the
    /// node `e` (its targets go there), `span` that of the chain up to the
    /// name: a local, a const parameter, an item or an associated constant
    /// of a builtin type.
    fn value_of_record(&mut self, r: PathRes, e: ExprId, name: &Ident, span: Span, expected: Option<TyId>) -> R<TyId> {
        match self.item_record(r) {
            PathRes::Local(b) => {
                let id = LocalId(b.0);
                self.info.targets.insert(e, Target::Local(id));
                Ok(self.local_ty(id))
            }
            PathRes::ConstParam(i) => {
                self.info.targets.insert(e, Target::ConstParam(i));
                Ok(self.u32())
            }
            PathRes::Item { entity, owner, missing } => {
                let item = (entity, owner, missing);
                if let Some(t) = self.value_of_entity(item, e, name, span, expected)? {
                    Ok(t)
                } else {
                    // An item its flow does not generate (`Out`) is not found (S-1087).
                    if let Entity::Member(d) = entity {
                        self.generated_at(d, span)?;
                    }
                    let shown = self.src(span);
                    Err(self.err(Code::E0401, span, format!("`{shown}` is not a value")))
                }
            }
            PathRes::Namespace(_) | PathRes::TypeParam(_) | PathRes::BoundMember { .. } | PathRes::FlowBuiltin(_) => {
                onsa_diag::internal::bug(Some(span), "a value of a name the names stage reports")
            }
        }
    }

    /// The type of the hole `k` of the string literal `e` (§2.4), whose path
    /// is `path`: the value its records end at (the namespaces they pass
    /// read as an expression's, [`Self::namespaces`]), then its fields and tuple
    /// elements. A hole with no record has a name held as an error.
    pub(super) fn check_hole(&mut self, e: ExprId, k: u32, hole: &onsa_syntax::ast::HolePath) -> R<TyId> {
        let records = self.names.interp.get(&(e, k)).cloned().unwrap_or_default();
        let Some((at, last)) = records.last().cloned() else { return Err(self.held_stop()) };
        let segs = &hole.segments;
        self.namespaces(records.iter().map(|(i, r)| (e, r.clone(), segs[*i as usize].0.clone())).collect())?;
        let name = &segs[at as usize].0;
        let span = Span::new(name.span.file, segs[0].0.span.start, name.span.end);
        let mut t = self.value_of_record(last, e, name, span, None)?;
        // The targets of a hole are kept by the hole (the literal is no name).
        if let Some(target) = self.info.targets.remove(&e) {
            self.info.hole_targets.insert((e, k), target);
        }
        for (seg, index) in &segs[at as usize + 1..] {
            let base = self.known_shape(t, seg.span, "value")?;
            // The lexer read the tuple indexes (R-290).
            t = match *index {
                Some(index) => self.tuple_element(base, index, seg.span)?,
                None => self.field_type(base, seg)?,
            };
        }
        self.defer(hole.span, t, DeferredKind::Require { bound: Bound::Show, what: Required::HoleValue });
        Ok(t)
    }

    /// The type arguments `::[…]` of the chain `e` ends, as the names stage
    /// lowered them (§4.5): their first diagnostic from its head (E0412,
    /// E0416, …). The one place the types stage reports them; the check of a
    /// body that ends with one not reported is an internal error (`check_all`).
    pub(super) fn type_args_of(&mut self, e: ExprId) -> R<()> {
        match self.names.args_diag(self.ast, e).cloned() {
            Some(d) => Err(self.diag(d)),
            None => Ok(()),
        }
    }

    /// The first diagnostic of the type arguments at `keys`, in order.
    pub(super) fn reported_args(&mut self, keys: impl Iterator<Item = (ExprId, u32)>) -> R<()> {
        for key in keys {
            if let Some((_, Some(d))) = self.names.type_args.get(&key) {
                return Err(self.diag(d.clone()));
            }
        }
        Ok(())
    }

    /// The namespaces a chain passes before `e`, from its head, by the
    /// records of the nodes before it.
    fn namespaces_before(&mut self, e: ExprId) -> R<()> {
        let mut records = Vec::new();
        let mut cur = e;
        while let ExprKind::Field { base, .. } | ExprKind::TypeArgs { base, .. } = &self.expr(cur).kind {
            cur = *base;
            if let Some(r) = self.names.paths.get(&cur) {
                records.push((cur, r.clone(), self.last_name(cur)));
            }
        }
        records.reverse();
        self.namespaces(records)
    }

    /// The namespaces a chain passes, of its records from its head, each at
    /// its node and with its name: none is a value but a flow, an error
    /// there (§11.6). The namespace of a def whose heading a syntax error
    /// cut is not known (S-59, R-71).
    fn namespaces(&mut self, records: Vec<(ExprId, PathRes, Ident)>) -> R<()> {
        for (node, r, name) in records {
            let PathRes::Namespace(entity) = r else { continue };
            if !matches!(entity, Entity::Def(d) if self.a.heading_failed(d)) {
                let span = self.expr(node).span;
                self.value_of_entity((entity, None, false), node, &name, span, None)?;
            }
        }
        Ok(())
    }

    /// The last name of the node `e` of a chain.
    pub(super) fn last_name(&self, e: ExprId) -> Ident {
        match &self.expr(e).kind {
            ExprKind::Field { name, .. } => name.clone(),
            ExprKind::Path(p) => p.segments[0].clone(),
            _ => onsa_diag::internal::bug(Some(self.expr(e).span), "a chain of names with no name"),
        }
    }

    /// The end of the check of the body at a name the names stage holds as
    /// an error or that it did not read (§18.1, S-692): no diagnostic, and
    /// what the body reads and the check does not is recorded
    /// ([`BodyInfo::read_unread`]).
    pub(crate) fn held_stop(&mut self) -> Stop {
        self.a.read_held.insert(self.def);
        self.failed = true;
        Stop
    }

    /// The record of a constructor of a pattern, and the type an alias or
    /// `Self` names it by.
    pub(crate) fn ctor_of(&mut self, pat: PatId) -> R<(Entity, Option<TyId>)> {
        match self.names.pats.get(&pat) {
            Some(PatRes::Ctor { entity, owner }) => Ok((*entity, *owner)),
            // The type before a member stands as an alias does ([`Self::item_record`]).
            Some(&PatRes::BoundMember { param, member }) => {
                Ok((Entity::Member(member), Some(self.a.types.intern(Ty::Param(param)))))
            }
            _ => Err(self.held_stop()),
        }
    }

    /// The type arguments `args` of the def `d` that a path names through
    /// an alias or `Self` (`owner`, §4.4, S-91, S-595): the type `d` is of
    /// (the struct or the enum of a literal, a pattern or a variant; the
    /// type of the `impl` of an associated item) with `args` is the
    /// owner (`type Samples = Buf[F32]`, `Self` of `impl[T] G[T]` is `G[T]`).
    /// A type parameter before a member decides none: [`Self::member_ty`].
    pub(crate) fn of_owner(&mut self, d: DefId, args: &[TyId], owner: Option<TyId>, span: Span) -> R<()> {
        let Some(owner) = owner.filter(|_| self.param_of(owner).is_none()) else { return Ok(()) };
        let def = self.a.def(d);
        let ty = match (&def.kind, def.owner.map(|o| &self.a.def(o).kind)) {
            (DefKind::Const(_), _) if crate::constarg::unread(self.a, d) => return Ok(()),
            (DefKind::Struct(_) | DefKind::Enum(_), _) => self.a.types.intern(Ty::Named(d, args.to_vec())),
            (DefKind::Fn(_) | DefKind::Const(_), Some(&DefKind::Impl(crate::def::ImplDef { self_ty, .. }))) => {
                self.a.types.subst(self_ty, args)
            }
            _ => return Ok(()),
        };
        self.unify_at(span, ty, owner)
    }

    /// The first half of a use of the generic item `d` at `span`, as the
    /// item is used (`by`): the variables of its type arguments, met by what
    /// is written ([`Self::of_owner`] and [`Self::own_args`] of a path,
    /// [`Self::method_args`] of a method), and the type parameter before it
    /// (`of`, [`Self::param_of`]; the receiver of a type parameter). The
    /// caller goes on with the type of the member, then its instance.
    pub(super) fn generic_use(&mut self, d: DefId, by: Use, span: Span) -> R<(Vec<TyId>, Option<TyId>)> {
        let args = self.fresh_args(d);
        let of = match by {
            Use::Path { owner, own, missing } => {
                // Like a type parameter, an integer naming the missing
                // `from` takes the place of the representative type (§3.3).
                if !missing {
                    self.of_owner(d, &args, owner, span)?;
                }
                if let Some(e) = own {
                    self.own_args(e, d, &args, span)?;
                }
                if missing { owner } else { self.param_of(owner) }
            }
            Use::Method { callee, recv } => {
                self.method_args(callee, d, &args, span)?;
                matches!(self.ty(recv), Ty::Param(_)).then_some(recv)
            }
        };
        Ok((args, of))
    }

    /// The type arguments written after the function `d` named at `e` for
    /// its own parameters (`id::[U8]`, §4.5), as the names stage lowered
    /// them ([`BodyNames::own`]): the variables `args` of those parameters
    /// meet them at `span`, in the statement. Their error is reported before.
    fn own_args(&mut self, e: ExprId, d: DefId, args: &[TyId], span: Span) -> R<()> {
        let Some(&written) = self.names.own.get(&e) else { return Ok(()) };
        self.meet_own(d, args, written, span)
    }

    /// The tuple `written` of the type arguments of the own parameters of
    /// `d`, whose variables `args` meet them at `span`.
    fn meet_own(&mut self, d: DefId, args: &[TyId], written: TyId, span: Span) -> R<()> {
        let Ty::Tuple(written) = self.ty(written) else { return Ok(()) };
        for (k, t) in crate::names::body::own_params(self.a, d).into_iter().zip(written) {
            self.unify_at(span, args[k], t)?;
        }
        Ok(())
    }

    /// The type arguments written after the method `md` at `callee`
    /// (`v.m::[I32](x)`, §4.5, S-977), as the names stage lowered them by
    /// their forms ([`BodyNames::members`]): the kind of each within the
    /// count of the own parameters of `md` (E0308), then their count (E0412
    /// with no candidate, S-306, S-981), then their diagnostic; the variables
    /// `args` of those parameters meet them at `span`.
    fn method_args(&mut self, callee: ExprId, md: DefId, args: &[TyId], span: Span) -> R<()> {
        let ExprKind::TypeArgs { base, args: list } = &self.expr(callee).kind else { return Ok(()) };
        let Some((kinds, written, d)) = self.names.members.get(&callee).cloned() else {
            onsa_diag::internal::bug(Some(list.span), "type arguments of a method the names stage did not read")
        };
        let own = crate::names::body::own_kinds(self.a, md);
        for ((&want, &constant), &x) in own.iter().zip(&kinds).zip(&list.args) {
            if want != constant {
                let at = self.ast.ty(x).span;
                return Err(self.diag(crate::sig::arg_kind_error(Stage::Types, at, self.src(at), constant)));
            }
        }
        if own.len() != kinds.len() {
            let (name, at) = (self.last_name(*base).name, self.expr(callee).span);
            let d = crate::names::body::own_count_error(self.a, md, &name, kinds.len(), (at, self.src(at)));
            return Err(self.diag(d));
        }
        if let Some(d) = d {
            return Err(self.diag(d));
        }
        self.meet_own(md, args, written, span)
    }

    /// E0308 for the type arguments at `e` after a field (`h.f::[I32](1)`,
    /// `v.a::[I32]`, §4.5, S-977): a field takes none, as a local.
    pub(super) fn args_after_field(&mut self, e: ExprId) -> Stop {
        let span = self.expr(e).span;
        let msg = "a field takes no type arguments: they go after an item that declares type parameters (§4.5)";
        self.diag(Diagnostic::new(Stage::Types, Code::E0308, span, msg).with_found(self.src(span)))
    }

    /// A type written in the body, as the names stage lowered it; its
    /// diagnostic of the types stage, if any, is reported here.
    pub(crate) fn lower_type_expr(&mut self, t: onsa_syntax::ast::TypeId) -> R<TyId> {
        match self.names.types.get(&t).cloned() {
            Some((_, Some(d))) => Err(self.diag(d)),
            // An error with no diagnostic (a name held as an error, a member
            // of a def a syntax error cut): the check goes on (§18.1, S-690).
            Some((ty, None)) => Ok(ty),
            None => Err(self.held_stop()),
        }
    }

    /// Type of an entity used as a value (`None` when it is none,
    /// [`crate::names::body::is_value`]), with the type an alias or `Self`
    /// names it by ([`Self::of_owner`]). Records the target on `e`; `span`
    /// is that of the path up to the name, where an instance is made (the
    /// hole, not the whole literal, for a hole of a string).
    pub(super) fn value_of_entity(
        &mut self,
        (entity, owner, missing): (Entity, Option<TyId>, bool),
        e: ExprId,
        name: &Ident,
        span: Span,
        expected: Option<TyId>,
    ) -> R<Option<TyId>> {
        if !crate::names::body::is_value(self.a, entity) {
            return Ok(None);
        }
        let no_value = || onsa_diag::internal::bug(Some(name.span), "a value that `is_value` does not take");
        match entity {
            Entity::Def(d) | Entity::Member(d) => {
                let def = self.a.def(d).clone();
                match &def.kind {
                    DefKind::Fn(_) if crate::names::unknown_callee(self.a, entity) => Ok(Some(self.a.types.error())),
                    DefKind::Fn(f) => {
                        self.boundary_at(d, span)?;
                        if f.self_mode.is_some() {
                            onsa_diag::internal::bug(Some(name.span), "a method as a value the names stage took");
                        }
                        let (args, of) = self.generic_use(d, Use::Path { owner, own: Some(e), missing }, span)?;
                        let fty = self.fn_type(f, &args);
                        let fty = self.member_ty(d, fty, &[], of);
                        if !args.is_empty() {
                            self.signature_limits(self.written(e), [fty])?;
                        }
                        if let Some(exp) = expected {
                            self.fit_at(name.span, fty, exp, Found::Item(self.expr(e).span, self.written(e)))?;
                        }
                        // The value of a conversion function is judged as a
                        // call of it is (`F64.from` at `fn(F32) -> F64`,
                        // §3.3, S-885).
                        let conversion = self.conversion_to(d, of);
                        if let Some(to) = conversion {
                            let ret = self.member_ty(d, f.ret, &args, of);
                            self.conversion_use(name.span, args[0], to, ret, missing, None)?;
                        }
                        // Put with no type arguments, those of its own parameters
                        // are written after its name (S-303: one its type does not
                        // show is decided by no annotation).
                        let own = (!self.names.own.contains_key(&e))
                            .then(|| format!("write the type arguments after the name: `{}::[…]` (§4.5)", name.name));
                        let inst = self.instance(d, args, span, conversion, (self.buf_element(d), own))?;
                        self.info.targets.insert(e, Target::Fn { def: d, of, inst });
                        Ok(Some(fty))
                    }
                    DefKind::Const(_) if self.a.heading_failed(d) => Ok(Some(self.a.types.error())),
                    // `check_expr` holds the type to the expected one, as of
                    // any value: a parameter of the `impl` decided there is
                    // decided as a function's is (§4.5, S-304).
                    DefKind::Const(_) => {
                        let (t, target) = self.const_value(d, owner, span)?;
                        self.info.targets.insert(e, target);
                        Ok(Some(t))
                    }
                    DefKind::Unsupported(_) => Ok(Some(self.a.types.error())),
                    _ => no_value(),
                }
            }
            Entity::Variant(d, i) => {
                let (args, _) = self.generic_use(d, Use::Path { owner, own: None, missing: false }, span)?;
                let variant = self.a.def(d).as_enum().unwrap().variants[i as usize].clone();
                let enum_ty = self.a.types.intern(Ty::Named(d, args.clone()));
                let t = if variant.fields.is_empty() {
                    enum_ty
                } else {
                    let params: Vec<(Mode, TyId)> =
                        variant.fields.iter().map(|&f| (Mode::Move, self.a.types.subst(f, &args))).collect();
                    let effects = Default::default();
                    self.a.types.intern(Ty::Fn(FnTy { rt: true, may_capture: false, params, ret: enum_ty, effects }))
                };
                if let Some(exp) = expected {
                    self.fit_at(name.span, t, exp, Found::Ctor(self.written(e)))?;
                }
                // The whole path (`E.A`), where the variable is made.
                self.finish_instance(d, args, span)?;
                self.info.targets.insert(e, Target::Variant { def: d, index: i });
                Ok(Some(t))
            }
            Entity::Builtin(_) | Entity::Module(_) => no_value(),
        }
    }

    /// The type of the constant `d` read at `span` and what reads it there,
    /// by an expression or a pattern (§7), with the type an alias or `Self`
    /// names it by ([`Self::of_owner`]).
    pub(super) fn const_value(&mut self, d: DefId, owner: Option<TyId>, span: Span) -> R<(TyId, Target)> {
        let DefKind::Const(c) = self.a.def(d).kind.clone() else {
            onsa_diag::internal::bug(Some(span), "the value of a constant that is none");
        };
        // What the body reads and the check does not (§18.1, S-690), as `const_len`.
        if crate::constarg::unread(self.a, d) {
            self.a.read_held.insert(self.def);
        }
        let (args, of) = self.generic_use(d, Use::Path { owner, own: None, missing: false }, span)?;
        let t = self.member_ty(d, c.ty, &args, of);
        let inst = self.finish_instance(d, args, span)?;
        Ok((t, Target::Const { def: d, of, inst }))
    }

    pub(crate) fn fn_type(&mut self, f: &FnDef, args: &[TyId]) -> TyId {
        let params: Vec<(Mode, TyId)> = f.params.iter().map(|p| (p.mode, self.a.types.subst(p.ty, args))).collect();
        let ret = self.a.types.subst(f.ret, args);
        self.a.types.intern(Ty::Fn(FnTy { rt: f.rt, may_capture: false, params, ret, effects: f.effects.clone() }))
    }

    /// Type of field `name` of a resolved base type.
    pub(crate) fn field_type(&mut self, base: TyId, name: &Ident) -> R<TyId> {
        match self.ty(base) {
            Ty::Named(d, args) => {
                if let Some((i, f)) = self.a.named_field(d, &name.name) {
                    let f = f.clone();
                    self.a.note_field(d, i, name.span);
                    self.field_reach(d, &f, name.span)?;
                    return Ok(self.a.types.subst(f.ty, &args));
                }
                // S-260: a field of a struct whose unit failed in the
                // syntax stage gets no diagnostic, whatever its name (the
                // fields that were not read are not known, R-71).
                if self.a.partly_read(d) {
                    return Ok(self.a.types.error());
                }
                let shown = self.display(base);
                Err(self.no_field(base, name, format!("`{shown}`")))
            }
            Ty::Error => Ok(base),
            _ => {
                let shown = self.described(base);
                Err(self.no_field(base, name, shown))
            }
        }
    }

    /// E0413 for the field `name` that `base`, shown as `shown`, has not; a
    /// method of that name is no value, as the note says (§6.1, S-205).
    fn no_field(&mut self, base: TyId, name: &Ident, shown: String) -> Stop {
        let message = format!("{shown} has no field `{}`", name.name);
        let d = Diagnostic::new(Stage::Types, Code::E0413, name.span, message).with_found(self.src(name.span));
        let of_method = self.is_method(base, &name.name);
        self.diag(if of_method { d.with_rule(METHOD_IS_CALLED) } else { d })
    }
}

/// How a generic item is used ([`Checker::generic_use`]): by a path, with
/// the type `owner` an alias or `Self` names it by and the expression `own`
/// the names stage recorded the type arguments of its own parameters at (a
/// function's); or as a method of the receiver `recv`, called at `callee`.
pub(super) enum Use {
    Path { owner: Option<TyId>, own: Option<ExprId>, missing: bool },
    Method { callee: ExprId, recv: TyId },
}
