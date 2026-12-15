//! The lowering of types (T2-3): the types written in signatures, their
//! arguments and lengths, and `lower_type_in_body` for the types written in
//! a body.

use super::*;
use crate::ResolveError;
use crate::names::PathEnd;
use crate::names::body::ArgsOf;
use crate::resolve::NameKind;
use crate::ty::LIMIT_RULE;

impl<'p> Sema<'p> {
    // ------------------------------------------------------------ types

    /// The type `t` as written, within the limits of §4.4 (S-264): the first
    /// type over them is an E0422, at the name of the alias it is the right
    /// side of or at its form written, and is the error type. A type with an
    /// error in it is not judged: a part not read is the error type, and its
    /// users get no diagnostic (§18.1; an alias over the limits is the error
    /// type for the aliases that use it). Over them, it is the error type,
    /// so that no type made of it grows on (a chain of aliases, R-303).
    pub(super) fn lower_type(&mut self, cx: &Cx<'p>, t: TypeId) -> TyId {
        let ty = self.lower_written(cx, t);
        let types = &self.a.types;
        if !types.over_limit(ty) {
            return ty;
        }
        if types.has_error(ty) {
            return self.a.types.error();
        }
        let msg = types.measure_of(ty).limit_message();
        let def = self.a.def(cx.def);
        let span = if matches!(def.kind, DefKind::Alias(_)) { def.name_span } else { cx.ast.ty(t).span };
        let d = Diagnostic::new(Stage::Names, Code::E0422, span, msg).with_found(src(cx, span)).with_rule(LIMIT_RULE);
        self.report(cx.def, d);
        self.a.types.error()
    }

    fn lower_written(&mut self, cx: &Cx<'p>, t: TypeId) -> TyId {
        let te = cx.ast.ty(t);
        match &te.kind {
            // What a syntax error left unread (S-59): no diagnostic.
            TypeKind::Error => self.a.types.error(),
            TypeKind::Unit => self.a.types.unit(),
            TypeKind::Tuple(ts) => {
                let v: Vec<TyId> = ts.iter().map(|&x| self.lower_type(cx, x)).collect();
                self.a.types.intern(Ty::Tuple(v))
            }
            TypeKind::Array { elem, len } => {
                let e = self.lower_type(cx, *elem);
                match self.lower_len(cx, *len) {
                    Some(l) => self.a.types.intern(Ty::Array(e, l)),
                    None => self.a.types.error(),
                }
            }
            TypeKind::Fn { rt, bang, params, ret, effects } => {
                let ps: Vec<(Mode, TyId)> = params.iter().map(|(m, x)| (*m, self.lower_type(cx, *x))).collect();
                let r = match ret {
                    Some(x) => self.lower_type(cx, *x),
                    None => self.a.types.unit(),
                };
                let eff = self.lower_effects(cx, effects.as_ref(), *rt);
                self.a.types.intern(Ty::Fn(FnTy { rt: *rt, may_capture: *bang, params: ps, ret: r, effects: eff }))
            }
            TypeKind::Path { path, args } => {
                let args_ast = args.clone();
                if let Some(t) = self.local_as_type(cx, path, te.span) {
                    return t;
                }
                if path.segments.len() == 1 {
                    let seg = &path.segments[0];
                    if crate::names::is_self_type(&seg.name) {
                        return match cx.self_ty {
                            // `Self` is the type of the `impl`, its arguments decided (§4.4).
                            Some(_) if !args_ast.is_empty() => {
                                let msg = "`Self` takes no type arguments: it is the type of the `impl`";
                                self.report(cx.def, Diagnostic::new(Stage::Types, Code::E0412, te.span, msg));
                                self.a.types.error()
                            }
                            Some(t) => t,
                            None => {
                                self.report(cx.def, ResolveError::SelfOutsideImpl { span: seg.span }.into_diagnostic());
                                self.a.types.error()
                            }
                        };
                    }
                    if let Some(i) = cx.param(&seg.name) {
                        self.a.note_use(cx.generics[i].span, seg.span);
                        // A const parameter (R-282) and an effect-row variable
                        // are no type (§15.1).
                        let kind = NameKind::of_generic(&cx.generics[i].kind);
                        if kind != NameKind::Type {
                            return self.not_a_type(cx, None, kind, (te.span, te.inside), path);
                        }
                        if !args_ast.is_empty() {
                            let msg = "a type parameter takes no arguments";
                            self.report(cx.def, Diagnostic::new(Stage::Types, Code::E0412, te.span, msg));
                            return self.a.types.error();
                        }
                        return self.a.types.intern(Ty::Param(i as u32));
                    }
                }
                match param_member(self.a, &cx.generics, path) {
                    Some(Ok(kind)) => return self.not_a_type(cx, None, kind, (te.span, te.inside), path),
                    Some(Err(e)) if self.a.unread_path(cx.def, cx.m, path, &e) => return self.a.types.error(),
                    Some(Err(e)) => {
                        self.report(cx.def, e.into_diagnostic());
                        return self.a.types.error();
                    }
                    None => {}
                }
                // Through `Self` and the aliases (`Self.N`, `Al.N`, §2.2, §4.4).
                let entity = match self.a.path_end(cx.m, path, cx.self_ty) {
                    Ok(PathEnd::Entity(e)) => e,
                    // `F32.PI`, `Str.len` (R-302).
                    Ok(end @ PathEnd::Builtin { .. }) => {
                        return self.not_a_type(cx, None, end.kind(self.a, te.span), (te.span, te.inside), path);
                    }
                    // What the check does not read (§18.1, S-689, S-690): the
                    // error type, with no diagnostic.
                    Err(e) if self.a.unread_path(cx.def, cx.m, path, &e) => return self.a.types.error(),
                    Err(e) => {
                        let d = match self.rate_as_type(cx, t, &e) {
                            Some(Some(d)) => d,
                            Some(None) => return self.a.types.error(),
                            None => (self.flow_name_as_type(cx, path, &e))
                                .or_else(|| self.absent_fn_as_type(cx, path, &e, te.span))
                                .unwrap_or_else(|| e.into_diagnostic()),
                        };
                        self.report(cx.def, d);
                        return self.a.types.error();
                    }
                };
                self.type_with_args(cx, entity, &args_ast, (te.span, path), Some(t))
            }
            TypeKind::ConstArg(_) => {
                self.report(
                    cx.def,
                    Diagnostic::new(
                        Stage::Types,
                        Code::E0401,
                        te.span,
                        "a constant is not a type; const arguments go to `const` parameters",
                    )
                    .with_found(src(cx, te.span)),
                );
                self.a.types.error()
            }
        }
    }

    /// E0308 for a builtin name of a flow (§11.4, S-720) the head of `path`
    /// names in a type of a flow, its heading or its body, where no item or
    /// `use` takes it (`x: prev at sample`; what `err` did not find).
    fn flow_name_as_type(&self, cx: &Cx<'p>, path: &Path, err: &ResolveError) -> Option<Diagnostic> {
        let head = &path.segments[0];
        let b = crate::flow_names::FlowBuiltin::named(&head.name)?;
        let in_flow = matches!(self.a.def(cx.def).kind, DefKind::Flow(_));
        if !in_flow || !matches!(err, ResolveError::NotFound { name, .. } if *name == head.name) {
            return None;
        }
        Some(b.misplaced(path.segments.iter().map(|s| s.span), cx.text))
    }

    /// E0308 for the name of a function of the list (§11.6) that the flow
    /// `path` names before it does not generate (`src.process_inplace` in a
    /// body, after its namespace lost it, S-708): a name of no type whether
    /// it is generated or not. One generated is found, and judged by its kind.
    fn absent_fn_as_type(&self, cx: &Cx<'p>, path: &Path, err: &ResolveError, span: Span) -> Option<Diagnostic> {
        let (last, head) = path.segments.split_last()?;
        let at_last = matches!(err, ResolveError::NotFound { span, .. } if *span == last.span);
        if head.is_empty() || !at_last || !super::generated::listed_fn(&last.name) {
            return None;
        }
        let prefix = Path { segments: head.to_vec(), span: Span { end: head.last()?.span.end, ..path.span } };
        match self.a.path_end(cx.m, &prefix, cx.self_ty) {
            Ok(PathEnd::Entity(Entity::Def(d))) if self.a.def(d).as_flow().is_some() => {
                Some(kind_error(path, NameKind::Function, "a type", span))
            }
            _ => None,
        }
    }

    /// The type the name `path` at `span`, found as `entity`, makes with the
    /// arguments `args` written after it: in a type (`t`, the type written)
    /// and in an expression (`Buf::[F32].zeroed(4)`, `Pr::[U8] { a: 1 }`,
    /// §4.5), the one judgment of their kinds and count (D-15).
    pub(super) fn type_with_args(
        &mut self,
        cx: &Cx<'p>,
        entity: Entity,
        args: &[TypeId],
        (span, path): (Span, &Path),
        t: Option<TypeId>,
    ) -> TyId {
        // Where an alias is written: its right side is judged at the alias
        // (`Sema::wellformed`, S-757).
        if let (Entity::Def(d), Some(t)) = (entity, t)
            && matches!(self.a.def(d).kind, DefKind::Alias(_))
        {
            self.alias_at.insert((cx.m, t), d);
        }
        // S-24: a const generic parameter takes an integer literal or a
        // constant's name; which arguments are const depends on the entity.
        // The declared parameters, when their count is known: an argument
        // past them has no kind to judge and is not read, the E0412 of the
        // count (`Ring[F32, 4, 5]`, `P[3]`, `P[Nope]`; §4.5, S-762 (1)).
        let declared = self.declared_params(entity);
        let lowered_args: Vec<TyId> = (args.iter().enumerate())
            .map(|(i, &x)| match declared.as_ref().map(|p| p.get(i)) {
                Some(None) => self.a.types.error(),
                known => self.lower_type_arg(cx, x, known.flatten().copied().flatten()),
            })
            .collect();
        // A type of a cycle with its count is the error type; its
        // arguments are judged as written (R-327).
        if let (Entity::Def(d), Some(t)) = (entity, t)
            && self.a.decls.cyclic.contains(&d)
            && declared.as_ref().is_some_and(|p| !p.is_empty() && p.len() == lowered_args.len())
        {
            let would_be = self.a.types.intern(Ty::Named(d, lowered_args.clone()));
            self.a.decls.cyclic_at.insert((cx.m, t), would_be);
        }
        self.type_of_entity(cx, entity, lowered_args, (span, path), t)
    }

    /// The type arguments `args` written at `span` after the function `d`
    /// (`path`) for its own parameters (`id::[U8]`, §4.5,
    /// [`crate::names::body::own_params`]): the tuple of them, each lowered by
    /// the kind of its parameter ([`Self::args_of_kinds`]). Past their count
    /// none is read, the E0412 of the count with no candidate and a note of
    /// the parameters (S-306); the error type.
    fn own_args(&mut self, cx: &Cx<'p>, d: DefId, args: &[TypeId], (span, path): (Span, &Path)) -> TyId {
        let kinds = crate::names::body::own_kinds(self.a, d);
        if args.len() == kinds.len() {
            return self.args_of_kinds(cx, args, &kinds);
        }
        args.iter().zip(&kinds).for_each(|(&x, &k)| _ = self.lower_type_arg(cx, x, Some(k)));
        let name = &path.segments[path.segments.len() - 1].name;
        let d = crate::names::body::own_count_error(self.a, d, name, args.len(), (span, src(cx, span)));
        self.report(cx.def, d);
        self.a.types.error()
    }

    /// The type arguments `args`, each lowered as a constant expression or a
    /// type by `kinds` (`true` a constant), as [`Self::type_with_args`]
    /// lowers those of a type, and judged as a type argument of a `?Escape`
    /// parameter (a `Span` and a planar array stand there, no generated
    /// type, S-927; what the parameter requires of it is the call's, §4.5):
    /// the tuple of them. Of the own parameters of a
    /// function, and after a member of a value by their forms (S-981).
    fn args_of_kinds(&mut self, cx: &Cx<'p>, args: &[TypeId], kinds: &[bool]) -> TyId {
        let before = self.a.diagnostics.len();
        let read: Vec<TyId> = args.iter().zip(kinds).map(|(&x, &k)| self.lower_type_arg(cx, x, Some(k))).collect();
        for (&x, &t) in args.iter().zip(&read) {
            if self.a.diagnostics.len() > before || self.judge(cx, x, t, Pos::Lifted).is_err() {
                break;
            }
        }
        self.a.types.intern(Ty::Tuple(read))
    }

    /// E0020 for a rate written as a type `t` (`Sig[F32]`, the row
    /// `rate_as_type`, §11.3, S-120): a name of the list of
    /// [`foreign::RATE_TYPES`] with one type argument, not found (`err`;
    /// a user's `struct Sig[T]` is found). The candidate keeps the argument,
    /// with a clock after it at the type of an input or the output of the flow
    /// `cx.def` with no clock: the rate's of an input, `sample` of the output
    /// (its one clock in this version, §11.6). The argument is lowered first:
    /// an error in it, which the candidate would leave, is the error
    /// (`Some(None)`, §18.1).
    fn rate_as_type(&mut self, cx: &Cx<'p>, t: TypeId, err: &ResolveError) -> Option<Option<Diagnostic>> {
        let te = cx.ast.ty(t);
        let TypeKind::Path { path, args } = &te.kind else { return None };
        let ([seg], [arg]) = (path.segments.as_slice(), args.as_slice()) else { return None };
        let rate = ClockName::of_type_name(&seg.name)?;
        if !matches!(err, ResolveError::NotFound { name, .. } if *name == seg.name) {
            return None;
        }
        let inner = self.lower_type(cx, *arg);
        if matches!(self.a.types.get(inner), Ty::Error) {
            return Some(None);
        }
        let (whole, inside, arg) = (te.span, te.inside, cx.ast.ty(*arg).span);
        let mut kind = self.a.def(cx.def).item.map(|i| &cx.ast.item(i).kind);
        if let Some(ItemKind::Target(inner)) = kind {
            kind = Some(inner);
        }
        let clock = match kind {
            Some(ItemKind::Flow(f)) if f.ret == t && f.ret_clock.is_none() => Some(ClockName::Sample),
            Some(ItemKind::Flow(f)) if f.params.iter().any(|p| p.ty == Some(t) && p.clock.is_none()) => Some(rate),
            _ => None,
        };
        let (clock, title) = match clock {
            Some(r) => (format!(" at {}", r.name()), format!("write the rate as the clock `at {}`", r.name())),
            None => (String::new(), format!("write `{}` with no rate", src(cx, arg))),
        };
        // In parentheses the clock goes after them (`(F32) at sample`, §11.3, R-598).
        let mut edits = vec![onsa_diag::Edit::replace(Span { end: arg.start, ..inside }, "")];
        if inside.end == whole.end {
            edits.push(onsa_diag::Edit::replace(Span { start: arg.end, ..whole }, clock));
        } else {
            edits.push(onsa_diag::Edit::replace(Span { start: arg.end, ..inside }, ""));
            if !clock.is_empty() {
                edits.push(onsa_diag::Edit::replace(Span { start: whole.end, ..whole }, clock));
            }
        }
        Some(Some(foreign::report(RowId::RateAsType, cx.text, whole, vec![Fix::new(title, edits)])))
    }

    fn const_reader(&self, by: DefId) -> Option<(DefId, crate::Through)> {
        if matches!(self.a.def(by).kind, DefKind::Flow(_)) {
            return None;
        }
        let declaration = !self.flat.is_empty()
            && matches!(
                self.a.def(by).kind,
                DefKind::Const(_) | DefKind::Struct(_) | DefKind::Enum(_) | DefKind::Alias(_)
            );
        Some((by, if declaration { crate::Through::Declaration } else { crate::Through::Use }))
    }

    /// One type argument (S-24). `expect_const`: `Some(true)` for a `const`
    /// parameter, `Some(false)` for a type parameter, `None` when the entity
    /// has no declared kinds (builtins, aliases: only types are accepted).
    fn lower_type_arg(&mut self, cx: &Cx<'p>, t: TypeId, expect_const: Option<bool>) -> TyId {
        let te = cx.ast.ty(t);
        match (&te.kind, expect_const) {
            // The kind of an argument is the name stage's, whatever its form
            // (`Wrap[3]`, `Ring[F32, (F32, F32)]`; §4.5, §15.1, S-732).
            (TypeKind::ConstArg(e), Some(false) | None) => {
                // `Option[self]`: a local, as of a path (R-309).
                let chain = cx.ast.chain(*e).filter(|c| c.lists.is_empty());
                let local = chain.and_then(|c| self.local_as_type(cx, &c.path(cx.ast, c.names.len()), te.span));
                local.unwrap_or_else(|| self.wrong_kind_arg(cx, te.span, true))
            }
            (TypeKind::ConstArg(e), Some(true)) => {
                match self.read_const(cx, *e) {
                    Ok((crate::constarg::ConstU32::Value(v), _)) => self.a.types.intern(Ty::ConstVal(v)),
                    Ok((crate::constarg::ConstU32::Param(i), _)) => self.a.types.intern(Ty::Param(i)),
                    // At the reader's place (a leaf, a node), as in an array length.
                    Err(e) => {
                        self.const_error(cx.def, e);
                        self.a.types.error()
                    }
                }
            }
            (TypeKind::Path { path, args }, Some(true)) => {
                // `N` of the enclosing item, or a constant; a name of another
                // kind is E0417 or E0308 (§4.5, S-713 (a)), with type
                // arguments or not (`Wrap[F32]`, S-732). The names are the
                // names stage's (§15.1).
                let names = crate::names::body::const_path_names(self.a, cx.m, (cx.ast, cx.text), cx.consts(), path);
                let named = match names {
                    Ok(records) => crate::constarg::path(
                        self.a,
                        self.const_reader(cx.def),
                        (cx.m, cx.ast, cx.text),
                        records.as_deref(),
                        path,
                    ),
                    Err(d) => Err(crate::constarg::ConstErr::Report(d)),
                };
                // A constant with type arguments (`K[F32]`, `Rg.CAP[F32]`),
                // whatever its value reads as, held as its error is.
                let named = match named {
                    _ if args.is_empty() => named,
                    Ok(_) | Err(crate::constarg::ConstErr::Uncomputed(_)) => {
                        Err(self.not_a_const_arg(cx, te.span).into())
                    }
                    Err(crate::constarg::ConstErr::OfOwner(o, _)) => {
                        Err(crate::constarg::ConstErr::OfOwner(o, Box::new(self.not_a_const_arg(cx, te.span).into())))
                    }
                    named => named,
                };
                match named.map(|(v, _)| v) {
                    Ok(crate::constarg::ConstU32::Value(v)) => self.a.types.intern(Ty::ConstVal(v)),
                    Ok(crate::constarg::ConstU32::Param(i)) => self.a.types.intern(Ty::Param(i)),
                    Err(e) => {
                        self.const_error(cx.def, e);
                        self.a.types.error()
                    }
                }
            }
            (_, Some(true)) => self.wrong_kind_arg(cx, te.span, false),
            _ => self.lower_type(cx, t),
        }
    }

    /// The E0308 of the path `path` of the type at `span` whose head is a
    /// local, a value (§15.1, S-729, S-741), as `K.x` of a constant `K` has
    /// no members; `None` when its head is no local.
    fn local_as_type(&mut self, cx: &Cx<'p>, path: &Path, span: Span) -> Option<TyId> {
        let [head, rest @ ..] = &path.segments[..] else { return None };
        if !cx.is_local(&head.name) {
            return None;
        }
        let Some(next) = rest.first() else {
            return Some(self.not_a_type(cx, None, NameKind::Local, (span, span), path));
        };
        self.report(cx.def, member_error(head, next, NameKind::Local).into_diagnostic());
        Some(self.a.types.error())
    }

    /// E0308 for the type argument at `span`, a constant expression
    /// (`constant`) where the parameter wants a type, or a type where it
    /// wants a constant ([`arg_kind_error`]).
    fn wrong_kind_arg(&mut self, cx: &Cx<'p>, span: Span, constant: bool) -> TyId {
        self.report(cx.def, arg_kind_error(Stage::Names, span, src(cx, span), constant));
        self.a.types.error()
    }

    /// E0401 for the const argument at `span`, a constant with type
    /// arguments (`K[F32]`, a form of its kind, S-713 B4).
    fn not_a_const_arg(&self, cx: &Cx<'p>, span: Span) -> Diagnostic {
        let msg = "a `const` parameter expects an integer literal or a constant, not a type";
        Diagnostic::new(Stage::Types, Code::E0401, span, msg).with_found(src(cx, span))
    }

    /// [`declared_params`] of the type `entity` names.
    pub(super) fn declared_params(&self, entity: Entity) -> Option<Vec<Option<bool>>> {
        declared_params(self.a, entity)
    }

    fn type_of_entity(
        &mut self,
        cx: &Cx<'p>,
        entity: Entity,
        args: Vec<TyId>,
        (span, path): (Span, &onsa_syntax::ast::Path),
        t: Option<TypeId>,
    ) -> TyId {
        // With the type in the parentheses written around it, where `not_a_type` writes (§18.1).
        let at = (span, t.map_or(span, |t| cx.ast.ty(t).inside));
        let name = path.segments.last().unwrap().name.clone();
        // The count of the arguments of a type is of the types stage (§4.5, S-103).
        let arity_err = |s: &mut Self, want: usize| {
            s.report(
                cx.def,
                Diagnostic::new(
                    Stage::Types,
                    Code::E0412,
                    span,
                    format!("`{name}` takes {want} type argument(s), {} given", args.len()),
                ),
            );
            s.a.types.error()
        };
        match entity {
            Entity::Builtin(Builtin::Scalar(t)) => {
                if !args.is_empty() {
                    return arity_err(self, 0);
                }
                t
            }
            Entity::Builtin(Builtin::Generic(b)) => {
                if args.len() != b.arity() {
                    return arity_err(self, b.arity());
                }
                self.a.types.builtin(b, args)
            }
            Entity::Def(d) | Entity::Member(d) => {
                self.check_reach(cx, d, path);
                let def = &self.a.defs[d.0 as usize];
                match &def.kind {
                    // A heading a syntax error cut (S-59): its generic parameters
                    // are not known, and its uses are the error type (R-71).
                    DefKind::Struct(_) | DefKind::Enum(_) if self.a.heading_failed(d) => self.a.types.error(),
                    DefKind::Struct(_) | DefKind::Enum(_) => {
                        let want = def.generics().len();
                        if args.len() != want {
                            return arity_err(self, want);
                        }
                        // A type of a cycle (E0311, at its declaration, §18.1)
                        // is the error type, its count compared (R-323).
                        if self.a.decls.cyclic.contains(&d) {
                            return self.a.types.error();
                        }
                        self.a.types.intern(Ty::Named(d, args))
                    }
                    // An alias is never generic, so arguments are an E0412 even
                    // when it is the error type; not when the syntax error is
                    // its parameters (`type Al[T] = …`, R-274).
                    DefKind::Alias(_) if self.a.heading_failed(d) => self.a.types.error(),
                    DefKind::Alias(_) => {
                        if !args.is_empty() {
                            return arity_err(self, 0);
                        }
                        self.a.alias_reads.entry(cx.def).or_default().push(d);
                        self.alias_ty(d)
                    }
                    // An opaque type of an `extern` block, whose kind is a type.
                    DefKind::Unsupported(Declared::Type | Declared::Block) => self.a.types.error(),
                    _ => self.not_a_type(cx, Some(entity), NameKind::of_named(entity, &self.a.defs, span), at, path),
                }
            }
            Entity::Module(_) | Entity::Builtin(_) | Entity::Variant(..) => {
                self.not_a_type(cx, Some(entity), NameKind::of_named(entity, &self.a.defs, span), at, path)
            }
        }
    }

    /// E0308 for the name `path` at `span` of a type, which is of another
    /// kind `kind` (§15.1, §18.1, S-713, S-719, S-721): a value, a module, a
    /// trait, a flow (with the candidate of its state type, §11.6), what an
    /// E0200 declares, a parameter of the heading that is no type; `entity`
    /// is what the path names, if any; `inside`, the type in the parentheses
    /// written around it, where the candidate writes. The type is the error type.
    fn not_a_type(
        &mut self,
        cx: &Cx<'p>,
        entity: Option<Entity>,
        kind: NameKind,
        (span, inside): (Span, Span),
        path: &Path,
    ) -> TyId {
        let mut d = kind_error(path, kind, "a type", span);
        let shown = d.found.clone().unwrap_or_default();
        // The type arguments after the path, if any, are what changes:
        // `Sig[F32]` is `Sig.State` (§18.1, S-251). Not when `State`, of the
        // flow's visibility, would be an E0303 there (§15.1).
        if let (Some(Entity::Def(f)), NameKind::Flow) = (entity, kind)
            && cx.reach.is_none_or(|r| crate::resolve::reaches(self.a.def(f).vis, r))
        {
            let at = Span { start: path.span.end, ..inside };
            d = d.with_fix(Fix::replace(format!("write `{shown}.State`"), at, ".State"));
        }
        self.report(cx.def, d);
        self.a.types.error()
    }

    /// A type named in a heading that reaches less far than the heading
    /// (§15.1, S-144, S-665): E0303 at the name written, with no candidate.
    /// An alias is judged by the names of the type it stands for, the
    /// narrowest of them (§4.4, S-700); its right side is judged where it is
    /// declared. The type is lowered on (the name is known). A def whose kind
    /// is not known (an E0200, a member of an `extern` block) is judged too.
    // A constant named as the length of an array or a const argument is not
    // judged: it is no type, trait or effect (S-699).
    fn check_reach(&mut self, cx: &Cx<'p>, d: DefId, path: &onsa_syntax::ast::Path) {
        // Nothing reaches less far than `priv`.
        let Some(reach) = cx.reach.filter(|&r| r != Vis::Priv) else { return };
        // Every kind is named, so that a new one is judged or not by choice.
        let named = match self.a.def(d).kind {
            DefKind::Struct(_) | DefKind::Enum(_) | DefKind::Unsupported(_) => vec![d],
            DefKind::Alias(_) => {
                let t = self.alias_ty(d);
                self.a.types.named(t)
            }
            // Not a type: an E0302 of its own.
            DefKind::Fn(_)
            | DefKind::Flow(_)
            | DefKind::Const(_)
            | DefKind::Impl(_)
            | DefKind::Test { .. }
            | DefKind::Effect { .. } => vec![],
        };
        let vis = |n: DefId| self.a.def(n).vis;
        let narrowest =
            named.into_iter().reduce(|a, b| if crate::resolve::narrower(vis(a), vis(b)) == vis(a) { a } else { b });
        let Some(n) = narrowest.filter(|&n| !crate::resolve::reaches(vis(n), reach)) else { return };
        let def = self.a.def(n);
        let name = src(cx, path.span);
        let it = if n == d { "it".to_string() } else { format!("it stands for `{}`, which", self.a.shown_name(n)) };
        let msg = format!(
            "`{name}` is named in a heading seen {}, but {it} {} (§15.1)",
            crate::resolve::seen(reach),
            crate::resolve::hidden_words(def.vis)
        );
        let d = Diagnostic::new(Stage::Types, Code::E0303, path.span, msg)
            .with_found(name)
            .with_note(def.name_span, "defined here");
        self.report(cx.def, d);
    }

    /// The constant expression `e` of a type (§4.5): its names, walked by the
    /// names stage ([`crate::names::body::const_names`]) with its type
    /// arguments lowered ([`Self::listed`], S-329), then its value. The error
    /// of the names stage is reported as the walk has it; the diagnostic of
    /// type arguments, by the reader where it reads them, as in a body.
    pub(super) fn read_const(
        &mut self,
        cx: &Cx<'p>,
        e: onsa_syntax::ast::ExprId,
    ) -> Result<(crate::constarg::ConstU32, Option<DefId>), crate::constarg::ConstErr> {
        use crate::constarg::ConstErr;
        let mut names = crate::names::body::const_names(self.a, cx.m, (cx.ast, cx.text), cx.consts(), e);
        if let Some(d) = names.lower(|site| self.listed(cx, site)) {
            self.report(cx.def, d);
            return Err(ConstErr::Unknown);
        }
        let rcx = crate::constarg::ConstCx {
            reader: self.const_reader(cx.def),
            m: cx.m,
            ast: cx.ast,
            text: cx.text,
            names: &names.names,
        };
        let r = crate::constarg::expr(self.a, &rcx, e);
        names.names.all_reported(matches!(r, Ok(_) | Err(ConstErr::Unknown)), "the reader");
        r
    }

    /// [`lower_args_in_body`] in `cx`, the one lowering of the type arguments
    /// of an expression (D-15): of a body, and of a constant expression of a
    /// type (S-329). Its diagnostics are returned; the errors it holds back
    /// for the headings of `impl`s are this one's (S-304).
    fn listed(
        &mut self,
        cx: &Cx<'p>,
        (of, path, args): (&ArgsOf, &Path, &onsa_syntax::ast::TypeArgList),
    ) -> (TyId, Vec<Diagnostic>) {
        let before = self.a.diagnostics.len();
        let mut s = Sema::new(self.a, self.flat.clone());
        let span = Span { start: path.span.start, ..args.span };
        let ty = match *of {
            ArgsOf::Own(d) => s.own_args(cx, d, &args.args, (span, path)),
            ArgsOf::Member(ref kinds) => s.args_of_kinds(cx, &args.args, kinds),
            ArgsOf::Type(entity) => {
                let ty = s.type_with_args(cx, entity, &args.args, (span, path), None);
                if s.a.diagnostics.len() == before {
                    s.judge_args(cx, &args.args, ty, span);
                }
                ty
            }
        };
        let held = std::mem::take(&mut s.held_consts);
        self.held_consts.extend(held);
        (ty, self.a.diagnostics.drain(before..).collect())
    }

    /// Array length (§4.1): an integer literal, a `const` with a literal
    /// initializer, or a const generic parameter.
    fn lower_len(&mut self, cx: &Cx<'p>, e: onsa_syntax::ast::ExprId) -> Option<Len> {
        match self.read_const(cx, e) {
            Ok((crate::constarg::ConstU32::Value(v), _)) => Some(Len::Const(v)),
            Ok((crate::constarg::ConstU32::Param(i), _)) => Some(Len::Param(i)),
            Err(e) => {
                self.const_error(cx.def, e);
                None
            }
        }
    }

    /// Report the error `e` of a constant expression of `def`. One of a
    /// constant of an `impl` waits until the headings are judged, when the
    /// signatures are lowered ([`Sema::held_consts`], S-304); a body knows them.
    pub(super) fn const_error(&mut self, def: DefId, e: crate::constarg::ConstErr) {
        use crate::constarg::ConstErr;
        match e {
            ConstErr::OfOwner(owner, e) if !self.flat.is_empty() => self.held_consts.push((def, owner, *e)),
            ConstErr::OfOwner(_, e) => self.const_error(def, *e),
            ConstErr::Report(d) | ConstErr::Uncomputed(d) => self.report(def, d),
            // What a body reads and the check does not (§18.1, S-690), as `const_len`.
            ConstErr::Unknown if self.flat.is_empty() => _ = self.a.read_held.insert(def),
            ConstErr::Unknown => {}
        }
    }
}

/// The kinds of the declared parameters of the type `entity` names, when
/// their count is known (`Some(true)` a `const` one, `None` one of a
/// builtin, which takes a type).
pub(crate) fn declared_params(a: &Analysis, entity: Entity) -> Option<Vec<Option<bool>>> {
    match entity {
        Entity::Def(d) | Entity::Member(d) if !a.heading_failed(d) => {
            let def = &a.defs[d.0 as usize];
            match &def.kind {
                DefKind::Struct(_) | DefKind::Enum(_) => {
                    Some(def.generics().iter().map(|g| Some(matches!(g.kind, GenericKind::Const(_)))).collect())
                }
                DefKind::Alias(_) => Some(Vec::new()),
                _ => None,
            }
        }
        Entity::Builtin(Builtin::Scalar(_)) => Some(Vec::new()),
        Entity::Builtin(Builtin::Generic(b)) => Some(vec![None; b.arity()]),
        _ => None,
    }
}

/// The E0308 of the type argument at `span`, written `found`, of the stage
/// `stage` (§4.5, §15.1): a constant expression (`constant`) where the
/// parameter wants a type, or a type where it wants a constant. The names
/// stage judges those of a name it knows the parameters of; the types stage,
/// those of a method (S-977).
pub(crate) fn arg_kind_error(stage: Stage, span: Span, found: String, constant: bool) -> Diagnostic {
    let (is, want) = if constant { ("a constant expression", "a type") } else { ("a type", "a constant") };
    let msg = format!("`{found}` is {is}, not {want} (§4.5)");
    Diagnostic::new(stage, Code::E0308, span, msg).with_found(found)
}

/// Lower a type written inside a body (T2-5): same rules as signatures, with
/// the item's generics and `Self` in scope, and the visible locals it names
/// (`locals`, [`Cx::locals`]). Diagnostics are returned, not
/// pushed, so the body checker keeps its first-error rule. The signatures
/// are lowered: it reads them, and writes only the types it interns and
/// [`Analysis::read_held`] (the aliases are lowered, `decls`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn lower_type_in_body<'p>(
    a: &'p mut Analysis,
    m: ModId,
    ast: &'p Ast,
    text: &'p str,
    generics: &[GenericDef],
    self_ty: Option<TyId>,
    def: DefId,
    (t, locals, pos): (TypeId, HashSet<String>, Pos),
) -> (TyId, Vec<Diagnostic>) {
    let before = a.diagnostics.len();
    let flow = matches!(a.def(def).kind, DefKind::Flow(_));
    let mut s = Sema::new(a, Vec::new());
    let cx = Cx { m, ast, text, generics: generics.to_vec(), self_ty, def, reach: None, locals, flow };
    let ty = s.lower_type(&cx, t);
    // Its well-formedness at its place `pos` (§4.5, §5.3, R-37), with no
    // error of its lowering.
    if s.a.diagnostics.len() == before {
        // Its error is reported there; the type of a body is read as lowered.
        let _ = s.judge(&cx, t, ty, pos);
    }
    let diags = s.a.diagnostics.drain(before..).collect();
    (ty, diags)
}

/// The type the type arguments `args` of an expression make with the name
/// `path` before them, found as `entity` (§4.5: `Buf::[F32]` of
/// `Buf::[F32].zeroed(4)`): lowered and judged as a type of a body is
/// ([`lower_type_in_body`]), at the place of a part of a type.
pub(crate) fn lower_args_in_body<'p>(
    a: &'p mut Analysis,
    (m, ast, text): (ModId, &'p Ast, &'p str),
    (generics, self_ty, def): (&[GenericDef], Option<TyId>, DefId),
    site: (&ArgsOf, &Path, &onsa_syntax::ast::TypeArgList),
    locals: HashSet<String>,
) -> (TyId, Vec<Diagnostic>) {
    let flow = matches!(a.def(def).kind, DefKind::Flow(_));
    let cx = Cx { m, ast, text, generics: generics.to_vec(), self_ty, def, reach: None, locals, flow };
    Sema::new(a, Vec::new()).listed(&cx, site)
}
