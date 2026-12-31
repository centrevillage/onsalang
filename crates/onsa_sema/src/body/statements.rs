//! The statements: `let` and its annotation, the iteration of `for`, and
//! the places.

use super::*;

impl<'a> Checker<'a> {
    // ------------------------------------------------------------ statements

    /// One statement, then the deferred checks whose type it decided (§4.5, §4.7, S-235).
    pub(crate) fn check_stmt(&mut self, s: StmtId) -> R<()> {
        // A statement sets its own reasons (an annotation, an argument, `return`).
        self.without_why(|ck| if ck.flow.is_some() { ck.check_flow_stmt(s) } else { ck.check_stmt_inner(s) })?;
        self.check_deferred_now()
    }

    fn check_stmt_inner(&mut self, s: StmtId) -> R<()> {
        let stmt = self.ast.stmt(s);
        if let Some(part) = self.info.diverging.stmt_part(self.ast, s) {
            return Err(self.never_carried_out(stmt.span, part));
        }
        match &stmt.kind {
            StmtKind::Let { pat, ty, init, .. } => {
                let it = self.check_init(*ty, *init, self.ast.pat(*pat).span, |ck| ck.annotation_of(*pat))?;
                self.bind_pat(*pat, it, true)?;
                Ok(())
            }
            StmtKind::Var { name, ty, init, .. } => {
                let it = self.check_init(*ty, *init, name.span, |_| format!("the annotation of `{}`", name.name))?;
                let id = self.local_of(Origin::Var(s))?;
                self.bind_local(id, it, name.span)?;
                Ok(())
            }
            StmtKind::Assign { target, value } => {
                if self.unread_root(*target) {
                    return Err(self.held_stop());
                }
                if self.names.place_root(self.ast, *target).is_none() {
                    let span = self.expr(*target).span;
                    let msg = "assignment needs a place: a `var`, or a field / element of one (§5.1)";
                    let mut d = Diagnostic::new(Stage::Types, Code::E0415, span, msg).with_found(self.src(span));
                    // `(a, b) = (b, a)` (S-180): the form with `let` and one assignment each,
                    // written out when each part is a place (no tuple) and it is one line.
                    if let ExprKind::Tuple(parts) = &self.expr(*target).kind
                        && !parts.is_empty()
                    {
                        let names: Vec<String> = (0..parts.len()).map(|i| format!("v{i}")).collect();
                        let each =
                            parts.iter().zip(&names).map(|(&p, v)| format!("`{} = {v}`", self.src(self.expr(p).span)));
                        let (names, value) = (names.join(", "), self.src(self.expr(*value).span));
                        let each = each.collect::<Vec<_>>().join(", ");
                        let rule = format!(
                            "a tuple is not a place; take the value apart with `let ({names}) = {value}`, then assign each: {each} (§5.1)"
                        );
                        let words = "a tuple is not a place; take the value apart with `let`, then assign each part to its place (§5.1)";
                        let written =
                            parts.iter().all(|&p| self.names.place_root(self.ast, p).is_some()) && !rule.contains('\n');
                        d = d.with_rule(if written { rule } else { words.to_string() });
                    }
                    return Err(self.diag(d));
                }
                let tt = self.check_expr(*target, None)?;
                let why = format!("the assignment to `{}`", self.src(self.expr(*target).span));
                self.with_why(why, tt, |ck| ck.check_expr(*value, Some(tt)))?;
                Ok(())
            }
            StmtKind::For { pat, iter, body, .. } => {
                let elem = self.check_iter(*iter)?;
                self.bind_pat(*pat, elem, true)?;
                self.frames.last_mut().unwrap().loop_depth += 1;
                let unit = self.unit();
                let r = self.check_expr(*body, Some(unit));
                self.frames.last_mut().unwrap().loop_depth -= 1;
                r.map(|_| ())
            }
            StmtKind::While { cond, body } => {
                let bool_ = self.bool_();
                self.check_expr(*cond, Some(bool_))?;
                self.frames.last_mut().unwrap().loop_depth += 1;
                let unit = self.unit();
                let r = self.check_expr(*body, Some(unit));
                self.frames.last_mut().unwrap().loop_depth -= 1;
                r.map(|_| ())
            }
            StmtKind::Break | StmtKind::Continue => {
                self.within_par(stmt.span, true)?;
                if self.frames.last().unwrap().loop_depth == 0 {
                    let what = if matches!(stmt.kind, StmtKind::Break) { "break" } else { "continue" };
                    return Err(self.err(Code::E0002, stmt.span, format!("`{what}` outside a loop")));
                }
                Ok(())
            }
            StmtKind::Return(value) => {
                // S-1302 (b): before an error of the types of its value.
                self.within_par(stmt.span, false)?;
                let ret = self.exit(stmt.span, "return")?;
                match value.or(self.joined_value(s)) {
                    Some(v) => {
                        self.with_why("the result of the function".to_string(), ret, |ck| ck.check_expr(v, Some(ret)))?;
                    }
                    None => self.bare_return(stmt.span, ret)?,
                }
                Ok(())
            }
            StmtKind::Assert(e) => {
                let bool_ = self.bool_();
                self.check_expr(*e, Some(bool_))?;
                // A candidate of `shown_asserts`, kept by `finish` when its types have `Show`.
                let cmp = *e;
                if let ExprKind::Binary { op, .. } = self.expr(cmp).kind
                    && op.group() == onsa_syntax::ast::OpGroup::Comparison
                {
                    self.info.shown_asserts.insert(*e, cmp);
                }
                Ok(())
            }
            StmtKind::Expr(e) => {
                self.check_expr(*e, None)?;
                Ok(())
            }
        }
    }

    /// The annotation and the initializer of the `let` or `var` that binds
    /// at `binding`, `why` naming the annotation. A whole initializer that
    /// diverges stops here, with the binding not yet read (§7, S-268:
    /// `let (a, b) = { return 1 }` is no E0420).
    fn check_init(
        &mut self,
        ty: Option<onsa_syntax::ast::TypeId>,
        init: ExprId,
        binding: Span,
        why: impl FnOnce(&Self) -> String,
    ) -> R<TyId> {
        let it = match ty {
            Some(t) => {
                let t = self.lower_type_expr(t)?;
                let why = why(self);
                let value = self.with_why(why, t, |ck| ck.check_expr(init, Some(t)))?;
                // A recovered binding still has its written type (S-1528).
                if self.a.failed.contains_key(&self.def) && self.mentions_error(value) { t } else { value }
            }
            None => self.check_expr(init, None)?,
        };
        if self.info.diverging.expr(init) {
            return Err(self.never_bound(binding, init));
        }
        Ok(it)
    }

    /// How the note of E0416 names an annotated `let` (`the annotation of `ys``).
    fn annotation_of(&self, pat: PatId) -> String {
        match &self.ast.pat(pat).kind {
            PatKind::Bind(id) => format!("the annotation of `{}`", id.name),
            _ => "the annotation of the `let`".to_string(),
        }
    }

    /// Element type of a `for` iteration.
    fn check_iter(&mut self, iter: ExprId) -> R<TyId> {
        let span = self.ast.expr(iter).span;
        if let ExprKind::Range(r) = &self.expr(iter).kind {
            let r = *r;
            self.range_end_forms(&r)?;
            let lt = self.check_expr(r.lo, None)?;
            self.check_expr(r.hi, Some(lt))?;
            let s = self.shallow(lt);
            match self.ty(s) {
                Ty::Int(_) | Ty::Error => {}
                Ty::Param(_) if self.satisfies(s, Bound::Int) => {}
                Ty::Var(_) if self.infer.lit_of(&self.a.types, s) == Some(LitKind::Int) => {}
                Ty::Var(_) => return Err(self.known(lt, span, "range bound").unwrap_err()),
                _ => {
                    let shown = self.display(lt);
                    let msg = format!("the ends of a range are integers; found `{shown}` (§7)");
                    return Err(self.err(Code::E0401, span, msg));
                }
            }
            self.record(iter, lt);
            return Ok(lt);
        }
        let it = self.check_expr(iter, None)?;
        // A literal variable is iterated as no type of its kind is (S-860).
        let it = self.known_shape(it, span, "iterated value")?;
        match self.ty(it) {
            Ty::Array(el, _) => Ok(el),
            Ty::Builtin(BuiltinTy::Span | BuiltinTy::Buf | BuiltinTy::Array, a) => Ok(a[0]),
            Ty::Builtin(BuiltinTy::Map | BuiltinTy::Set | BuiltinTy::Str, _) => {
                Err(self.unsupported(span, Feature::Iteration, &[]))
            }
            Ty::Error => Ok(it),
            _ => {
                let shown = self.described(it);
                Err(self.err(Code::E0401, span, format!("{shown} cannot be iterated (§7)")))
            }
        }
    }

    /// The place `e` or one it is a part of is an item whose heading a syntax
    /// error cut, however its path is written (`COUNT`, `P.K`, `util.COUNT`
    /// of a `static mut` of Rust, §18.1, S-620): what it is was not read, so
    /// an assignment to it and an `inout` of it end the check of the body
    /// with no diagnostic ([`Checker::held_stop`]), as its other uses get
    /// none ([`crate::Analysis::heading_failed`]).
    pub(super) fn unread_root(&self, e: ExprId) -> bool {
        std::iter::successors(Some(e), |&p| self.ast.place_base(p)).any(|p| {
            let item = self.names.paths.get(&p);
            matches!(item, Some(&PathRes::Item { entity: Entity::Def(d) | Entity::Member(d), .. }) if self.a.heading_failed(d))
        })
    }
}
