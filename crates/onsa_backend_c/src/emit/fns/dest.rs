//! The values written into a C lvalue: a declaration, an assignment, an `if`, a `switch` and a `Build`.

use super::text::if_;
use super::*;

/// Where a value is stored: a C lvalue of a type, and the place of Core it is
/// of an assignment's, so that a value that is that place is not written (R-539).
pub(super) type Dest<'d> = (&'d str, CTy, Option<&'d Place>);

impl<'a, 'm> FnEmitter<'a, 'm> {
    /// `T name = e;` or `T name;` followed by construction in place, or
    /// just the declaration for an omitted initializer (V-27, V-39).
    pub(super) fn declare(&mut self, name: &str, ty: CTy, init: Option<&Expr>) -> R<()> {
        let tn = self.cx.names.name(ty);
        let Some(e) = init else {
            self.line(&format!("{tn} {name};"));
            return Ok(());
        };
        if let Some(set) = self.apart(e) {
            return self.build_new(name, ty, e, &set);
        }
        if self.direct_call(e).is_none() && needs_construction(e) {
            self.line(&format!("{tn} {name};"));
            self.assign_into(name, ty, e)
        } else {
            let v = self.root_value(e)?;
            self.line(&format!("{tn} {name} = {v};"));
            Ok(())
        }
    }

    /// The C value of `e` at a root (V-09: the value of a `let`, of an
    /// assignment, of a `return` and of the body). A call there is written as
    /// it is (`T x = f(…);`, `x = f(…);`, `return f(…);`): C does not order it
    /// with the place written, which then has no checked index (V-10) and
    /// reads no value the call writes (V-30). A form is built in a temporary;
    /// the normal form has no block of a value (V-09).
    pub(super) fn root_value(&mut self, e: &Expr) -> R<String> {
        if let Some((callee, args)) = self.direct_call(e) {
            return self.call_value(callee, args, e.span);
        }
        match &e.kind {
            ExprKind::IfExpr { .. } | ExprKind::Switch { .. } | ExprKind::Exits { .. } | ExprKind::Build { .. } => {
                self.named(e)
            }
            _ => self.expr(e),
        }
    }

    /// A call a root writes as it is: of a function that returns neither an
    /// aggregate through `out` nor `()`.
    fn direct_call<'e>(&self, e: &'e Expr) -> Option<(&'e Callee, &'e [onsa_core::Arg])> {
        match &e.kind {
            ExprKind::Call { callee, args } if !self.sret(callee) && e.ty != Types::UNIT => Some((callee, args)),
            _ => None,
        }
    }

    /// Store the value of `e` into the C lvalue `target` of type `ty`.
    pub(super) fn assign_into(&mut self, target: &str, ty: CTy, e: &Expr) -> R<()> {
        self.assign_to((target, ty, None), e)
    }

    /// Store the value of `e` into `d`; of a form, into `d` at each value of
    /// it; of a literal built apart, element by element ([`Self::build`]).
    pub(super) fn assign_to(&mut self, d @ (_, _, place): Dest<'_>, e: &Expr) -> R<()> {
        // The place itself (`p = if c { … } else { p }`): read, not written
        // (S-288); of the result, the local built in it (NRVO), nothing.
        let itself = place.is_some_and(|p| self.def.same_storage(p, e));
        let result = matches!(place, Some(Place::Local(l)) if Some(*l) == self.def.result_local());
        // A plain self-assignment still supplies a C use (R-539).
        if itself
            && (result
                || place.is_some_and(|p| !self.def.homes_of(p.root()).is_empty())
                || e.read_place().is_some_and(|p| !self.def.homes_of(p.root()).is_empty()))
        {
            return Ok(());
        }
        let form = matches!(e.kind, ExprKind::IfExpr { .. } | ExprKind::Switch { .. } | ExprKind::Exits { .. });
        self.out_named.set(self.out_named.get() || result && !form && !matches!(e.kind, ExprKind::Panic { .. }));
        if let (Some(Place::Local(l)), ExprKind::Tuple(xs)) = (place, &e.kind)
            && self.split.contains_key(l)
        {
            for (k, x) in (0..).zip(xs) {
                let field = Place::Field(Box::new(Place::Local(*l)), k);
                let (ty, target) = self.place(&field)?;
                self.assign_to((&target, ty, Some(&field)), x)?;
            }
            return Ok(());
        }
        let mut skip = HashSet::new();
        if let Some(p) = place {
            self.def.same_fields(p, e, |x| {
                skip.insert(std::ptr::from_ref(x));
            });
        }
        if let Some(set) = self.apart(e).or_else(|| (!skip.is_empty()).then(HashSet::new)) {
            return self.build(d, e, &set, &skip);
        }
        self.assign_value(d, e, itself)
    }

    /// [`Self::assign_to`] of a value not built apart: `itself` when `e`
    /// reads the place `d` is.
    pub(super) fn assign_value(&mut self, d @ (target, _, place): Dest<'_>, e: &Expr, itself: bool) -> R<()> {
        match &e.kind {
            ExprKind::Call { callee, args } if self.sret(callee) => {
                let call = self.call_text(callee, args, e.span, Some(target))?;
                self.line(&format!("{call};"));
                Ok(())
            }
            ExprKind::IfExpr { cond, then, else_ } => {
                let cs = self.condition(cond)?.0;
                self.open(&format!("{} {{", if_(&cs)));
                self.block_into(then, Some(d))?;
                self.indent -= 1;
                self.line("} else {");
                self.indent += 1;
                self.block_into(else_, Some(d))?;
                self.close("}");
                Ok(())
            }
            ExprKind::Switch { scrutinee, arms, default } => {
                let s = self.lvalue(scrutinee)?;
                self.switch_into(&s, arms, default.as_ref(), Some(d))
            }
            ExprKind::Exits { arms } => self.exits(arms, Some(d)),
            ExprKind::Build { var, n, body, .. } => self.build_into(d, (*var, *n), body),
            ExprKind::Panic { msg: m, .. } => {
                self.panic_stmt(*m, e.span);
                Ok(())
            }
            _ => {
                if itself {
                    return self.expr_stmt(e);
                }
                // The caller may give the `reuse` argument as the result's storage.
                if let (Some(p), Some(b), Some(r)) = (place, self.def.reuse, self.def.result_local())
                    && self.def.reused_copy(p, e)
                {
                    let (out, src) = (&self.local(r)?.name, &self.local(b)?.name);
                    self.line(&format!("if ({out} != {src}) {{ (*{out}) = (*{src}); }}"));
                    return Ok(());
                }
                let v = self.root_value(e)?;
                self.line(&format!("{target} = {v};"));
                Ok(())
            }
        }
    }

    /// A `Build` (V-36) in `d`: a C loop of its variable below `n`, each
    /// value made in its element of the place named once
    /// ([`Self::written_apart`]), which needs no check; of `n == 0`, the
    /// initializer of an array of none (R-432). No jump leaves its body.
    fn build_into(&mut self, d @ (target, ty, _): Dest<'_>, (var, n): (LocalId, u32), body: &Block) -> R<()> {
        let TyKind::Array(et, _) = *self.kind(ty) else { return Err(internal("a `Build` of a type not an array")) };
        if n == 0 {
            let (init, tn) = (crate::emit::consts::array_init(self.cx, ty, &[]), self.cx.names.name(ty));
            self.line(&format!("{target} = ({tn}){init};"));
            return Ok(());
        }
        let target = self.written_apart(d);
        let i = self.fresh_local(var);
        self.locals.insert(var, LocalC { name: i.clone(), ptr: false });
        self.looped(|me| {
            me.open(&format!("for (uint32_t {i} = UINT32_C(0); {i} < UINT32_C({n}); {i}++) {{"));
            me.block_into(body, Some((&format!("{target}.a[{i}]"), et, None)))?;
            me.close("}");
            Ok(())
        })
    }

    /// Emit a block's statements; its value goes to `target` (or is dropped).
    pub(super) fn block_into(&mut self, b: &Block, target: Option<Dest<'_>>) -> R<()> {
        for s in &b.stmts {
            self.stmt(s)?;
        }
        if let Some(v) = &b.value
            && !b.diverges()
        {
            match target {
                Some(d) => self.assign_to(d, v)?,
                None => self.expr_stmt(v)?,
            }
        }
        Ok(())
    }

    pub(super) fn switch_into(
        &mut self,
        s: &str,
        arms: &[(u32, Block)],
        default: Option<&Block>,
        target: Option<Dest<'_>>,
    ) -> R<()> {
        // Every tag is covered when there is no default (Core's `Switch`): the
        // last arm is then the `else`, so a value it assigns is assigned on every
        // path (no `-Wsometimes-uninitialized`, R-145).
        let last_is_else = default.is_none();
        // No `if` reads the tag: the scrutinee is still evaluated, once, here
        // (its checks, §3.5, as the interpreter; a name of it used, R-559).
        if arms.is_empty() || (arms.len() == 1 && last_is_else) {
            self.line(&format!("(void)({s});"));
        }
        for (i, (tag, b)) in arms.iter().enumerate() {
            let last = i == arms.len() - 1;
            let head = if i == 0 && last && last_is_else {
                "{".to_string()
            } else if i == 0 {
                format!("{} {{", if_(&format!("{s}.tag == {tag}")))
            } else if last && last_is_else {
                "} else {".to_string()
            } else {
                format!("}} else {} {{", if_(&format!("{s}.tag == {tag}")))
            };
            if i == 0 {
                self.open(&head);
            } else {
                self.indent -= 1;
                self.line(&head);
                self.indent += 1;
            }
            self.block_into(b, target)?;
        }
        if let Some(d) = default {
            if arms.is_empty() {
                self.open("{");
            } else {
                self.indent -= 1;
                self.line("} else {");
                self.indent += 1;
            }
            self.block_into(d, target)?;
        }
        self.close("}");
        Ok(())
    }
}

/// Expressions that are built in place rather than assigned from a C expression.
fn needs_construction(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::Call { .. }
            | ExprKind::IfExpr { .. }
            | ExprKind::Switch { .. }
            | ExprKind::Exits { .. }
            | ExprKind::Panic { .. }
            | ExprKind::Build { .. }
    )
}
