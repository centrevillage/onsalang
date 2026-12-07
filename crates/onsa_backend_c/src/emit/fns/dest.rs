//! The values written into a C lvalue: a declaration, an assignment, an `if`, a `switch` and a `Build`.

use super::text::if_;
use super::*;

/// Where a value is stored: a C lvalue of a type, and the place of Core it is
/// of an assignment's, so that a value that is that place is not written (R-539).
pub(super) type Dest<'d> = (&'d str, CTy, Option<&'d Place>);

impl<'a, 'm> FnEmitter<'a, 'm> {
    /// `T name = e;` or `T name;` followed by construction in place, or of
    /// an `Unset`, alone (V-27: it is written before it is read).
    pub(super) fn declare(&mut self, name: &str, ty: CTy, e: &Expr) -> R<()> {
        let tn = self.cx.names.name(ty);
        if matches!(self.kind(ty), TyKind::Buf(_)) {
            return Err(unsupported(e.span, Feature::Buf, &[]));
        }
        if let ExprKind::Unset = e.kind {
            self.line(&format!("{tn} {name};"));
            return Ok(());
        }
        if let Some(set) = self.apart(e) {
            return self.build_new(name, ty, e, &set);
        }
        if self.direct_call(e).is_none() && needs_construction(e, &self.cx.m.tys) {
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
        if let Some((f, args)) = self.direct_call(e) {
            return self.call_value(f, args);
        }
        match &e.kind {
            ExprKind::IfExpr { .. } | ExprKind::Switch { .. } | ExprKind::Build { .. } => self.named(e),
            _ => self.expr(e),
        }
    }

    /// A call a root writes as it is: of a function that returns neither an
    /// aggregate through `out` nor `()`.
    fn direct_call<'e>(&self, e: &'e Expr) -> Option<(FnId, &'e [onsa_core::Arg])> {
        match &e.kind {
            ExprKind::Call { fn_, args } if !self.cx.m.fn_(*fn_).sret && e.ty != Types::UNIT => Some((*fn_, args)),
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
        let itself = place.zip(e.read_place()).is_some_and(|(p, q)| p.same_path(&q));
        let result = matches!(place, Some(Place::Local(l)) if Some(*l) == self.def.ret_local);
        if result && itself {
            return Ok(());
        }
        let form = matches!(e.kind, ExprKind::IfExpr { .. } | ExprKind::Switch { .. });
        self.out_named.set(self.out_named.get() || result && !form && !matches!(e.kind, ExprKind::Panic { .. }));
        if let Some(set) = self.apart(e) {
            return self.build(d, e, &set);
        }
        self.assign_value(d, e, result, itself)
    }

    /// [`Self::assign_to`] of a value not built apart: `result` when `d` is
    /// the local of the result, `itself` when `e` reads the place `d` is.
    pub(super) fn assign_value(
        &mut self,
        d @ (target, ty, _): Dest<'_>,
        e: &Expr,
        result: bool,
        itself: bool,
    ) -> R<()> {
        match &e.kind {
            ExprKind::Zeroed if self.cx.m.tys.is_aggregate(ty) => {
                let bulk = match self.kind(ty) {
                    TyKind::Struct(id) => self.cx.bulk.get(id).cloned(),
                    _ => None,
                };
                match bulk {
                    Some(b) if result => {
                        // The bulk pointer is set by the caller; zero both regions.
                        self.open("{");
                        self.line(&format!("void* onsa_b = {target}.bulk;"));
                        self.line(&format!("memset(&{target}, 0, sizeof {target});"));
                        self.line(&format!("{target}.bulk = onsa_b;"));
                        self.line(&format!("{} memset(onsa_b, 0, sizeof({}));", if_("onsa_b"), b.struct_name));
                        self.close("}");
                    }
                    Some(_) => {
                        return Err(unsupported(e.span, Feature::BulkBuild, &[]));
                    }
                    None => self.line(&format!("memset(&{target}, 0, sizeof {target});")),
                }
                Ok(())
            }
            ExprKind::Call { fn_, args } if self.cx.m.fn_(*fn_).sret => {
                let call = self.call_args(*fn_, args)?;
                let name = self.cx.fn_name(*fn_).to_string();
                let mut all = vec![format!("&{target}")];
                all.extend(call);
                self.line(&format!("{name}({});", all.join(", ")));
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
            ExprKind::Build { var, n, body } => self.build_into(d, (*var, *n), body),
            ExprKind::Panic { msg: m, .. } => {
                self.panic_stmt(*m, e.span);
                Ok(())
            }
            _ => {
                if let TyKind::Struct(id) = self.kind(ty)
                    && self.cx.bulk.contains_key(id)
                {
                    return Err(unsupported(e.span, Feature::BulkCopy, &[]));
                }
                if itself {
                    return self.expr_stmt(e);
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
fn needs_construction(e: &Expr, tys: &Types) -> bool {
    match &e.kind {
        ExprKind::Zeroed => tys.is_aggregate(e.ty),
        ExprKind::Call { .. } | ExprKind::IfExpr { .. } | ExprKind::Switch { .. } | ExprKind::Panic { .. } => true,
        ExprKind::Build { .. } => true,
        _ => false,
    }
}
