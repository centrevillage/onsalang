//! The statements, and the expressions evaluated for their effects.

use super::dest::Dest;
use super::text::{if_, while_, whole};
use super::*;

impl<'a, 'm> FnEmitter<'a, 'm> {
    // -------------------------------------------------------- statements

    /// A statement; of a loop, with the flags of the jumps past it ([`Self::looped`]).
    pub(super) fn stmt(&mut self, s: &Stmt) -> R<()> {
        match s.kind {
            StmtKind::While(..) | StmtKind::ForRange { .. } => self.looped(|me| me.stmt_of(s)),
            _ => self.stmt_of(s),
        }
    }

    fn stmt_of(&mut self, s: &Stmt) -> R<()> {
        match &s.kind {
            StmtKind::Let(l, e) => {
                if Some(*l) == self.def.result_local()
                    && let Some(b) = self.def.reuse
                {
                    let (out, src) = (&self.local(*l)?.name, &self.local(b)?.name);
                    self.line(&format!("if ({out} != {src}) {{ (*{out}) = (*{src}); }}"));
                    return Ok(());
                }
                // A home is never hoisted (V-38). Bind its lvalue where
                // the Let sees it, before emitting the initializer.
                let homes = self.def.homes_of(*l);
                if let Some(y) = homes.first().and_then(|h| h.save) {
                    let x = self.saved[&y];
                    let ExprKind::Index { base, index, bounds } = &x.kind else { unreachable!() };
                    let TyKind::Array(_, n) = self.kind(base.ty) else { unreachable!() };
                    let (a, i) = (self.lvalue(base)?, self.expr(index)?);
                    let (temp, tn) = self.temp(x.ty);
                    let value = match bounds {
                        Bounds::Checked => format!("{i} < UINT32_C({n}) ? {a}.a[{i}] : 0"),
                        Bounds::Known => format!("{a}.a[{i}]"),
                    };
                    self.line(&format!("{tn} {temp} = {value};"));
                    self.saved_names.insert(y, temp);
                }
                if let Some(temp) = self.saved_names.remove(l) {
                    let ExprKind::Index { base, index, bounds } = &e.kind else { unreachable!() };
                    if *bounds == Bounds::Checked {
                        let TyKind::Array(_, n) = self.kind(base.ty) else { unreachable!() };
                        let i = self.expr(index)?;
                        let loc = self.loc(e.span);
                        self.line(&format!("(void)onsa__idx({i}, UINT32_C({n}), {loc});"));
                    }
                    if self.def.hoisted.contains(l) {
                        self.line(&format!("{} = {temp};", self.local(*l)?.lvalue()));
                        return Ok(());
                    }
                    let name = self.fresh_local(*l);
                    let tn = self.cx.names.name(e.ty);
                    self.line(&format!("{tn} {name} = {temp};"));
                    self.locals.insert(*l, LocalC { name, ptr: false });
                    if let Some(void) = self.unread_use(Bound::Stmt(s), &self.local(*l)?.name) {
                        self.line(&void);
                    }
                    return Ok(());
                }
                if homes.first().is_some_and(|h| h.part.is_some()) {
                    let TyKind::Tuple(ts) = self.kind(e.ty) else { unreachable!() };
                    let mut names = vec![];
                    let mut fields = homes.iter().peekable();
                    for (k, &t) in (0..).zip(ts.iter()) {
                        if let Some(h) = fields.next_if(|h| h.part == Some(k)) {
                            names.push(self.place(&h.at)?.1);
                        } else {
                            let (name, tn) = self.temp(t);
                            self.line(&format!("{tn} {name};"));
                            self.line(&format!("(void)&{name};"));
                            names.push(name);
                        }
                    }
                    self.split.insert(*l, names);
                    // Only the projections have lvalues, even inside a choice.
                    return self.assign_to(("", e.ty, Some(&Place::Local(*l))), e);
                }
                // V-39 keeps the binding, but needs no initial store.
                let init = (!self.def.skips_fill(*l) && !matches!(e.kind, ExprKind::Unset)).then_some(e);
                let name;
                if let [h] = homes {
                    (_, name) = self.place(&h.at)?;
                    self.locals.insert(*l, LocalC { name: name.clone(), ptr: false });
                    if let Some(e) = init {
                        self.store_in(*l, e)?;
                    }
                } else if self.def.hoisted.contains(l) || Some(*l) == self.def.result_local() {
                    return init.map_or(Ok(()), |e| self.store_in(*l, e));
                } else {
                    let ty = self.local_ty(*l);
                    name = self.fresh_local(*l);
                    self.locals.insert(*l, LocalC { name: name.clone(), ptr: false });
                    self.declare(&name, ty, init)?;
                }
                if let Some(void) = self.unread_use(Bound::Stmt(s), &name) {
                    if init.is_none() {
                        self.line(&format!("(void)&{name};"));
                    } else {
                        self.line(&void);
                    }
                }
                Ok(())
            }
            StmtKind::Assign(p, e) => {
                let (ty, target) = self.place(p)?;
                self.assign_to((&target, ty, Some(p)), e)
            }
            // `T* r = &g.a[…];` (`const` of an alias not written through, which
            // may name a borrowed parameter's place), and a use of it is `(*r)`,
            // as of an `inout` or a borrowed parameter.
            StmtKind::Alias(l, p) => {
                let qualifier = match self.def.locals[l.0 as usize].kind {
                    onsa_core::LocalKind::Alias { write: true } => "",
                    onsa_core::LocalKind::Alias { write: false } => "const ",
                    onsa_core::LocalKind::Value | onsa_core::LocalKind::Unowned => {
                        return Err(internal("an alias of a local of a value"));
                    }
                };
                // Of a `Pick`, its pointer of the alias's qualifier.
                let (_, target) = match p {
                    Place::Pick { choice, alts } => self.pick(choice, alts, qualifier)?,
                    p => self.place(p)?,
                };
                let tn = self.cx.names.name(self.local_ty(*l));
                let name = self.fresh_local(*l);
                self.line(&format!("{qualifier}{tn}* {name} = &{target};"));
                if let Some(void) = self.unread_use(Bound::Stmt(s), &name) {
                    self.line(&void);
                }
                self.locals.insert(*l, LocalC { name, ptr: true });
                Ok(())
            }
            StmtKind::Expr(e) => self.expr_stmt(e),
            StmtKind::If(c, a, b) => {
                let cs = self.condition(c)?.0;
                self.open(&format!("{} {{", if_(&cs)));
                self.block_into(a, None)?;
                if b.stmts.is_empty() && b.value.is_none() {
                    self.close("}");
                } else {
                    self.indent -= 1;
                    self.line("} else {");
                    self.indent += 1;
                    self.block_into(b, None)?;
                    self.close("}");
                }
                Ok(())
            }
            StmtKind::While(c, b) => {
                // The condition may need statements (a call, V-10): evaluate it inside the loop. They hold
                // no `break` nor `continue` (V-09: no form in the condition).
                let mark = self.out.len();
                let saved_indent = self.indent;
                self.indent += 1;
                let cs = self.condition(c)?;
                let cond_stmts = self.out.split_off(mark);
                self.indent = saved_indent;
                if cond_stmts.is_empty() {
                    self.open(&format!("{} {{", while_(&cs.0)));
                } else {
                    self.open("for (;;) {");
                    self.out.push_str(&cond_stmts);
                    self.line(&format!("{} break;", if_(&format!("!({})", whole(cs)))));
                }
                self.block_into(b, None)?;
                self.close("}");
                Ok(())
            }
            StmtKind::ForRange { local, lo, hi, body, inclusive } => {
                let los = self.range_end(lo, true)?;
                let his = self.range_end(hi, !*inclusive)?;
                let ty = self.local_ty(*local);
                let tn = self.cx.names.name(ty);
                let i = self.fresh_local(*local);
                self.locals.insert(*local, LocalC { name: i.clone(), ptr: false });
                let head = if *inclusive {
                    // `g` is 1 while `i` is below `hi`: compared before the
                    // step (where a `continue` goes), `i` stops at `hi`, the
                    // type's maximum too (S-257), and `lo > hi` runs none.
                    let (g, _) = self.temp(ty);
                    format!("{tn} {i} = {los}, {g} = ({tn})({i} <= {his}); {g}; {g} = ({tn})({i} != {his}), {i} += {g}")
                } else {
                    format!("{tn} {i} = {los}; {i} < {his}; {i}++")
                };
                self.open(&format!("for ({head}) {{"));
                self.block_into(body, None)?;
                self.close("}");
                Ok(())
            }
            StmtKind::Leave(v) => self.leave(v.as_ref()),
            StmtKind::Drop { .. } => Err(internal("a drop after the C unit check")),
            StmtKind::Break(n) => self.jump(true, *n),
            StmtKind::Continue(n) => self.jump(false, *n),
            StmtKind::Return(None) => {
                self.line("return;");
                Ok(())
            }
            StmtKind::Return(Some(e)) => {
                if let Some(r) = self.def.result_local() {
                    self.store_in(r, e)?;
                    self.line("return;");
                } else if self.def.ret == Types::UNIT {
                    self.expr_stmt(e)?;
                    self.line("return;");
                } else {
                    let v = self.root_value(e)?;
                    self.line(&format!("return {v};"));
                }
                Ok(())
            }
        }
    }

    /// The C loop `write` writes, the flags of the jumps past it before it,
    /// each tried after it (those of `break`s first), as a jump past one
    /// body of a loop fewer ([`Self::jump`]).
    pub(super) fn looped(&mut self, write: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let mark = self.out.len();
        self.loops.push(Vec::new());
        write(self)?;
        let mut jumps = self.loops.pop().unwrap_or_default();
        if jumps.is_empty() {
            return Ok(());
        }
        jumps.sort_by_key(|j| (!j.brk, j.n));
        let text = self.out.split_off(mark);
        jumps.iter().for_each(|j| self.line(&format!("bool {} = false;", j.flag)));
        self.out.push_str(&text);
        for j in jumps {
            self.open(&format!("{} {{", if_(&j.flag)));
            self.jump(j.brk, j.n)?;
            self.close("}");
        }
        Ok(())
    }

    /// A `break` (when `brk`) or a `continue` past `n` bodies of loops (V-07):
    /// past none, the one of C; else the flag of the C loop it is in for it
    /// set ([`Self::looped`]), and that loop left.
    fn jump(&mut self, brk: bool, n: u32) -> R<()> {
        let Some(m) = n.checked_sub(1) else {
            self.line(if brk { "break;" } else { "continue;" });
            return Ok(());
        };
        let jumps = self.loops.last().ok_or_else(|| internal("a jump past a loop in no loop"))?;
        let flag = match jumps.iter().find(|j| j.brk == brk && j.n == m) {
            Some(j) => j.flag.clone(),
            None => {
                let flag = self.flag(usize::from(!brk));
                self.loops.last_mut().into_iter().for_each(|js| js.push(Jump { brk, n: m, flag: flag.clone() }));
                flag
            }
        };
        self.line(&format!("{flag} = true;"));
        self.line("break;");
        Ok(())
    }

    /// The arms of an `Exits` one after another, each a block of its own
    /// (an arm of no guard is `if (t) { …; goto … }`, so the comparisons of
    /// a local with literals stay a chain C may make a `switch` of), then the
    /// label its `Leave`s go to ([`Self::leave`]), when one does: C warns of
    /// a label no `goto` names. A `goto` forward out of the blocks passes no
    /// declaration in scope at the label. A C block is no loop, so a `break`
    /// or a `continue` of an arm is of the loop around (R-554). The value
    /// of a `Leave` goes to `d` (none: nowhere).
    pub(super) fn exits(&mut self, arms: &[Block], d: Option<Dest<'_>>) -> R<()> {
        self.exits.push((None, d.map(|(t, ty, p)| (t.to_string(), ty, p.cloned()))));
        for b in arms {
            self.open("{");
            self.block_into(b, None)?;
            self.close("}");
        }
        if let Some((Some(label), _)) = self.exits.pop() {
            self.line(&format!("{label}:;"));
        }
        Ok(())
    }

    /// A `Leave` (V-07: at the end of an arm, past no loop): its value put
    /// where that of the innermost `Exits` goes ([`Self::exits`]), then the
    /// `goto` to the label after it, named at its first `Leave`, apart from
    /// the others of the function. The one place a `Leave` is written.
    fn leave(&mut self, v: Option<&Expr>) -> R<()> {
        let to = self.exits.last().ok_or_else(|| internal("a `Leave` in no `Exits`"))?.1.clone();
        match (v, &to) {
            (Some(v), Some((t, ty, p))) => self.assign_to((t, *ty, p.as_ref()), v)?,
            (Some(v), None) => self.expr_stmt(v)?,
            (None, _) => {}
        }
        let labels = &mut self.labels;
        let at = self.exits.last_mut().ok_or_else(|| internal("a `Leave` in no `Exits`"))?;
        let label = at.0.get_or_insert_with(|| {
            *labels += 1;
            format!("onsa__m{labels}")
        });
        let line = format!("goto {label};");
        self.line(&line);
        Ok(())
    }

    /// An end of a `for`, evaluated once before it (§3.5, S-188, R-535): in
    /// a temporary, but a local, which its body does not write (V-24), and a
    /// literal when `literal_kept` (the `hi` of `..=` is not: `i <= 255` of
    /// a `U8` is always true, a `-Wtype-limits` of GCC). An `inout`
    /// parameter is read through its pointer, which a write of the body may
    /// alias for C: it is in a temporary, read once (W8-03 U7b2/b M1).
    fn range_end(&mut self, e: &Expr, literal_kept: bool) -> R<String> {
        let s = self.expr(e)?;
        let inout = |l: &LocalId| self.def.params.iter().any(|p| p.local == *l && p.mode == Mode::Inout);
        if matches!(&e.kind, ExprKind::Local(l) if !inout(l)) || literal_kept && matches!(e.kind, ExprKind::Lit(_)) {
            return Ok(s);
        }
        let (t, tn) = self.temp(e.ty);
        self.line(&format!("{tn} {t} = {s};"));
        Ok(t)
    }

    /// A value of type `ty` where the code never comes (after a `panic` or
    /// a `return`): C still wants one.
    pub(super) fn never_read(&mut self, ty: CTy) -> String {
        if let Some(z) = zero_scalar(self.kind(ty)) {
            return z;
        }
        let (t, tn) = self.temp(ty);
        self.line(&format!("{tn} {t};"));
        self.line(&format!("memset(&{t}, 0, sizeof {t});"));
        t
    }

    pub(super) fn panic_stmt(&mut self, m: onsa_core::MsgId, span: Span) {
        let msg = self.cx.msg(&self.cx.m.messages[m.0 as usize]);
        let loc = self.loc(span);
        self.line(&format!("onsa__panic({msg}, {loc});"));
    }

    /// An expression evaluated for its effects only.
    pub(super) fn expr_stmt(&mut self, e: &Expr) -> R<()> {
        match &e.kind {
            ExprKind::Call { callee, args } => {
                if self.sret(callee) {
                    let (t, tn) = self.temp(e.ty);
                    self.line(&format!("{tn} {t};"));
                    return self.assign_into(&t, e.ty, e);
                }
                let call = self.call_value(callee, args, e.span)?;
                self.line(&format!("{call};"));
                Ok(())
            }
            // A primitive of `()` writes its own statement.
            ExprKind::Prim { .. } => {
                let v = self.expr(e)?;
                if e.ty != Types::UNIT {
                    self.line(&format!("(void)({v});"));
                }
                Ok(())
            }
            ExprKind::Panic { msg: m, .. } => {
                self.panic_stmt(*m, e.span);
                Ok(())
            }
            ExprKind::IfExpr { cond, then, else_ } => {
                let cs = self.condition(cond)?.0;
                self.open(&format!("{} {{", if_(&cs)));
                self.block_into(then, None)?;
                self.indent -= 1;
                self.line("} else {");
                self.indent += 1;
                self.block_into(else_, None)?;
                self.close("}");
                Ok(())
            }
            ExprKind::Switch { scrutinee, arms, default } => {
                let s = self.lvalue(scrutinee)?;
                self.switch_into(&s, arms, default.as_ref(), None)
            }
            ExprKind::Exits { arms } => self.exits(arms, None),
            // Built in a temporary, which nothing reads.
            ExprKind::Build { .. } => {
                let t = self.named(e)?;
                self.line(&format!("(void){t};"));
                Ok(())
            }
            // A local read for nothing (a comparison Core folded, S-288) is still a use of it;
            // so is one moved for nothing (the arm of an assignment of itself, W8-04).
            ExprKind::Local(_) | ExprKind::Move(Place::Local(_)) => {
                let v = self.expr(e)?;
                self.line(&format!("(void){v};"));
                Ok(())
            }
            ExprKind::Lit(_) | ExprKind::Const(_) => Ok(()),
            _ => {
                let v = self.expr(e)?;
                self.line(&format!("(void)({v});"));
                Ok(())
            }
        }
    }

    /// The C function a call names, evaluated first (Core's order), and its
    /// arguments, left to right ([`Self::passed`]). A value of a `fn` type is
    /// called through its C pointer, one of a `fn!` type through its pair, once.
    fn call_parts(&mut self, callee: &Callee, args: &[onsa_core::Arg], span: Span) -> R<(Head<'m>, Vec<String>)> {
        let m = self.cx.m;
        let (head, params): (Head, Vec<(Mode, CTy)>) = match callee {
            Callee::Fn(g) => {
                let f = self.cx.fn_name(*g).to_string();
                (Head::Fn(f), m.fn_(*g).params.iter().map(|p| (p.mode, p.ty)).collect())
            }
            Callee::Value(x) => match self.kind(x.ty) {
                // The text of `expr` is a whole operand: a name, a postfix form, in parentheses.
                TyKind::FnPtr(sig) => (Head::Fn(self.expr(x)?), sig.params.clone()),
                TyKind::Closure(sig) => (Head::Pair(self.once(x)?, sig), sig.params.clone()),
                _ => onsa_diag::internal::bug(
                    Some(span),
                    "internal C backend error: a call of a value of no function type",
                ),
            },
        };
        let out = args.iter().zip(params).map(|(a, (mode, ty))| self.passed(mode, ty, &a.expr, a.mode));
        Ok((head, out.collect::<R<_>>()?))
    }

    /// The C text of an argument `e` of a parameter `(mode, ty)`, given as
    /// `given`: a value as it is, and a place the callee reads or writes
    /// through a pointer, `&` its lvalue.
    pub(super) fn passed(&mut self, mode: Mode, ty: CTy, e: &Expr, given: Mode) -> R<String> {
        Ok(if !mode.by_address(&self.cx.m.tys, ty) {
            self.expr(e)?
        } else if given == Mode::Inout && shape(e) == Shape::Literal {
            // A literal of the places an `inout` argument writes (§5.3, §11.6), as N6 leaves it.
            format!("&{}", self.named(e)?)
        } else {
            format!("&{}", self.lvalue(e)?)
        })
    }

    /// The C call of `callee`, of `out` first if it returns through it
    /// (§12.7): `f(args)`; of a pair, its function of the environment if it
    /// has one, else that of its type (C11 6.3.2.3 8, [`type_def`]).
    pub(super) fn call_text(
        &mut self,
        callee: &Callee,
        args: &[onsa_core::Arg],
        span: Span,
        out: Option<&str>,
    ) -> R<String> {
        let (head, call) = self.call_parts(callee, args, span)?;
        let all: Vec<String> = out.map(|o| format!("&{o}")).into_iter().chain(call).collect();
        Ok(match head {
            Head::Fn(f) => format!("{f}({})", all.join(", ")),
            Head::Pair(v, sig) => {
                let (with, plain) = (fn_ptr_c(self.cx, sig, true, ""), fn_ptr_c(self.cx, sig, false, ""));
                let env: Vec<String> = all.iter().cloned().chain([format!("{v}.env")]).collect();
                let (env, all) = (env.join(", "), all.join(", "));
                format!("({v}.env ? (({with}){v}.f)({env}) : (({plain}){v}.f)({all}))")
            }
        })
    }

    /// The C call of a function that returns no aggregate through `out`: `f(args)`.
    pub(super) fn call_value(&mut self, callee: &Callee, args: &[onsa_core::Arg], span: Span) -> R<String> {
        self.call_text(callee, args, span, None)
    }

    /// Whether a call of `callee` writes its result through `out` (§12.7).
    pub(super) fn sret(&self, callee: &Callee) -> bool {
        match callee {
            Callee::Fn(g) => self.cx.m.fn_(*g).sret,
            Callee::Value(x) => {
                matches!(self.kind(x.ty), TyKind::FnPtr(s) | TyKind::Closure(s) if self.cx.m.tys.sret(s.ret))
            }
        }
    }
}

/// What a call calls ([`FnEmitter::call_parts`]): a C function (by its
/// name or its pointer), or a pair of a `fn!` type, the text of its value
/// read once, and its signature.
enum Head<'m> {
    Fn(String),
    Pair(String, &'m FnSig),
}
