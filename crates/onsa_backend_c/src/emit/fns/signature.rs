//! The signature of a function and its body put together, with the result built in `out` (NRVO, §12.7).

use super::*;

impl<'a, 'm> FnEmitter<'a, 'm> {
    /// `(prototype, definition, the guarded twin)`: the twin, for a function
    /// that has a name in [`Cx::guarded_names`], calls it from a function that
    /// is never inlined ([`GUARDED_SUFFIX`]).
    pub fn emit(mut self) -> R<(String, String, Option<String>)> {
        let def = self.def;
        let Some(body) = &def.body else {
            return Err(unsupported(def.span, Feature::TargetFn, &[&def.name]));
        };
        // Signature.
        let name = self.cx.fn_name(self.f).to_string();
        // Each parameter's declaration and name.
        let mut params = Vec::new();
        if def.sret {
            let rt = self.cx.names.name(def.ret);
            params.push((format!("{rt}* out"), "out".to_string()));
            self.used_names.insert("out".into());
        }
        // The declarations the body reads (an assignment to a place is not a read of it).
        self.count_reads(body);
        let mut pre = String::new();
        for p in &def.params {
            let cname = self.fresh_local(p.local);
            if let TyKind::Buf(_) = self.kind(p.ty) {
                return Err(unsupported(def.span, Feature::Buf, &[]));
            }
            self.no_closure(p.ty)?;
            let (ct, ptr) = crate::emit::param_c(self.cx, p.mode, p.ty);
            let decl = format!("{ct} {cname}");
            if let Some(void) = self.unread_use(Bound::Local(p.local), &cname) {
                let _ = writeln!(pre, "  {void}");
            }
            params.push((decl, cname.clone()));
            self.locals.insert(p.local, LocalC { name: cname, ptr });
        }
        let ret = crate::emit::result_c(self.cx, def.ret, def.sret);
        let decls: Vec<&str> = params.iter().map(|p| p.0.as_str()).collect();
        let plist = if params.is_empty() { "void".to_string() } else { decls.join(", ") };
        // `@fp(relaxed)` (spec §15.5, §13.4, S-54, S-287): the function is relaxed
        // by the runtime's marks, the attribute of GCC on the declaration and the
        // pragma of Clang that opens the body.
        let relaxed = if def.fp_relaxed { "ONSA_FP_RELAXED_FN " } else { "" };
        let proto = format!("{relaxed}ONSA_INLINE {ret} {name}({plist})");
        self.guarded = self.cx.guarded_names.get(&self.f).map(|twin| {
            format!(
                "static ONSA_NOINLINE ONSA_UNUSED {ret} {twin}({plist}) {{ {}{name}({}); }}",
                if ret == "void" { "" } else { "return " },
                params.iter().map(|p| p.1.as_str()).collect::<Vec<_>>().join(", ")
            )
        });
        if def.fp_relaxed {
            self.line("ONSA_FP_RELAXED_BODY");
        }

        // The local of the result is `*out` (§12.7, NRVO or not): its `let`
        // and the values returned are written there.
        if let Some(l) = def.result_local() {
            self.locals.insert(l, LocalC { name: "out".into(), ptr: true });
        }

        self.out.push_str(&pre);
        // A local whose storage a view out of its scope reads (R-481): declared
        // here, and its `let` assigns it.
        for &l in &def.hoisted {
            let ty = self.local_ty(l);
            if matches!(self.kind(ty), TyKind::Buf(_)) {
                return Err(unsupported(def.span, Feature::Buf, &[]));
            }
            let name = self.fresh_local(l);
            let tn = self.cx.names.name(ty);
            self.line(&format!("{tn} {name};"));
            self.locals.insert(l, LocalC { name, ptr: false });
        }
        let first_stmt = self.out.len();
        if let Some(ResultLocal { local, by: ResultBy::Fields }) = def.ret_local {
            self.zero_result(local)?;
        }
        for s in &body.stmts {
            self.stmt(s)?;
        }
        if let Some(v) = &body.value {
            if let Some(r) = def.result_local() {
                self.store_in(r, v)?;
            } else if def.ret == Types::UNIT {
                self.expr_stmt(v)?;
            } else {
                let e = self.root_value(v)?;
                self.line(&format!("return {e};"));
            }
        }
        // Past the values that make a `fn!` pair (at them), the types the C
        // names: of the values (a local is declared by one, the result is one).
        let mut tys = Vec::new();
        walk_block(body, &mut |x| tys.push(x.ty));
        tys.into_iter().try_for_each(|t| self.no_closure(t))?;
        // A body that diverges on every path never writes the result, and a
        // `#pragma` of `@fp(relaxed)` must stay first.
        if def.sret && !self.out_named.get() {
            self.out.insert_str(first_stmt, "  (void)out;\n");
        }
        let mut body_text = String::new();
        let _ = writeln!(body_text, "{proto} {{");
        body_text.push_str(&self.out);
        let _ = writeln!(body_text, "}}");
        Ok((proto, body_text, self.guarded.take()))
    }

    /// The E0200 of the function, of a type `t` with a part of a `fn!` type:
    /// U5b of W8-09 lowers the pair.
    fn no_closure(&mut self, t: CTy) -> R<()> {
        match holds_closure(self.cx, t) {
            true => Err(unsupported(self.def.span, Feature::FnValues, &[])),
            false => Ok(()),
        }
    }
}
