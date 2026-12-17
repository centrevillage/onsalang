//! The signature of a function and its body put together, with the result built in `out` (NRVO, §12.7).

use super::text::ENV;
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
        // The declarations the body reads (an assignment to a place is not a read of it).
        self.count_reads(body);
        let (params, pre) = self.params()?;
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
            // K13: only the result itself. Writes through a Ref still execute.
            let target = self.local(local)?.lvalue();
            self.line(&format!("memset(&{target}, 0, sizeof {target});"));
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
        // A body that diverges on every path never writes the result, and a
        // `#pragma` of `@fp(relaxed)` must stay first.
        if def.sret && !self.out_named.get() {
            self.out.insert_str(first_stmt, "  (void)out;\n");
        }
        self.out.insert_str(first_stmt, &std::mem::take(&mut self.regions.0));
        let mut body_text = String::new();
        let _ = writeln!(body_text, "{proto} {{");
        body_text.push_str(&self.out);
        let _ = writeln!(body_text, "}}");
        Ok((proto, body_text, self.guarded.take()))
    }

    /// The declaration and the name of each C parameter, and the lines that
    /// head the body: the `(void)` of a parameter the body does not read, and
    /// of a function of a closure (its last `env` parameters the fields of its
    /// environment, [`env_def`], which it is given last) the reads of them.
    fn params(&mut self) -> R<(Vec<(String, String)>, String)> {
        let def = self.def;
        let mut params = Vec::new();
        if def.sret {
            let rt = self.cx.names.name(def.ret);
            params.push((format!("{rt}* out"), "out".to_string()));
            self.used_names.insert("out".into());
        }
        let mut pre = String::new();
        let written = env_split(def).0.len();
        for (i, p) in def.params.iter().enumerate() {
            let cname = self.fresh_local(p.local);
            if let TyKind::Buf(_) = self.kind(p.ty) {
                return Err(unsupported(def.span, Feature::Buf, &[]));
            }
            let (ct, ptr) = crate::emit::param_c(self.cx, p.mode, p.ty);
            let decl = format!("{ct} {cname}");
            match i.checked_sub(written) {
                None => params.push((decl, cname.clone())),
                Some(k) => {
                    let _ = writeln!(pre, "  {decl} = ((const struct {}*){ENV})->c{k};", env_tag(self.f));
                }
            }
            if let Some(void) = self.unread_use(Bound::Local(p.local), &cname) {
                let _ = writeln!(pre, "  {void}");
            }
            self.locals.insert(p.local, LocalC { name: cname, ptr });
        }
        if def.env > 0 {
            params.push((format!("const void* {ENV}"), ENV.into()));
        }
        Ok((params, pre))
    }
}
