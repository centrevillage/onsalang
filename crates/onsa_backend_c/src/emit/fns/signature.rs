//! The signature of a function and its body put together, with the result built in `out` (NRVO, §12.7).

use super::text::ENV;
use super::*;

// Set to false and regenerate if a C compiler miscompiles the guarded call.
const RESTRICT_PROCESS_STATE: bool = true;

impl<'a, 'm> FnEmitter<'a, 'm> {
    /// `(prototype, definition, the guarded twin)`: the twin, for a function
    /// that has a name in [`Names::guarded_names`], calls it from a function that
    /// is never inlined ([`GUARDED_SUFFIX`]).
    pub fn emit(mut self) -> R<(String, String, Option<String>)> {
        let def = self.def;
        let Some(body) = &def.body else {
            return Err(internal("a target function after the C unit check"));
        };
        // Signature.
        let name = self.cx.fn_name(self.f).to_string();
        // The declarations the body reads (an assignment to a place is not a read of it).
        self.count_reads(body);
        let (params, pre) = self.params()?;
        let ret = crate::emit::result_c(self.cx, def.ret, def.sret);
        let decls: Vec<&str> = params.iter().map(|p| p.0.as_str()).collect();
        let mut plist = if params.is_empty() { "void".to_string() } else { decls.join(", ") };
        // `@fp(relaxed)` (spec §15.5, §13.4, S-54, S-287): the function is relaxed
        // by the runtime's marks, the attribute of GCC on the declaration and the
        // pragma of Clang that opens the body.
        let relaxed = if def.fp_relaxed { "ONSA__FP_RELAXED_FN " } else { "" };
        let proto = format!("{relaxed}ONSA__INLINE {ret} {name}({plist})");
        self.guarded = self.cx.names.guarded_names.get(&self.f).map(|twin| {
            // Only the twin owns the state for the duration of the host call (§14.2).
            // Its first declaration ends in the state parameter's name.
            if RESTRICT_PROCESS_STATE && let Some(flow) = self.cx.names.guarded_processes.get(&self.f) {
                let first = env_split(def).0.first().map(|p| (p.mode, self.cx.kind(p.ty)));
                if def.sret || first != Some((Mode::Inout, &TyKind::Struct(flow.state))) {
                    onsa_diag::internal::bug(Some(def.span), "expected inout State first in guarded process");
                }
                let (decl, state) = &params[0];
                plist.insert_str(decl.len() - state.len(), "ONSA__RESTRICT ");
            }
            format!(
                "static ONSA__NOINLINE ONSA__UNUSED {ret} {twin}({plist}) {{ {}{name}({}); }}",
                if ret == "void" { "" } else { "return " },
                params.iter().map(|p| p.1.as_str()).collect::<Vec<_>>().join(", ")
            )
        });
        if def.fp_relaxed {
            self.line("ONSA__FP_RELAXED_BODY");
        }

        // The local of the result is `*out` (§12.7, NRVO or not): its `let`
        // and the values returned are written there.
        if let Some(l) = def.result_local() {
            self.locals.insert(l, LocalC { name: params[0].1.clone(), ptr: true });
        }

        let before_params = self.out.len();
        self.out.push_str(&pre);
        // A local whose storage a view out of its scope reads (R-481): declared
        // here, and its `let` assigns it.
        for &l in &def.hoisted {
            let ty = self.local_ty(l);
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
        let ctl = self
            .cx
            .names
            .guarded_processes
            .get(&self.f)
            .and_then(|f| onsa_core::export::param_call(self.cx.m, f, def, body));
        for (i, s) in body.stmts.iter().enumerate() {
            if let Some((at, p)) = ctl
                && i == at
            {
                self.open(&format!("if ({} != NULL) {{", self.local(p)?.name));
                self.stmt(s)?;
                self.close("}");
            } else {
                self.stmt(s)?;
            }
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
        self.insert_uses(body, &params, before_params, first_stmt);
        let mut body_text = String::new();
        let _ = writeln!(body_text, "{proto} {{");
        body_text.push_str(&self.out);
        let _ = writeln!(body_text, "}}");
        Ok((proto, body_text, self.guarded.take()))
    }

    fn insert_uses(&mut self, body: &Block, params: &[(String, String)], before_params: usize, first_stmt: usize) {
        let def = self.def;
        // A body that diverges on every path never writes the result, and a
        // `#pragma` of `@fp(relaxed)` must stay first.
        if def.sret && !self.out_named.get() {
            self.out.insert_str(first_stmt, &format!("  (void){};\n", params[0].1));
        }
        self.out.insert_str(first_stmt, &std::mem::take(&mut self.regions.0));
        if !self.omitted.is_empty() {
            self.count_reads(body);
        }
        let mut unused = String::new();
        for (p, (_, name)) in env_split(def).0.iter().zip(&params[usize::from(def.sret)..]) {
            if let Some(void) = self.unread_use(Bound::Local(p.local), name) {
                let _ = writeln!(unused, "  {void}");
            }
        }
        self.out.insert_str(before_params, &unused);
    }

    /// The declaration and the name of each C parameter, and the lines that
    /// read a closure's captures (the last `env` parameters, [`env_def`]).
    /// Usages of the ordinary parameters are settled after emitting the body.
    fn params(&mut self) -> R<(Vec<(String, String)>, String)> {
        let def = self.def;
        let mut params = Vec::new();
        if def.sret {
            let rt = self.cx.names.name(def.ret);
            let out = self.used_names.local("out", &self.cx.names.file);
            params.push((format!("{rt}* {out}"), out));
        }
        let mut pre = String::new();
        let written = env_split(def).0.len();
        for (i, p) in def.params.iter().enumerate() {
            let cname = self.fresh_local(p.local);
            let (ct, ptr) = crate::emit::param_c(self.cx, p.mode, p.ty);
            let decl = format!("{ct} {cname}");
            match i.checked_sub(written) {
                None => params.push((decl, cname.clone())),
                Some(k) => {
                    let _ = writeln!(pre, "  {decl} = ((const struct {}*){ENV})->c{k};", env_tag(self.f));
                    if let Some(void) = self.unread_use(Bound::Local(p.local), &cname) {
                        let _ = writeln!(pre, "  {void}");
                    }
                }
            }
            self.locals.insert(p.local, LocalC { name: cname, ptr });
        }
        if def.env > 0 {
            params.push((format!("const void* {ENV}"), ENV.into()));
        }
        Ok((params, pre))
    }
}
