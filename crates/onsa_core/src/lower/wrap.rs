//! The functions that wrap a function value whose Core signature is not its
//! type, or that has no function of its own (W8-09, decided 9): a function
//! of the signature of the type, whose body is the expression it
//! stands for, made once of what it wraps ([`Wrapped`], the one table of them).

use onsa_diag::Span;

use super::build::stmt;
use super::{Lowerer, R, internal};
use crate::ir::*;
use crate::prim::Prim;

/// What a wrapper stands for, the key of its table.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum Wrapped {
    /// `T.default` of a type of no declaration (§6.3, F3): of the type.
    Default(CTy),
    /// A variant of a payload (§4.4): of the type of the value and its tag.
    Ctor(CTy, u32),
    /// A `target` declaration of std (§6.1): of its primitive and the type.
    Prim(Prim, CTy),
    /// `array.from_fn` has a build in place of a primitive.
    FromFn(CTy),
}

impl Lowerer<'_> {
    /// The wrapper of `key` of the type `ty` (an `FnPtr`), made at its first
    /// use `span`: its parameters, those of the signature, read as
    /// arguments for `body`, which makes the value it returns of them and of
    /// the result type, adding any locals after the parameters.
    pub(crate) fn wrapper(
        &mut self,
        key: Wrapped,
        ty: CTy,
        span: Span,
        body: impl FnOnce(&mut Self, Vec<Arg>, CTy, &mut Vec<Local>) -> R<Expr>,
    ) -> R<FnId> {
        if let Some(&id) = self.wrappers.get(&key) {
            return Ok(id);
        }
        let TyKind::FnPtr(sig) = self.m.tys.kind(ty).clone() else {
            return Err(internal(span, "the wrapper of a value of no function pointer type"));
        };
        let mut params: Vec<Param> = sig
            .params
            .iter()
            .enumerate()
            .map(|(i, &(mode, ty))| Param { local: LocalId(i as u32), mode, ty })
            .collect();
        let mut args = Vec::new();
        for p in &params {
            // A `move` parameter of a type not Copy is taken (V-12): a payload.
            let read = match p.mode == Mode::Move && !self.m.copy(p.ty) {
                true => ExprKind::Move(Place::Local(p.local)),
                false => ExprKind::Local(p.local),
            };
            args.push(Arg { mode: p.mode, expr: Expr::new(p.ty, span, read) });
        }
        let mut locals: Vec<Local> = params.iter().map(|p| Local::value(format!("a{}", p.local.0), p.ty)).collect();
        let value = body(self, args, sig.ret, &mut locals)?;
        // A body of `()` has none, as one lowered (`lower_block`).
        let mut body = match sig.ret == Types::UNIT {
            true => Block { stmts: vec![stmt(span, StmtKind::Expr(value))], value: None },
            false => Block { stmts: Vec::new(), value: Some(Box::new(value)) },
        };
        let name = match &key {
            Wrapped::Default(t) => format!("default.{}", self.mangle(*t)),
            Wrapped::Ctor(_, tag) => format!("ctor.{}.{tag}", self.mangle(sig.ret)),
            Wrapped::FromFn(_) => format!("build.{}", self.mangle(sig.ret)),
            Wrapped::Prim(p, _) => {
                let tys = sig.params.iter().map(|&(_, t)| t).chain([sig.ret]);
                format!("prim.{}.{}", p.name(), tys.map(|t| self.mangle(t)).collect::<Vec<_>>().join("_"))
            }
        };
        let name = format!("{}{name}", crate::names::GEN);
        let id = FnId(self.m.fns.len() as u32);
        self.pass_params((id, span), &mut params, &mut locals, Some(&mut body));
        self.m.fns.push(FnDef {
            name,
            locals,
            params,
            ret: sig.ret,
            sret: self.m.tys.sret(sig.ret),
            rt: false,
            body: Some(body),
            span,
            fp_relaxed: false,
            test: None,
            decl: None,
            hoisted: Vec::new(),
            env: 0,
            wrapper: true,
            ret_local: None,
            reuse: None,
            homes: Vec::new(),
            no_fill: Vec::new(),
        });
        self.wrappers.insert(key, id);
        Ok(id)
    }
}
