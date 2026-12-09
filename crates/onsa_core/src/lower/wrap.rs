//! The functions that wrap a function value whose Core signature is not its
//! type (W8-09, decided 9): a function of the signature of the type, whose
//! body is the one call (or value) it stands for, made once of what it
//! wraps ([`Wrapped`], the one table of them).

use onsa_diag::Span;

use super::build::stmt;
use super::{Lowerer, R, internal};
use crate::ir::*;

/// What a wrapper stands for, the key of its table.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum Wrapped {
    /// `T.default` of a type of no declaration (§6.3, F3): of the type.
    Default(CTy),
    /// A member a flow generates, of parameters in Core alone (§11.6, F2).
    Implicit(FnId),
}

impl Lowerer<'_> {
    /// The wrapper of `key` of the type `ty` (an `FnPtr`), made at its first
    /// use `span`: its parameters, those of the signature, read as
    /// arguments for `body`, which makes the value it returns of them and of
    /// the result type.
    pub(crate) fn wrapper(
        &mut self,
        key: Wrapped,
        ty: CTy,
        span: Span,
        body: impl FnOnce(&mut Self, Vec<Arg>, CTy) -> R<Expr>,
    ) -> R<FnId> {
        if let Some(&id) = self.wrappers.get(&key) {
            return Ok(id);
        }
        let TyKind::FnPtr(sig) = self.m.tys.kind(ty).clone() else {
            return Err(internal(span, "the wrapper of a value of no function pointer type"));
        };
        let params: Vec<Param> = sig
            .params
            .iter()
            .enumerate()
            .map(|(i, &(mode, ty))| Param { local: LocalId(i as u32), mode, ty })
            .collect();
        // No member wrapped takes one `move` (a payload of U2b will).
        let read = |p: &Param| Arg { mode: p.mode, expr: Expr::new(p.ty, span, ExprKind::Local(p.local)) };
        let args = params.iter().map(read).collect();
        let value = body(self, args, sig.ret)?;
        // A body of `()` has none, as one lowered (`lower_block`).
        let body = match sig.ret == Types::UNIT {
            true => Block { stmts: vec![stmt(span, StmtKind::Expr(value))], value: None },
            false => Block { stmts: Vec::new(), value: Some(Box::new(value)) },
        };
        let name = match &key {
            Wrapped::Default(t) => format!("__default.{}", self.mangle(*t)),
            Wrapped::Implicit(g) => format!("__value.{}", self.m.fn_(*g).name),
        };
        let id = FnId(self.m.fns.len() as u32);
        self.m.fns.push(FnDef {
            name,
            locals: params.iter().map(|p| Local::value(format!("a{}", p.local.0), p.ty)).collect(),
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
            ret_local: None,
        });
        self.wrappers.insert(key, id);
        Ok(id)
    }
}
