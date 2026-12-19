//! V-14 (§12.7, R-80, R-81): the local of the result of a function
//! (`FnDef::ret_local`), as `lower::result` judges it, and made as it records.

use super::*;
use crate::lower::result::{returned, whole};

impl V<'_> {
    /// V-14 of `f`, of body `body`.
    pub(super) fn result(&mut self, f: &FnDef, body: &Block) -> R<()> {
        if f.sret != self.tys_of(f.ret)?.sret(f.ret) {
            return Err(self.err(Rule::V14, "sret flag does not match the return type"));
        }
        if f.sret && f.ret_local.is_none() {
            return Err(self.err(Rule::V14, "an sret function with no local of its result"));
        }
        let Some(ResultLocal { local: r, by }) = f.ret_local else { return Ok(()) };
        let local = &f.locals[r.0 as usize];
        let why = if !f.sret {
            "of a function of no sret"
        } else if local.kind != LocalKind::Value || f.params.iter().any(|p| p.local == r) {
            "of no value of its own"
        } else if local.ty != f.ret {
            "of another type than the result"
        } else if f.hoisted.contains(&r) {
            "hoisted"
        } else {
            let found = returned(body, Some(r));
            let other = found.tails.iter().find(|e| whole(e) != Some(r));
            match (by, found.let_, other) {
                (ResultBy::Fields, ..) if !self.made => "made field by field in a function lowering does not make",
                (ResultBy::Let | ResultBy::Fields, _, Some(t)) => {
                    self.at = Some(t.span);
                    "built (NRVO), and a value returned is another"
                }
                (ResultBy::Let, false, None) => "made by a `let` the body does not have",
                (ResultBy::Fields, true, None) => "made field by field, and by a `let`",
                (ResultBy::Unnamed, ..) if found.named => {
                    "named by the body, and made by none (only homes may name it)"
                }
                (ResultBy::Let, true, None) | (ResultBy::Fields, false, None) | (ResultBy::Unnamed, ..) => {
                    return Ok(());
                }
            }
        };
        Err(self.err(Rule::V14, format!("the local {} of the result is {why}", r.0)))
    }
}
