//! The constant expressions of a flow (§4.5, §11.4): the lengths and
//! bounds that fix the state size (R-195, W9-03), read by the one reader of
//! the constant expressions (`crate::constarg`) from the records of the
//! names of the body.

use super::*;
use crate::constarg::{ConstU32, Unheld};

impl<'a> Checker<'a> {
    /// A compile-time `U32` (§11.4, §4.5). Keep checking after a pending
    /// or failed read (§18.1), but make no plan in this round.
    pub(super) fn flow_const_u32(&mut self, e: ExprId) -> R<Option<u32>> {
        match self.const_expr(e) {
            Ok((ConstU32::Value(v), constant)) => {
                let u32 = self.u32();
                self.info.record_const(e, u32, constant);
                Ok(Some(v))
            }
            Ok((ConstU32::Param(_), _)) => {
                onsa_diag::internal::bug(Some(self.ast.expr(e).span), "a const parameter in a flow body")
            }
            Err(Unheld::Report(d)) => Err(self.diag(d)),
            // A failed name stopped the names walk here (§18.1, S-692).
            Err(Unheld::Unknown) if self.names.held.contains(&e) => Err(self.held_stop()),
            Err(Unheld::Unknown) => {
                self.fcx().unread = true;
                Ok(None)
            }
        }
    }
}
