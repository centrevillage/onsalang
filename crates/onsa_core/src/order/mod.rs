//! The new normalization of the order (W8-03 C3), behind the hidden mark
//! `LowerOptions::next_normalize`: [`normalize`] is its entry, and its
//! output is verified in the normal form (`Form::Normal`). Until it is
//! written (C3a1), the entry runs the normalization of `normalize.rs`, so
//! that the doors and the nets that compare it are tried first.

use onsa_diag::Span;

use crate::ir::{FnDef, Parts};
use crate::writes::Writes;

/// Why the normalization stops on a function it does not yet rewrite: an
/// internal error of its [`Stop::message`], which the nets count apart
/// (C3; the list goes when it is empty for good, C3b).
#[doc(hidden)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stop {}

impl Stop {
    pub const ALL: &'static [Stop] = &[];

    pub fn message(self) -> &'static str {
        match self {}
    }
}

/// Put `f` in the normal form of the order, by the table `w` of what a
/// call writes; `Err`, where and why it stops (an internal error).
pub fn normalize(parts: Parts<'_>, w: &Writes, f: &mut FnDef) -> Result<(), (Span, String)> {
    crate::normalize::normalize(parts, w, f);
    Ok(())
}
