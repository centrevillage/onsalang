//! The declarations held by a type, read by the walks of kinds, drops,
//! signals and the placement of a `const`.

use serde::{Deserialize, Serialize};
use std::cell::RefCell;

use crate::def::{DefKind, FieldDef, Fields, FlowTy, VariantDef};
use crate::summary::Summaries;
use crate::ty::{TYPE_DEPTH_LIMIT, TyId};
use crate::{Analysis, DefId};

/// The bytes of stack a walk keeps ([`Walk::enter`]).
const STACK_RESERVE: usize = 1 << 20;

#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub(crate) struct Known {
    pub(crate) ready: bool,
    /// What each declaration asked holds: before `ready`, of no use to the
    /// next question ([`crate::summary::Read::new`]). Not in the base of
    /// std: each is read again when a package asks it, once.
    #[serde(skip)]
    pub(crate) summaries: RefCell<Summaries>,
}

/// What a declaration a walk enters holds.
/// `state`: a struct a flow made for its state (§11.6).
pub(crate) enum Holds<'d> {
    Fields(&'d [FieldDef], bool),
    Variants(&'d [VariantDef]),
    /// The type of an alias, read under no arguments (§4.4).
    Alias(TyId),
    /// A type of the target or of `extern`, and flow state until M3.
    Opaque(bool),
    Nothing,
}

impl Holds<'_> {
    /// The types held, of all fields and variants.
    pub(crate) fn parts(&self) -> Vec<TyId> {
        match self {
            Holds::Fields(fs, _) => fs.iter().map(|f| f.ty).collect(),
            Holds::Variants(vs) => vs.iter().flat_map(|v| v.fields.iter().copied()).collect(),
            Holds::Alias(t) => vec![*t],
            Holds::Opaque(_) | Holds::Nothing => Vec::new(),
        }
    }

    pub(crate) fn is_state(&self) -> bool {
        matches!(self, Holds::Fields(_, true) | Holds::Opaque(true))
    }
}

pub(crate) struct Walk<'a> {
    pub a: &'a Analysis,
}

impl<'a> Walk<'a> {
    pub(crate) fn new(a: &'a Analysis) -> Self {
        Walk { a }
    }

    /// What `d` holds and the depth one deeper.
    /// A type that holds none of itself enters no more than the
    /// depth of a type (§4.4) and a chain of every declaration; past them,
    /// the type holds itself (an E0311, R-02) and the walk stops. The stack
    /// under the limit is the safety net of S-67: an internal error, not a
    /// signal.
    pub(crate) fn enter(&self, d: DefId, depth: u32) -> Option<(Holds<'a>, u32)> {
        let depth = depth + 1;
        if onsa_diag::stack::remaining().is_some_and(|left| left < STACK_RESERVE) {
            let msg = format!("a type holds declarations {depth} deep, deeper than the stack holds");
            onsa_diag::internal::bug(Some(self.a.def(d).name_span), msg);
        }
        if depth as usize > TYPE_DEPTH_LIMIT as usize + self.a.defs.len() {
            return None;
        }
        let holds = match &self.a.def(d).kind {
            DefKind::Struct(s) => {
                let state = s.flow_ty == Some(FlowTy::State);
                match &s.fields {
                    Fields::Named(fs) => Holds::Fields(fs, state),
                    Fields::Opaque => Holds::Opaque(state),
                }
            }
            DefKind::Enum(e) => Holds::Variants(&e.variants),
            DefKind::Alias(t) => Holds::Alias(*t),
            _ => Holds::Nothing,
        };
        Some((holds, depth))
    }
}
