//! Onsa Core IR: definitions, verifier, lowering from the typed AST,
//! monomorphization and flow lowering (M3: T3-2 to T3-6).
//!
//! See `design/04-core.md` for the IR shape and D-03 for
//! how flows become `init` / `reset` / `ctl` / `tick` / `process`.

pub mod alias;
pub mod bounds;
mod bulk;
pub mod dump;
pub mod effects;
pub mod export;
pub mod ir;
mod item_graph;
pub mod layout;
pub mod lower;
mod names;
#[doc(hidden)]
pub mod order;
pub mod owns;
pub mod params;
pub mod paths;
pub mod prim;
pub mod prims;
pub mod reach;
pub mod relax;
mod rt_cycles;
pub mod target;
pub mod values;
pub mod verify;
pub mod walk;
pub mod writes;

#[cfg(test)]
mod tests;

pub use dump::{dump, dump_item};
pub use ir::*;
pub use item_graph::{BuildSites, EvalRoots, ItemGraph};
pub use layout::TyFacts;
pub use lower::flow::{FlowFns, FlowMeta, FreeStage};
pub use lower::{
    Fragment, GenericArg, LowerFailure, LowerOptions, RootOutcome, SoftFor, after_evaluation, lower, lower_roots,
    lower_with,
};
pub use names::mangle;
pub use onsa_sema::def::{HostKind, ParamKey, ParamKind, ParamNumber};
pub use onsa_sema::flow_names::FixedField;
pub use onsa_sema::int_ops;
pub use params::Knob;
pub use reach::{InterpRoots, Reach, reach};
pub use target::size_align;
pub use verify::depth::{CORE_DEPTH_LIMIT, NODES_PER_LEVEL, STACK_PER_NODE, item_depths};
pub use verify::{Rule, VerifyError, verify};
