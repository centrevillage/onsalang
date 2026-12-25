//! Target-independent facts of Core types, filled once for each type.

use onsa_diag::internal::bug;

use crate::IntKind;
use crate::dump::type_name;
use crate::ir::{CTy, Mode, Module, TyKind, TypeDefKind, TypeId};

/// `IntKind` of the enum tag for `n` variants.
pub fn tag_kind(n: usize) -> IntKind {
    match n {
        0..=256 => IntKind::U8,
        257..=65536 => IntKind::U16,
        _ => IntKind::U32,
    }
}

/// What is known of a value of a type from the values it holds, once for each
/// type ([`Module::fill_facts`]). A fact more is a field and a line of each
/// arm of [`combine`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TyFacts {
    /// Leaves of a value (§12.5), saturating at u32::MAX. An empty aggregate is one leaf.
    pub leaves: u32,
    /// Nested aggregates, including the elements of buffers and spans (the
    /// handle and its array are one level).
    /// A closure's captures belong to its expression, not its signature.
    pub depth: u32,
    /// The value holds a view: a `Span`, or an aggregate with one in an
    /// element, a field or a payload (the element of a `Buf` is not one).
    pub views: bool,
    /// The representation contains a pointer, even if padding hides its width (§12.1).
    pub pointer: bool,
    /// The value is Copy (§4.6): its bits are a copy of it, and nothing is
    /// dropped. Of the parts, as the check judges the kinds; a struct or an
    /// enum not Copy of its declaration is not ([`Facts::declare`]). A
    /// `Span` and a function pointer are (copied as bits, nothing dropped).
    pub copy: bool,
    /// How a value is dropped (W8-04, V-12): of the parts, as `copy`.
    pub drop: DropKind,
}

/// How a value of a type is dropped (W8-01 part 1, 3.7): a backend drops a
/// leaf of its kind and calls the generated `__drop` of a `Parts` type
/// (`StmtKind::Drop`), naming every kind (no `_`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DropKind {
    /// Nothing to drop: a Copy type, a `Span`, a function pointer, an
    /// aggregate of those.
    None,
    /// A `Buf`, whose storage is freed.
    Free,
    /// A Shared type (phase 2: E0200 before Core).
    RefCount,
    /// A type of `impl Drop` (phase 2: E0200 before Core).
    User,
    /// An aggregate with a part to drop (an enum, of a variant).
    Parts,
}

/// The facts of the types of a module, by id.
#[derive(Debug, Clone, Default)]
pub struct Facts {
    /// Completed types, parts before their holders (the order for layout).
    pub(crate) order: Vec<CTy>,
    of: Vec<Slot>,
    pub(crate) bulk: std::collections::HashMap<TypeId, crate::bulk::Split>,
    /// By `TypeId`: the struct or enum is not Copy of its declaration,
    /// whatever its parts (a flow's state, §4.6), as the check judges it.
    not_copy: Vec<bool>,
}

#[derive(Debug, Clone, Copy)]
enum Slot {
    Empty,
    /// On the stack of [`Module::fill_facts`]: its parts are being filled.
    Open,
    Done(TyFacts),
}

impl Facts {
    /// The struct or enum `id` is Copy of its declaration when `copy`
    /// (`onsa_sema::kind::of_decl`): what lowering records as it makes the
    /// type (`Lowerer::new_type`), before its facts are filled. One not
    /// recorded is: of a module a test makes by hand.
    pub fn declare(&mut self, id: TypeId, copy: bool) {
        let i = id.0 as usize;
        if self.not_copy.len() <= i {
            self.not_copy.resize(i + 1, false);
        }
        self.not_copy[i] = !copy;
    }

    fn declared(&self, id: TypeId) -> bool {
        !self.not_copy.get(id.0 as usize).copied().unwrap_or(false)
    }
}

impl Module {
    pub(crate) fn clear_facts(&mut self) {
        self.facts.of.clear();
        self.facts.order.clear();
    }

    /// Fill the facts of `t` and of the values it holds, each type once, by
    /// a stack of its own (the depth of a type is not the depth of the Rust
    /// stack): a type goes down after its parts. The parts are the values a
    /// value holds (the element of an array, the parts of a tuple, the fields
    /// of a struct, the payloads of every variant of an enum); no type holds
    /// itself so (the check rejects one), and one that would is an internal
    /// error.
    pub fn fill_facts(&mut self, t: CTy) {
        let n = self.tys.kinds().len();
        self.facts.of.resize(n.max(self.facts.of.len()), Slot::Empty);
        if !matches!(self.facts.of[t.index()], Slot::Empty) {
            return;
        }
        self.facts.of[t.index()] = Slot::Open;
        let mut stack = vec![(t, self.fact_parts(t))];
        while let Some((top, parts)) = stack.last_mut() {
            let top = *top;
            let Some(p) = parts.pop() else {
                self.facts.of[top.index()] = Slot::Done(combine(self, top));
                self.facts.order.push(top);
                stack.pop();
                continue;
            };
            match self.facts.of[p.index()] {
                Slot::Done(_) => {}
                Slot::Open => bug(None, format!("the type `{}` holds itself by value", type_name(self, p))),
                Slot::Empty => {
                    self.facts.of[p.index()] = Slot::Open;
                    stack.push((p, self.fact_parts(p)));
                }
            }
        }
    }

    /// [`Module::fill_facts`] of every type. A type made after lowering
    /// has no facts, and [`Module::facts`] of it is an internal error
    /// (nothing interns after lowering).
    pub fn fill_all_facts(&mut self) {
        for t in self.tys.ids() {
            self.fill_facts(t);
        }
    }

    /// Whether a value of `t` is Copy ([`TyFacts::copy`]), its facts filled
    /// first: of lowering, which reads it as it makes a body (the types it
    /// reads are made whole, a flow's state too, as no body reads it before
    /// its flow is lowered).
    pub fn copy(&mut self, t: CTy) -> bool {
        self.fill_facts(t);
        self.facts(t).copy
    }

    /// Whether a value of `t` has a kind of drop ([`TyFacts::drop`]), its
    /// facts filled first, as of [`Module::copy`].
    pub fn to_drop(&mut self, t: CTy) -> bool {
        self.fill_facts(t);
        self.facts(t).drop != DropKind::None
    }

    /// The facts of `t`, which [`Module::fill_facts`] filled.
    pub fn facts(&self, t: CTy) -> TyFacts {
        match self.facts.of.get(t.index()) {
            Some(Slot::Done(f)) => *f,
            _ => bug(None, format!("the facts of `{}` read before they are filled", type_name(self, t))),
        }
    }

    /// The mode Core passes a parameter of `ty` written `mode` by (R-664): a Copy aggregate of
    /// no view taken by `move` is borrowed, and a body copies it at its head
    /// (`Lowerer::pass_params`); any other as written. The one place of it (D-15).
    pub fn passes(&self, mode: Mode, ty: CTy) -> Mode {
        let copied = || self.facts(ty).copy && !self.facts(ty).views;
        match mode == Mode::Move && self.tys.is_aggregate(ty) && copied() {
            true => Mode::Borrow,
            false => mode,
        }
    }

    /// Whether every type of the table has its facts (the verifier, V-20).
    pub(crate) fn has_all_facts(&self) -> bool {
        let of = &self.facts.of;
        of.len() == self.tys.kinds().len() && of.iter().all(|s| matches!(s, Slot::Done(_)))
    }

    /// Whether the module has the type `k` and its facts, making no type.
    pub(crate) fn has_facts(&self, k: &TyKind) -> bool {
        self.tys.find(k).is_some_and(|t| matches!(self.facts.of.get(t.index()), Some(Slot::Done(_))))
    }

    // Depth also depends on the element behind the handle. It must be
    // Copy (§4.5), so it cannot lead back to a buffer or a view.
    fn fact_parts(&self, t: CTy) -> Vec<CTy> {
        match self.tys.kind(t) {
            TyKind::Buf(e) | TyKind::Span(e) => vec![*e],
            _ => self.value_parts(t),
        }
    }

    /// The values a value of `t` holds, the last first.
    pub(crate) fn value_parts(&self, t: CTy) -> Vec<CTy> {
        let mut out: Vec<CTy> = match self.tys.kind(t) {
            TyKind::Array(e, _) => vec![*e],
            TyKind::Tuple(ts) => ts.to_vec(),
            TyKind::Struct(id) | TyKind::Enum(id) => match &self.ty(*id).kind {
                TypeDefKind::Struct { fields } | TypeDefKind::Event { inputs: fields } => {
                    fields.iter().map(|&(_, t)| t).collect()
                }
                TypeDefKind::Enum { variants } => variants.iter().flat_map(|(_, ts)| ts.iter().copied()).collect(),
                TypeDefKind::Opaque => Vec::new(),
            },
            _ => Vec::new(),
        };
        out.reverse();
        out
    }
}

/// The facts of `t` from those of its parts ([`Module::fact_parts`]).
fn combine(m: &Module, t: CTy) -> TyFacts {
    let leaf = TyFacts { depth: 0, leaves: 1, views: false, pointer: false, copy: true, drop: DropKind::None };
    let pointer = TyFacts { pointer: true, ..leaf };
    // An aggregate is dropped by its parts if one is to be dropped.
    let parts = |any: bool| if any { DropKind::Parts } else { DropKind::None };
    let record = |ts: &mut dyn Iterator<Item = CTy>, probe_start: Option<&u32>| {
        let (mut views, mut pointer, mut copy, mut drops) = (false, false, true, false);
        let mut depth = 1;
        let mut leaves = 0u32;
        for (i, t) in ts.enumerate() {
            let f = m.facts(t);
            depth = depth.max(f.depth + 1);
            if probe_start.is_none_or(|&n| i < n as usize) {
                leaves = leaves.saturating_add(f.leaves);
            }
            views |= f.views;
            pointer |= f.pointer;
            copy &= f.copy;
            drops |= f.drop != DropKind::None;
        }
        TyFacts { depth, leaves, views, pointer, copy, drop: parts(drops) }
    };
    let declared = |id: TypeId, f: TyFacts| TyFacts { copy: f.copy && m.facts.declared(id), ..f };
    let held = |f: TyFacts| TyFacts { leaves: f.leaves.max(1), ..f };
    match m.tys.kind(t) {
        TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Unit | TyKind::Char => leaf,
        // S-1380: a function value is a pointer, as the handles of §12.1 are.
        TyKind::FnPtr(_) | TyKind::Ref(_) => pointer,
        TyKind::Array(e, n) => {
            let f = m.facts(*e);
            TyFacts {
                depth: f.depth + 1,
                leaves: f.leaves.saturating_mul(*n).max(1),
                drop: parts(f.drop != DropKind::None),
                ..f
            }
        }
        TyKind::Tuple(ts) => held(record(&mut ts.iter().copied(), None)),
        TyKind::Struct(id) => declared(
            *id,
            match &m.ty(*id).kind {
                TypeDefKind::Struct { fields } => {
                    held(record(&mut fields.iter().map(|&(_, t)| t), m.probe_start.get(id)))
                }
                TypeDefKind::Event { inputs } => {
                    let mut f = record(&mut inputs.iter().map(|i| i.1), None);
                    let largest =
                        inputs.iter().filter(|i| i.1 != crate::Types::UNIT).map(|i| m.facts(i.1).leaves).max();
                    f.leaves = largest.unwrap_or(0).saturating_add(2);
                    f
                }
                _ => leaf,
            },
        ),
        TyKind::Enum(id) => declared(
            *id,
            match &m.ty(*id).kind {
                TypeDefKind::Enum { variants } => {
                    let (mut views, mut pointer, mut copy) = (false, false, true);
                    let mut depth = 1;
                    let mut leaves = 1;
                    let mut drops = false;
                    for (_, tys) in variants {
                        let r = record(&mut tys.iter().copied(), None);
                        depth = depth.max(r.depth);
                        leaves = leaves.max(r.leaves.saturating_add(1));
                        views |= r.views;
                        pointer |= r.pointer;
                        copy &= r.copy;
                        drops |= r.drop != DropKind::None;
                    }
                    TyFacts { depth, leaves, views, pointer, copy, drop: parts(drops) }
                }
                _ => leaf,
            },
        ),
        // A closure is a function and the address of its environment (H2: a view).
        TyKind::Span(e) => TyFacts { depth: m.facts(*e).depth + 1, views: true, ..pointer },
        TyKind::Closure(_) => TyFacts { views: true, ..pointer },
        TyKind::Buf(e) => TyFacts { depth: m.facts(*e).depth + 1, copy: false, drop: DropKind::Free, ..pointer },
    }
}

#[cfg(test)]
mod tests;
