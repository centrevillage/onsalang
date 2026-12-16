//! Layout of Core types (spec §12.4, T3-6), and what else is known of a type
//! from its parts ([`TyFacts`]), read from a table filled once for each type.

use onsa_diag::internal::bug;

use crate::dump::type_name;
use crate::ir::{CTy, FloatKind, IntKind, Module, TyKind, TypeDefKind, TypeId};

/// Pointer width of the reference host (`Span` = pointer + length), the one
/// of a module made with no other ([`Facts::default`]).
pub const PTR_SIZE: u32 = 8;

// The sizes saturate at `u32::MAX`: a type larger than `U32` holds is E0409
// (§4.1), which the layout pass reports (W9-04); until then no sum overflows.
fn round_up(x: u32, align: u32) -> u32 {
    if align == 0 { x } else { x.div_ceil(align).saturating_mul(align) }
}

/// What is known of a value of a type from the values it holds, once for each
/// type ([`Module::fill_facts`]). A fact more is a field and a line of each
/// arm of [`combine`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TyFacts {
    /// Leaves of a value (§12.5), saturating like size. An empty aggregate is one leaf.
    pub leaves: u32,
    /// Nested aggregates, including the elements of buffers and spans (the
    /// handle and its array are one level).
    /// A closure's captures belong to its expression, not its signature.
    pub depth: u32,
    pub size: u32,
    pub align: u32,
    /// The value holds a view: a `Span`, or an aggregate with one in an
    /// element, a field or a payload (the element of a `Buf` is not one).
    pub views: bool,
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

/// The facts of the types of a module, by id, at the pointer width of the
/// target it is lowered for.
#[derive(Debug, Clone)]
pub struct Facts {
    ptr: u32,
    of: Vec<Slot>,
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

impl Default for Facts {
    fn default() -> Self {
        Facts::new(PTR_SIZE)
    }
}

impl Facts {
    pub fn new(ptr: u32) -> Self {
        Facts { ptr, of: Vec::new(), not_copy: Vec::new() }
    }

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

    /// The pointer width of the target in bytes (the bulk slot, `Span`s), T4-5.
    pub fn ptr(&self) -> u32 {
        self.ptr
    }
}

impl Module {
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

    /// Whether every type of the table has its facts (the verifier, V-20).
    pub(crate) fn has_all_facts(&self) -> bool {
        let of = &self.facts.of;
        of.len() == self.tys.kinds().len() && of.iter().all(|s| matches!(s, Slot::Done(_)))
    }

    /// Whether the module has the type `k` and its facts, making no type.
    pub(crate) fn has_facts(&self, k: &TyKind) -> bool {
        self.tys.find(k).is_some_and(|t| matches!(self.facts.of.get(t.index()), Some(Slot::Done(_))))
    }

    /// Whether a value of `t` is or holds a function value (of a part, not
    /// through a view or a `Buf`), each type looked at once.
    pub(crate) fn holds_fn(&self, t: CTy) -> bool {
        let (mut seen, mut stack) = (std::collections::HashSet::new(), vec![t]);
        while let Some(t) = stack.pop() {
            if matches!(self.tys.kind(t), TyKind::FnPtr(_) | TyKind::Closure(_)) {
                return true;
            }
            stack.extend(self.value_parts(t).into_iter().filter(|&p| seen.insert(p)));
        }
        false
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
    fn value_parts(&self, t: CTy) -> Vec<CTy> {
        let mut out: Vec<CTy> = match self.tys.kind(t) {
            TyKind::Array(e, _) => vec![*e],
            TyKind::Tuple(ts) => ts.to_vec(),
            TyKind::Struct(id) | TyKind::Enum(id) => match &self.ty(*id).kind {
                TypeDefKind::Struct { fields } => fields.iter().map(|&(_, t)| t).collect(),
                TypeDefKind::Enum { variants } => variants.iter().flat_map(|(_, ts)| ts.iter().copied()).collect(),
                TypeDefKind::Opaque => Vec::new(),
            },
            _ => Vec::new(),
        };
        out.reverse();
        out
    }
}

/// The facts of `t` from those of its parts ([`Module::fact_parts`]): the
/// layout of spec §12.4 (declaration order, natural alignment, no
/// reordering; an enum the smallest tag of `U8` / `U16` / `U32`, then the
/// largest variant), the same rules as `onsa_sema::layout`.
fn combine(m: &Module, t: CTy) -> TyFacts {
    let ptr = m.facts.ptr;
    let leaf =
        |n: u32| TyFacts { depth: 0, leaves: 1, size: n, align: n, views: false, copy: true, drop: DropKind::None };
    // An aggregate is dropped by its parts if one is to be dropped.
    let parts = |any: bool| if any { DropKind::Parts } else { DropKind::None };
    // The parts in declaration order, at their natural alignment.
    let record = |ts: &mut dyn Iterator<Item = CTy>| {
        let (mut views, mut copy, mut drops) = (false, true, false);
        let mut depth = 1;
        let mut leaves = 0u32;
        let sized = ts.map(|t| {
            let f = m.facts(t);
            depth = depth.max(f.depth + 1);
            leaves = leaves.saturating_add(f.leaves);
            views |= f.views;
            copy &= f.copy;
            drops |= f.drop != DropKind::None;
            (f.size, f.align)
        });
        let (size, align) = extent(sized, |_| {});
        TyFacts { depth, leaves, size, align, views, copy, drop: parts(drops) }
    };
    let declared = |id: TypeId, f: TyFacts| TyFacts { copy: f.copy && m.facts.declared(id), ..f };
    // No value is of no bytes, as in C (R-504, S-1156): `()`, a tuple or a
    // struct of no fields hold one byte, aligned to one, an array of none one element.
    let held = |f: TyFacts| TyFacts { leaves: f.leaves.max(1), size: f.size.max(1), ..f };
    let opaque = TyFacts { size: 0, ..leaf(1) };
    match m.tys.kind(t) {
        TyKind::Int(IntKind::I8 | IntKind::U8) | TyKind::Bool | TyKind::Unit => leaf(1),
        TyKind::Int(IntKind::I16 | IntKind::U16) => leaf(2),
        TyKind::Int(IntKind::I32 | IntKind::U32) | TyKind::Float(FloatKind::F32) | TyKind::Char => leaf(4),
        TyKind::Int(IntKind::I64 | IntKind::U64) | TyKind::Float(FloatKind::F64) => leaf(8),
        TyKind::Array(e, n) => {
            let f = m.facts(*e);
            TyFacts {
                depth: f.depth + 1,
                leaves: f.leaves.saturating_mul(*n).max(1),
                size: f.size.saturating_mul((*n).max(1)),
                drop: parts(f.drop != DropKind::None),
                ..f
            }
        }
        TyKind::Tuple(ts) => held(record(&mut ts.iter().copied())),
        TyKind::Struct(id) => declared(
            *id,
            match &m.ty(*id).kind {
                TypeDefKind::Struct { fields } => held(record(&mut fields.iter().map(|&(_, t)| t))),
                _ => opaque,
            },
        ),
        TyKind::Enum(id) => declared(
            *id,
            match &m.ty(*id).kind {
                TypeDefKind::Enum { variants } => {
                    let tag = match variants.len() {
                        0..=256 => 1,
                        257..=65536 => 2,
                        _ => 4,
                    };
                    let (mut payload_size, mut payload_align, mut views, mut copy) = (0, 1, false, true);
                    let mut depth = 1;
                    let mut leaves = 1;
                    let mut drops = false;
                    for (_, tys) in variants {
                        let r = record(&mut tys.iter().copied());
                        depth = depth.max(r.depth);
                        leaves = leaves.max(r.leaves.saturating_add(1));
                        payload_size = payload_size.max(r.size);
                        payload_align = payload_align.max(r.align);
                        views |= r.views;
                        copy &= r.copy;
                        drops |= r.drop != DropKind::None;
                    }
                    let align = tag.max(payload_align);
                    let size = round_up(round_up(tag, payload_align).saturating_add(payload_size), align);
                    TyFacts { depth, leaves, size, align, views, copy, drop: parts(drops) }
                }
                _ => opaque,
            },
        ),
        // A closure is a function and the address of its environment (H2: a view).
        TyKind::Span(e) => TyFacts { depth: m.facts(*e).depth + 1, size: 2 * ptr, views: true, ..leaf(ptr) },
        TyKind::Closure(_) => TyFacts { size: 2 * ptr, views: true, ..leaf(ptr) },
        TyKind::FnPtr(_) => leaf(ptr),
        TyKind::Buf(e) => TyFacts { depth: m.facts(*e).depth + 1, copy: false, drop: DropKind::Free, ..leaf(ptr) },
    }
}

/// `(size, align)` of a type at the pointer width of its module.
pub fn size_align(m: &Module, ty: CTy) -> (u32, u32) {
    let f = m.facts(ty);
    (f.size, f.align)
}

/// `(size, align)` of a record of the types `ts` in order, as a payload of
/// a variant is laid out ([`combine`]).
pub fn record_extent(m: &Module, ts: &[CTy]) -> (u32, u32) {
    extent(ts.iter().map(|&t| size_align(m, t)), |_| {})
}

/// One field placed in a region.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldLayout {
    pub name: String,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

/// A record laid out in declaration order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordLayout {
    pub fields: Vec<FieldLayout>,
    pub size: u32,
    pub align: u32,
}

/// The record of fields of the sizes and alignments given, in their order.
fn place(fields: impl Iterator<Item = (String, (u32, u32))>) -> RecordLayout {
    let fields: Vec<_> = fields.collect();
    let mut offsets = Vec::with_capacity(fields.len());
    let (size, align) = extent(fields.iter().map(|f| f.1), |o| offsets.push(o));
    let fields = fields.into_iter().zip(offsets);
    let fields = fields.map(|((name, (size, align)), offset)| FieldLayout { name, offset, size, align }).collect();
    RecordLayout { fields, size, align }
}

/// The size and alignment of a record of parts of the sizes and alignments
/// given, each placed in its order at its natural alignment (`at` is given
/// each offset): the one rule of a record.
fn extent(parts: impl Iterator<Item = (u32, u32)>, mut at: impl FnMut(u32)) -> (u32, u32) {
    let (mut size, mut align) = (0u32, 1u32);
    for (s, a) in parts {
        size = round_up(size, a);
        at(size);
        size = size.saturating_add(s);
        align = align.max(a);
    }
    (round_up(size, align), align)
}

/// Fast / bulk placement of a flow state (spec §12.4, S-05).
///
/// Top-level array fields whose size is at least `bulk_threshold` go to the
/// bulk region, in declaration order; everything else stays in the fast
/// region, which then starts with the bulk pointer (`PTR_SIZE`, at offset
/// 0). `size` / `bulk_size` / `align` are the `SIZE` / `BULK_SIZE` / `ALIGN`
/// of the generated header. Sub-instance states are placed whole in the
/// fast region (their own large arrays are not split out; M4 may refine).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlowLayout {
    pub fast_fields: Vec<FieldLayout>,
    pub bulk_fields: Vec<FieldLayout>,
    pub size: u32,
    pub bulk_size: u32,
    pub align: u32,
}

impl FlowLayout {
    /// End of the last fast field before the trailing padding.
    pub fn fast_end(&self) -> u32 {
        self.fast_fields.iter().map(|f| f.offset.saturating_add(f.size)).max().unwrap_or(0)
    }
}

/// The placement of the state `state` of a flow, at the pointer width of the
/// module (the bulk pointer slot and any `Span` in the state follow it).
pub fn flow_layout(m: &Module, state: TypeId, bulk_threshold: Option<u32>) -> FlowLayout {
    let fields: &[(String, CTy)] = match &m.ty(state).kind {
        TypeDefKind::Struct { fields } => fields,
        _ => &[],
    };
    let is_bulk = |ty: CTy| -> bool {
        match (bulk_threshold, m.tys.kind(ty)) {
            (Some(t), TyKind::Array(..)) => m.facts(ty).size >= t,
            _ => false,
        }
    };
    let sized = |bulk: bool| {
        fields.iter().filter(move |(_, t)| is_bulk(*t) == bulk).map(|(n, t)| (n.clone(), size_align(m, *t)))
    };
    let any_bulk = sized(true).next().is_some();
    let mut fast: Vec<(String, (u32, u32))> = Vec::new();
    if any_bulk {
        // The bulk pointer: modelled as a pointer-sized, pointer-aligned slot
        // (the size and alignment of a `Buf`).
        let ptr = m.facts.ptr;
        fast.push((onsa_sema::flow_names::FixedField::Bulk.name().into(), (ptr, ptr)));
    }
    fast.extend(sized(false));
    let f = place(fast.into_iter());
    let b = place(sized(true));
    FlowLayout {
        fast_fields: f.fields,
        bulk_fields: b.fields,
        size: f.size,
        bulk_size: b.size,
        align: f.align.max(if any_bulk { b.align } else { 1 }),
    }
}

#[cfg(test)]
mod tests;
