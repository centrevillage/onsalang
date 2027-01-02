//! Definitions: every named item of every module, in one arena (`DefId`).
//! Signatures are lowered here (T2-2); bodies are checked by T2-5 onwards.

use std::sync::Arc;

use onsa_diag::Span;
use onsa_syntax::ast::{ExprId, ItemId, Mode, Vis};
use serde::{Deserialize, Serialize};

use crate::BaseError;
use crate::chunk::Chunk;
use crate::clock::{Clock, ClockName, ClockRef, emit_clock};
use crate::ty::{EffectSet, Ty, TyId, Types};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct DefId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ModId(pub u32);

/// The immutable prefix of a base and the definitions of this analysis.
/// A fresh analysis (including a fallback) writes everything to the latter.
#[derive(Default, Clone)]
pub struct Defs {
    std: Arc<StdDefs>,
    new: Vec<Def>,
}

#[derive(Default)]
struct StdDefs {
    slots: Vec<Slot>,
    plain: Vec<Def>,
    flows: Vec<Chunk<Vec<Def>>>,
}

#[derive(Clone, Copy)]
enum Slot {
    Plain(usize),
    Flow { module: ModId, group: usize, index: usize },
}

impl Defs {
    pub fn len(&self) -> usize {
        self.std.slots.len() + self.new.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(crate) fn push(&mut self, def: Def) {
        self.new.push(def);
    }

    pub(crate) fn share(&mut self) {
        let plain = std::mem::take(&mut self.new);
        let slots = (0..plain.len()).map(Slot::Plain).collect();
        self.std = Arc::new(StdDefs { plain, slots, flows: Vec::new() });
    }

    /// The ids of a flow need not be consecutive: attribute constants
    /// are added after the declarations. Fill the gaps in definition order.
    pub(crate) fn from_chunks(
        plain: Vec<Def>,
        flows: Vec<(ModId, Vec<DefId>, Chunk<Vec<Def>>)>,
    ) -> Result<Self, BaseError> {
        let bad = || BaseError::Format(postcard::Error::DeserializeBadEncoding);
        let n = plain.len() + flows.iter().map(|(_, ids, _)| ids.len()).sum::<usize>();
        let mut slots = vec![Slot::Plain(0); n];
        let mut chunks = Vec::with_capacity(flows.len());
        for (module, ids, chunk) in flows {
            if ids.is_empty() {
                return Err(bad());
            }
            for (index, id) in ids.into_iter().enumerate() {
                let Some(slot @ Slot::Plain(_)) = slots.get_mut(id.0 as usize) else { return Err(bad()) };
                *slot = Slot::Flow { module, group: chunks.len(), index };
            }
            chunks.push(chunk);
        }
        for (i, slot) in slots.iter_mut().filter(|s| matches!(s, Slot::Plain(_))).enumerate() {
            *slot = Slot::Plain(i);
        }
        Ok(Self { std: Arc::new(StdDefs { slots, plain, flows: chunks }), new: Vec::new() })
    }

    pub(crate) fn module(&self, i: usize) -> ModId {
        match self.std.slots.get(i) {
            Some(Slot::Flow { module, .. }) => *module,
            _ => self[i].module,
        }
    }

    /// Every definition, opening even unused flows of std.
    pub fn read_all(&self) -> impl ExactSizeIterator<Item = &Def> + DoubleEndedIterator {
        (0..self.len()).map(|i| &self[i])
    }

    /// Field attributes belong to the declaration, even if no flow uses it.
    pub fn param_structs(&self) -> impl Iterator<Item = DefId> + '_ {
        (0..self.len()).filter_map(|i| {
            if matches!(self.std.slots.get(i), Some(Slot::Flow { .. })) {
                return None;
            }
            let Fields::Named(fields) = &self[i].as_struct()?.fields else { return None };
            fields.iter().any(|f| f.param.is_some()).then_some(DefId(i as u32))
        })
    }

    pub(crate) fn member_attr(&self, i: usize) -> bool {
        let d = &self[i];
        matches!(&d.kind, DefKind::Const(c) if c.of_attr.is_some())
            && d.owner.is_some_and(|o| self[o.0 as usize].as_flow().is_none())
    }

    /// Every definition keeps its index across rounds of constant evaluation (§4.5).
    pub fn same_names(&self, other: &Self) -> bool {
        let start = if Arc::ptr_eq(&self.std, &other.std) { self.std.slots.len() } else { 0 };
        self.len() == other.len() && (start..self.len()).all(|i| self[i].name == other[i].name)
    }

    pub(crate) fn flows_read_back(&self) -> Vec<String> {
        self.std.flows.iter().filter(|c| c.read_back()).map(|c| c.get()[0].name.clone()).collect()
    }
}

impl std::ops::Index<usize> for Defs {
    type Output = Def;

    fn index(&self, i: usize) -> &Def {
        match self.std.slots.get(i) {
            None => &self.new[i - self.std.slots.len()],
            Some(&Slot::Plain(k)) => &self.std.plain[k],
            Some(&Slot::Flow { group, index, .. }) => &self.std.flows[group].get()[index],
        }
    }
}

impl std::ops::IndexMut<usize> for Defs {
    fn index_mut(&mut self, i: usize) -> &mut Def {
        if i < self.std.slots.len() {
            onsa_diag::internal::bug(Some(self[i].span), "a write of a definition of std");
        }
        &mut self.new[i - self.std.slots.len()]
    }
}

impl std::fmt::Debug for Defs {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // Like the body tables, Debug must not open an unread chunk.
        let mut list = f.debug_list();
        for i in 0..self.len() {
            if let Some(&Slot::Flow { group, .. }) = self.std.slots.get(i)
                && !self.std.flows[group].read_back()
            {
                list.entry(&self.std.flows[group]);
            } else {
                list.entry(&self[i]);
            }
        }
        list.finish()
    }
}

/// What a bound is in this version (§6.3, §4.6): a trait of the provisional
/// rows of [`TRAITS`] (S-72; user traits are phase 2), a kind constraint, or
/// the implicit `Escape` of a type parameter (§4.5).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Bound {
    AnyNum,
    Num,
    Float,
    Int,
    Unsigned,
    PartialEq,
    PartialOrd,
    Eq,
    Ord,
    Copy,
    Dup,
    Escape,
    Hash,
    Show,
    Default,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Not,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    SaturatingAdd,
    SaturatingSub,
    SaturatingMul,
    Ordinal,
}

/// The operator traits and the standard traits (§6.3), names of the prelude
/// (§15.1, S-107): the one table of their names. Each row has the bound the
/// trait is in this version (S-72), or `None` when a bound of it is an E0200
/// (`Iter`, `IntoIter` and `Drop`).
pub const TRAITS: [(&str, Option<Bound>); 34] = [
    ("Add", Some(Bound::Add)),
    ("Sub", Some(Bound::Sub)),
    ("Mul", Some(Bound::Mul)),
    ("Div", Some(Bound::Div)),
    ("Rem", Some(Bound::Rem)),
    ("Neg", Some(Bound::Neg)),
    ("PartialEq", Some(Bound::PartialEq)),
    ("PartialOrd", Some(Bound::PartialOrd)),
    ("BitAnd", Some(Bound::BitAnd)),
    ("BitOr", Some(Bound::BitOr)),
    ("BitXor", Some(Bound::BitXor)),
    ("Shl", Some(Bound::Shl)),
    ("Shr", Some(Bound::Shr)),
    ("Not", Some(Bound::Not)),
    ("WrappingAdd", Some(Bound::WrappingAdd)),
    ("WrappingSub", Some(Bound::WrappingSub)),
    ("WrappingMul", Some(Bound::WrappingMul)),
    ("SaturatingAdd", Some(Bound::SaturatingAdd)),
    ("SaturatingSub", Some(Bound::SaturatingSub)),
    ("SaturatingMul", Some(Bound::SaturatingMul)),
    ("Eq", Some(Bound::Eq)),
    ("Ord", Some(Bound::Ord)),
    ("Hash", Some(Bound::Hash)),
    ("Show", Some(Bound::Show)),
    ("Default", Some(Bound::Default)),
    ("Iter", None),
    ("IntoIter", None),
    ("Drop", None),
    ("AnyNum", Some(Bound::AnyNum)),
    ("Num", Some(Bound::Num)),
    ("Float", Some(Bound::Float)),
    ("Int", Some(Bound::Int)),
    ("Unsigned", Some(Bound::Unsigned)),
    ("Ordinal", Some(Bound::Ordinal)),
];

impl Bound {
    /// Whether the bound is a kind constraint (§4.6): met by the structure of
    /// a type, which no `impl` changes, and not a trait.
    pub fn is_kind_constraint(self) -> bool {
        matches!(self, Bound::Copy | Bound::Dup)
    }

    /// The name of the bound: of its row of [`TRAITS`], of the kind
    /// constraint (§4.6), or `Escape` (§4.5).
    pub fn name(self) -> &'static str {
        match self {
            Bound::Copy => onsa_syntax::kinds::COPY,
            Bound::Dup => onsa_syntax::kinds::DUP,
            Bound::Escape => onsa_syntax::kinds::ESCAPE,
            b => match TRAITS.iter().find(|(_, t)| *t == Some(b)) {
                Some((name, _)) => name,
                None => onsa_diag::internal::bug(None, format!("the bound {b:?} is in no row of the traits")),
            },
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GenericKind {
    /// `T`, `T: Num`, `T: ?Dup` (`dup == false` lifts the implicit `Dup` bound,
    /// `escape == false` the implicit `Escape`, `?Escape`, §4.5).
    /// `unknown`: a bound is a name the names stage holds as an error (§18.1,
    /// S-689), or the list has an error of its name, its `?` or a
    /// contradiction (S-768, S-711, S-747): `T` satisfies every bound, the
    /// implicit `Dup` too, and its methods are not known.
    Type { bounds: Vec<Bound>, dup: bool, escape: bool, unknown: bool },
    /// `const N: U32`
    Const(TyId),
    /// `e` (effect-row variable)
    Effect,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GenericDef {
    pub name: String,
    pub span: Span,
    pub kind: GenericKind,
}

impl GenericDef {
    /// Whether it is a type parameter marked `?Escape` (§4.5): it takes
    /// second-class types, and its values are second-class in a body.
    pub fn lifts_escape(&self) -> bool {
        matches!(self.kind, GenericKind::Type { escape: false, .. })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParamSig {
    pub name: String,
    pub mode: Mode,
    pub ty: TyId,
    pub span: Span,
    /// Of its name (or `_`), after the mode.
    pub name_span: Span,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FnDef {
    pub generics: Vec<GenericDef>,
    /// `self` receiver mode, for methods.
    pub self_mode: Option<Mode>,
    pub params: Vec<ParamSig>,
    pub ret: TyId,
    /// Where the result type is written; none when it is not (`()`, a
    /// function a flow or a derive makes). The E0200 of a result type that
    /// lowering does not lower is there (§18.1, S-67).
    pub ret_span: Option<Span>,
    pub rt: bool,
    pub effects: EffectSet,
    /// `None` for `target` declarations and generated flow functions.
    pub body: Option<ExprId>,
    /// `target fn`: the backend provides the body (§15.2, D-07).
    pub target: bool,
    /// Generated by a flow (§11.6); which one.
    pub flow_fn: Option<FlowFn>,
    /// Made by a derive (§6.4); which one.
    pub derived: Option<DerivedFn>,
    /// `@fp(relaxed)` (§15.5): its floating-point operations may be contracted and reassociated.
    pub fp_relaxed: bool,
}

impl FnDef {
    /// Whether it is a method that takes `inout self`, called with `!`
    /// (§5.2): the one test of the E0713 of the modes stage and of a flow
    /// body (which the modes stage does not read).
    pub(crate) fn takes_inout_self(&self) -> bool {
        self.self_mode == Some(Mode::Inout)
    }
}

/// The functions a derive makes (§6.4), in the order of the rows of
/// `crate::traits::TRAIT_ITEMS`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DerivedFn {
    Default,
    Ordinal,
    FromOrdinal,
}

/// Functions generated for a flow (§11.6).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum FlowFn {
    Init,
    Reset,
    Process,
    ProcessInplace,
    Render,
    /// Constructor of an event, indexed among all inputs of the flow (§11.6).
    Event(usize),
}

impl FlowFn {
    /// Whether it takes or gives the values of the ports, so that a port
    /// that does not cross the boundary yet stops its uses
    /// ([`crate::Analysis::boundary_gate`]).
    pub(crate) fn crosses_boundary(self) -> bool {
        matches!(self, FlowFn::Process | FlowFn::ProcessInplace | FlowFn::Render)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FieldDef {
    /// The `@param` written here (§11.7), with expressions in the declaring module.
    pub param: Option<Box<ParamMeta<Option<ParamKind>>>>,
    pub name: String,
    pub ty: TyId,
    /// The visibility the field has: `priv` when written so, else the
    /// struct's (§15.1, S-35).
    pub vis: Vis,
    pub span: Span,
    /// The type written: where an instance over the limits is (§4.4).
    pub ty_span: Span,
    /// The constant of its default (§4.4): a def no path finds, whose owner
    /// is the struct.
    pub default: Option<DefId>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Fields {
    Named(Vec<FieldDef>),
    /// `target type` / `extern` opaque types, and flow `State` and `Event`.
    Opaque,
}

/// The traits derived at the head of a type (§6.4; S-13: `Show` is E0200 in phase 1, in the list still,
/// so that its users read it as derived, §18.1, R-328).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Derive {
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    Show,
    Default,
    Ordinal,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StructDef {
    pub generics: Vec<GenericDef>,
    pub fields: Fields,
    /// The traits derived at the head (§6.4); `None` when an attribute of
    /// the declaration was not read and the list is not known (§18.1, S-460).
    pub derives: Option<Vec<Derive>>,
    /// Generated by a flow (§11.6): which type.
    pub flow_ty: Option<FlowTy>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FlowTy {
    State,
    Config,
    Params,
    Event,
    In,
    Out,
    Rendered,
}

impl FlowTy {
    /// A generated `In` or `Out`: a struct of views, second-class (§5.3,
    /// §11.6).
    pub fn views(self) -> bool {
        matches!(self, FlowTy::In | FlowTy::Out)
    }

    /// The clock of the inputs whose fields it holds (§11.6).
    pub fn input_clock(self) -> Option<ClockName> {
        match self {
            FlowTy::Config => Some(ClockName::Init),
            FlowTy::Params => Some(ClockName::Param),
            FlowTy::State | FlowTy::Event | FlowTy::In | FlowTy::Out | FlowTy::Rendered => None,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VariantDef {
    /// As on [`FieldDef::param`].
    pub param: Option<Box<ParamMeta<Option<ParamKind>>>>,
    pub name: String,
    pub fields: Vec<TyId>,
    /// The types written, one for each of `fields`, as [`FieldDef::ty_span`].
    pub field_spans: Vec<Span>,
    pub span: Span,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EnumDef {
    pub generics: Vec<GenericDef>,
    pub variants: Vec<VariantDef>,
    /// As [`StructDef::derives`].
    pub derives: Option<Vec<Derive>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConstDef {
    pub ty: TyId,
    /// Where its type is written; none of one lowering makes (`SIZE`) or of
    /// an attribute. The E0200 of a type lowering does not lower is there.
    pub ty_span: Option<Span>,
    /// `None` inside a `trait`, for generated sizes, and for an unused attribute slot.
    pub value: Option<ExprId>,
    /// The value when the initializer is an integer literal (array lengths, §4.1).
    pub int_value: Option<u64>,
    /// The const parameter of its `impl` (its index) when the initializer is
    /// its name alone, in parentheses too: a constant expression reads the
    /// argument (`R.CAP` of `type R = Rg[F32, 4]`, §4.5, S-304).
    pub param: Option<u32>,
    /// The value of an attribute key this def is (of the item of the
    /// attribute's owner): not an item, and of a type no `const` needs to
    /// have.
    pub of_attr: Option<AttrValue>,
    /// The declaration carries `@mem(hot)` (§12.4).
    pub hot: bool,
}

impl ConstDef {
    pub fn is_attr_number(&self) -> bool {
        match self.of_attr {
            Some(AttrValue::Param(k)) => k.is_number(),
            Some(AttrValue::Latency) => true,
            Some(AttrValue::Reserved) | None => false,
        }
    }
}

/// The attribute key whose value a [`ConstDef`] is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AttrValue {
    Param(ParamKey),
    Latency,
    /// A written argument with no initializer to check.
    Reserved,
}

/// The written terms of `@latency`, each a constant owned by the flow (§11.6).
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct LatencyMeta {
    pub samples: Option<DefId>,
    pub seconds: Option<DefId>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImplDef {
    pub generics: Vec<GenericDef>,
    pub self_ty: TyId,
    /// The trait of an `impl Tr for Ty` whose members are read; none of an
    /// inherent `impl`, and of what a derive makes.
    pub of: Option<Bound>,
    /// Methods and associated functions, in order.
    pub fns: Vec<DefId>,
    pub consts: Vec<DefId>,
}

/// A key of `@param` (§11.7, a closed list), in the order of the list.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParamKey {
    Min,
    Max,
    Default,
    Step,
    Unit,
    Scale,
    Label,
    Id,
}

impl ParamKey {
    pub fn name(self) -> &'static str {
        ["min", "max", "default", "step", "unit", "scale", "label", "id"][self as usize]
    }
}

/// The kind of the value type of an input with `@param` (§11.7), which
/// decides the field of its value in the C table (§14.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParamKind {
    Float(crate::ty::FloatKind),
    Int(crate::ty::IntKind),
    Bool,
}

/// A node of the shared knob shape (§11.7). Children are concrete types in
/// declaration order. Arrays keep one child, regardless of their length.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum KnobKind {
    Leaf(ParamKind),
    Enum(DefId),
    Array(TyId, u32),
    Struct(DefId, Vec<TyId>),
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub enum KnobError {
    Unread,
    Invalid,
    MissingOrdinal(DefId),
}

/// What at least one leaf still needs for export, before enclosing attributes.
#[derive(Debug, Default, Clone, Copy, Serialize, Deserialize)]
pub struct KnobNeeds {
    pub range: bool,
    pub default: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KnobShape {
    pub kind: KnobKind,
    /// Saturating count, including every occurrence of a shared child.
    pub leaves: u64,
    pub needs: KnobNeeds,
}

/// A key of `@param` with its value: a number or a text has a def, a
/// `const` of the input's type or of `Str` ([`ConstDef::of_attr`]), whose
/// initializer the types stage checks; `scale` has none.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParamValue {
    pub key: ParamKey,
    pub key_span: Span,
    pub def: Option<DefId>,
    /// The text of a string literal with no hole, of a text key and `scale`
    /// (`crate::sig::param::literal`).
    pub text: Option<String>,
}

/// `@param(...)` metadata (§11.7): the keys written, in order, each once.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParamMeta<K = Option<ParamKind>> {
    pub kind: K,
    pub values: Vec<ParamValue>,
    pub span: Span,
}

/// A number of `@param` (§11.7), of one of the three fields of the C table
/// (§14.2).
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum ParamNumber {
    Float(f64),
    Int(i128),
    Bool(bool),
}

/// Information supplied by the host (§11.7), in the order of `HOST_KINDS`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum HostKind {
    Tempo,
    Beat,
    BarStart,
    SigNum,
    SigDen,
}

impl HostKind {
    pub(crate) const ALL: [Self; onsa_syntax::attrs::HOST_KINDS.len()] =
        [Self::Tempo, Self::Beat, Self::BarStart, Self::SigNum, Self::SigDen];

    pub fn name(self) -> &'static str {
        onsa_syntax::attrs::HOST_KINDS[self as usize]
    }

    pub fn kind(self) -> ParamKind {
        match self {
            Self::Tempo | Self::Beat | Self::BarStart => ParamKind::Float(crate::ty::FloatKind::F64),
            Self::SigNum | Self::SigDen => ParamKind::Int(crate::ty::IntKind::U16),
        }
    }

    pub fn default(self) -> ParamNumber {
        match self {
            Self::Tempo => ParamNumber::Float(120.0),
            Self::Beat | Self::BarStart => ParamNumber::Float(0.0),
            Self::SigNum | Self::SigDen => ParamNumber::Int(4),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum InputMeta {
    Param(ParamMeta),
    Host(HostKind),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FlowInput {
    pub name: String,
    /// The clock written after the type (§11.3) as a caller reads it, a
    /// derived clock by its ratio (`sample * 2` is `Tick(1)`, S-1077);
    /// `Clock::Error` when it has a diagnostic. Read through
    /// [`FlowInput::caller_clock`] and [`FlowInput::body_clock`] outside the
    /// checks.
    pub(crate) clock: Clock,
    /// The clock written as the names stage reads it; none of no clock or a
    /// name not found.
    pub(crate) written: Option<ClockRef>,
    /// The name of the clock as written (the base of a derived clock).
    pub(crate) clock_span: Option<Span>,
    /// Value type (without the clock).
    pub ty: TyId,
    pub meta: Option<InputMeta>,
    pub span: Span,
    /// The name, which a binding of the body is declared at (§5.1).
    pub name_span: Span,
}

impl FlowInput {
    /// The clock of the host the input is at (§11.6), of
    /// [`ClockRef::host`] (the names stage reads the same): none of a derived
    /// clock. An input whose clock was not read is a `sample` input there
    /// (R-471: the items its inputs decide are kept as failed).
    pub fn host(&self) -> Option<ClockName> {
        self.written.map_or(Some(ClockName::Sample), ClockRef::host)
    }

    /// The clock a caller reads the input at (§11.9, the walk moves it to
    /// the frame of the call): the declared one, a derived clock by its
    /// ratio. One whose clock is in error (a name not found, its N or its
    /// base) is in error, so that its callers report nothing more (§18.1).
    pub fn caller_clock(&self) -> Clock {
        self.clock
    }

    /// The clock the body reads the input at ([`body_view`]).
    pub fn body_clock(&self) -> Clock {
        body_view(self.body_port()).0
    }

    /// The type the body reads the input as ([`body_view`]).
    pub(crate) fn body_ty(&self, types: &mut Types) -> TyId {
        body_ty(self.body_port(), self.ty, types)
    }

    /// The clock of the input the body sees before [`body_view`]: of one
    /// whose clock is in error, its clock of the host ([`FlowInput::host`]),
    /// so that its uses report as of one (R-471: no cascade of other text).
    fn body_port(&self) -> Clock {
        match (self.clock, self.host()) {
            (Clock::Error, Some(h)) => h.clock(),
            (c, _) => c,
        }
    }
}

/// The clock of a port at the clock `c` as the body sees it, and the length
/// of the array its value type is in there (§11.9): a port at `sample * N`
/// is an array of N at the `sample` of the body (`x[N - 1]` the newest); the
/// others are as the caller's. The one place of the body's view of the ports
/// (D-15).
fn body_view(c: Clock) -> (Clock, Option<u32>) {
    match c.burst_len() {
        Some(n) => (Clock::SAMPLE, Some(n)),
        None => (c, None),
    }
}

/// The value type `ty` of a port at the clock `c` as the body sees it
/// ([`body_view`]): of an input ([`FlowInput::body_ty`]) and of the output.
pub(crate) fn body_ty(c: Clock, ty: TyId, types: &mut Types) -> TyId {
    match body_view(c).1 {
        Some(n) => types.array(ty, n),
        None => ty,
    }
}

/// The type of the body of a flow of the output `ty` at the clock `c`: its
/// view ([`body_ty`]), and of an event output (`events`,
/// [`FlowDef::gives_events`]) the `Option` of `ty` (§11.11, of the lang item
/// `option`; with none, the error type).
pub(crate) fn body_out_ty(events: bool, c: Clock, ty: TyId, types: &mut Types, option: Option<DefId>) -> TyId {
    match option {
        _ if !events => body_ty(c, ty, types),
        Some(o) => types.intern(Ty::Named(o, vec![ty])),
        None => types.error(),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FlowDef {
    pub fp_relaxed: bool,
    pub latency: Option<LatencyMeta>,
    pub inputs: Vec<FlowInput>,
    /// Output value type (its clock is `out_clock`, §11.6).
    pub out: TyId,
    /// The clock of the output as a caller reads it (§11.9): `sample`, or a
    /// derived clock by its ratio, or `Clock::Error` when the clock written
    /// has a diagnostic ([`FlowDef::body_out_clock`] is the body's). Of an
    /// event output [`EventSrc::OUTPUT`]: at a call, the clock of the call.
    pub out_clock: Clock,
    /// A port is written with a ratio (§11.9), even if its N is in error.
    /// The names stage keeps all six boundary items until their types are known.
    /// Clock::of_ratio needs a checked clock and loses ratios with an invalid N.
    pub has_ratio: bool,
    /// The name of that clock as written.
    pub(crate) out_clock_span: Option<Span>,
    pub body: ExprId,
    /// Generated items (§11.6), including the constructors under their
    /// qualified names (`Event.note`), in declaration order.
    pub members: Vec<(String, DefId)>,
    /// The items of the list its types decide it has not (S-1087, S-1205):
    /// not in its namespace, but a
    /// path in a body finds them, so that the types stage reports them
    /// ([`crate::Analysis::not_generated`]).
    pub absent: Vec<(String, DefId)>,
    /// Of a flow with no `process_inplace` (§11.6, R-480): the value types
    /// of its `sample` inputs and of its outputs (the fields of a struct),
    /// in order, that did not pair up, for the note of its E0302.
    pub unpaired: Option<(Vec<TyId>, Vec<TyId>)>,
    /// A port of its heading has a diagnostic (its clock, its type or its
    /// value type at the boundary), or its heading was not checked: its uses
    /// report nothing of its ports (§18.1), the E0810 at the outer boundary
    /// ([`crate::Analysis::boundary_gate`]) and the E0816 of a gather or a
    /// deal. Set once, with the E0810 of the value types of the ports
    /// (`check_generated`).
    pub(crate) ports_in_error: bool,
}

impl FlowDef {
    /// Event inputs in declaration order: index among all inputs
    /// ([`FlowFn::Event`]), number among event inputs (§14.2), and input.
    pub fn event_inputs(&self) -> impl Iterator<Item = (usize, u32, &FlowInput)> {
        self.inputs
            .iter()
            .enumerate()
            .filter(|(_, i)| i.caller_clock().is_event())
            .zip(0..)
            .map(|((k, i), number)| (k, number, i))
    }

    /// The clock the body writes the output of the expression at the clock
    /// `c` at ([`body_view`]): of an event output, the one whose ticks give
    /// out the events (§11.11).
    pub(crate) fn body_out_clock(&self, c: Clock) -> Clock {
        if self.gives_events() { emit_clock(c) } else { body_view(self.out_clock).0 }
    }

    /// Whether its output is at the event clock (§11.11).
    pub(crate) fn gives_events(&self) -> bool {
        self.out_clock.is_event()
    }

    /// The name `event` of its first port at the event clock.
    pub(crate) fn event_port(&self) -> Option<Span> {
        let (_, input) = self.first_port(Clock::is_event)?;
        input.map_or(self.out_clock_span, |i| i.clock_span)
    }

    /// The first port of a derived clock (§11.9: `sample / N`, `sample *
    /// N`), of the clock read, by its ratio, as of the output: the span of an
    /// input, or `out` of the output.
    pub fn derived_port(&self, out: Span) -> Option<Span> {
        self.first_port(Clock::of_ratio).map(|(_, input)| input.map_or(out, |i| i.span))
    }

    /// The length of the array the body makes its output in (§11.9, of an
    /// output at `sample * N`, [`body_view`]); none of another.
    pub fn out_len(&self) -> Option<u32> {
        body_view(self.out_clock).1
    }

    /// The first port of the heading whose clock is `of`, with that clock:
    /// an input, or the output (`None`), which is after them. The one place
    /// of the order of the ports (D-15).
    pub(crate) fn first_port(&self, of: impl Fn(Clock) -> bool) -> Option<(Clock, Option<&FlowInput>)> {
        let mut ports = self.inputs.iter().map(|i| (i.clock, Some(i))).chain([(self.out_clock, None)]);
        ports.find(|&(c, _)| of(c))
    }

    /// Whether the generated item `item` of a flow (of its `members` or
    /// `absent`) is in the namespace of the flow (§11.6): the sizes of the
    /// state (`SIZE`, `BULK_SIZE`, the consts of the list) are not, the C
    /// header gives them (S-32, R-490). The one place of that rule, for the
    /// names stage and `onsa interface`.
    pub fn in_namespace(item: &Def) -> bool {
        !matches!(item.kind, DefKind::Const(_))
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum DefKind {
    Fn(FnDef),
    Flow(FlowDef),
    Struct(StructDef),
    Enum(EnumDef),
    /// `type A = B`, expanded.
    Alias(TyId),
    Const(ConstDef),
    Impl(ImplDef),
    /// `test "name" { }`
    Test {
        name: String,
        body: ExprId,
    },
    /// An `effect` of std (§8.1, D-08, S-659), with no operations in this
    /// version: whether it is `blocking` is recorded, and nothing is computed
    /// from it (E0904, E0905 in phase 2). A user `effect` is `Unsupported`.
    Effect {
        blocking: bool,
    },
    /// A declaration phase 1 does not support (E0200 reported); kept so that
    /// names resolve without cascading errors, with the kind of its name its
    /// keyword tells (§18.1, S-719, S-721).
    Unsupported(Declared),
}

/// The body of a def, by what it is ([`crate::Analysis::body_kind`], D-15):
/// each place that tells them apart reads it by a match of all of them.
#[derive(Clone, Copy)]
pub(crate) enum BodyKind<'a> {
    Fn(&'a FnDef),
    Test(ExprId),
    /// Of a `const` and of a default of a field (§6.6).
    Initializer(&'a ConstDef),
    Flow(&'a FlowDef),
}

/// The kind of the name of a declaration this version does not support, as
/// its keyword tells (§18.1): what is not read of it (the members of a
/// trait or an effect, the signature of an `extern` function) is an error
/// with no diagnostic where it is used.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Declared {
    Trait,
    Effect,
    Handler,
    /// A function of an `extern` block, a value of the error type.
    Fn,
    /// A type of an `extern` block (opaque).
    Type,
    /// The `extern` block itself, which has no name.
    Block,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Def {
    pub name: String,
    pub module: ModId,
    pub vis: Vis,
    pub span: Span,
    /// Span of the name, for diagnostics.
    pub name_span: Span,
    pub kind: DefKind,
    /// The AST item, when the def comes from source.
    pub item: Option<ItemId>,
    /// `impl` block or flow that owns this def.
    pub owner: Option<DefId>,
    /// The `@export` of a function or flow of the top level (§14.2).
    pub export: Option<Span>,
}

impl Def {
    pub(crate) fn reserved_attr(&self) -> bool {
        matches!(&self.kind, DefKind::Const(c) if c.of_attr == Some(AttrValue::Reserved))
    }

    /// The type whose derive made this `impl` (`Sema::derived_defs`): the
    /// one `impl` no item wrote.
    pub(crate) fn derived_impl_of(&self) -> Option<DefId> {
        (matches!(self.kind, DefKind::Impl(_)) && self.item.is_none()).then_some(self.owner).flatten()
    }

    pub fn as_impl(&self) -> Option<&ImplDef> {
        match &self.kind {
            DefKind::Impl(i) => Some(i),
            _ => None,
        }
    }

    pub fn as_fn(&self) -> Option<&FnDef> {
        match &self.kind {
            DefKind::Fn(f) => Some(f),
            _ => None,
        }
    }

    pub fn as_struct(&self) -> Option<&StructDef> {
        match &self.kind {
            DefKind::Struct(s) => Some(s),
            _ => None,
        }
    }

    /// The constants of the defaults of the fields, of a struct (§4.4).
    pub(crate) fn field_defaults(&self) -> impl Iterator<Item = DefId> + '_ {
        let fields = match self.as_struct().map(|s| &s.fields) {
            Some(Fields::Named(fields)) => &fields[..],
            _ => &[],
        };
        fields.iter().filter_map(|f| f.default)
    }

    pub fn as_enum(&self) -> Option<&EnumDef> {
        match &self.kind {
            DefKind::Enum(e) => Some(e),
            _ => None,
        }
    }

    pub fn as_flow(&self) -> Option<&FlowDef> {
        match &self.kind {
            DefKind::Flow(f) => Some(f),
            _ => None,
        }
    }

    /// The expressions in the heading checked as part of the flow body, in input order.
    pub(crate) fn input_defaults<'a>(
        &self,
        ast: &'a onsa_syntax::ast::Ast,
    ) -> impl Iterator<Item = (usize, &'a onsa_syntax::ast::EventDefault)> + use<'a> {
        let params = match self.item.map(|i| crate::sig::item_kind(&ast.item(i).kind)) {
            Some(onsa_syntax::ast::ItemKind::Flow(f)) => f.params.as_slice(),
            _ => &[],
        };
        params.iter().enumerate().filter_map(|(k, p)| Some((k, p.default.as_ref()?)))
    }

    /// Whether it declares an effect, of std or a user's (an E0200, §8.1):
    /// the one test of it, by the kind of its name (R-463).
    pub fn declares_effect(&self) -> bool {
        crate::resolve::NameKind::of_def(&self.kind) == Some(crate::resolve::NameKind::Effect)
    }

    /// Generic parameters of the def itself (not of its owner).
    pub fn generics(&self) -> &[GenericDef] {
        match &self.kind {
            DefKind::Fn(f) => &f.generics,
            DefKind::Struct(s) => &s.generics,
            DefKind::Enum(e) => &e.generics,
            DefKind::Impl(i) => &i.generics,
            _ => &[],
        }
    }

    /// The traits it derives (§6.4): of a struct or an enum, none when the
    /// list is not known (§18.1, S-460); of another item, no trait.
    pub fn derives(&self) -> Option<&[Derive]> {
        match &self.kind {
            DefKind::Struct(s) => s.derives.as_deref(),
            DefKind::Enum(e) => e.derives.as_deref(),
            _ => Some(&[]),
        }
    }
}
