//! Onsa Core IR (`design/04-core.md`, D-03): the checked,
//! typed, monomorphic, canonical form every backend consumes.
//!
//! - Every function is monomorphic; instances are named `clamp__F32`.
//! - Nothing is implicit: operators are typed instructions with an overflow
//!   mode, every index is bounds-checked, enum matches are `Switch`es on tags.
//! - Control flow is structured (`If`, `While`, `ForRange`, `Switch`).
//! - Aggregates (arrays, tuples, structs, enums) are values; functions
//!   returning one are marked `sret` (spec §12.7).
//! - Flows are lowered to ordinary functions (`lower::flow`, D-03); the
//!   module keeps per-flow metadata in [`Module::flows`].

use std::collections::{BTreeMap, HashMap, HashSet};

use onsa_diag::Span;
pub use onsa_sema::DefId;
pub use onsa_sema::lang::StdEvent;
pub use onsa_sema::ty::{FloatKind, IntKind};

use crate::paths::Step;
use crate::prim::{MathFn, Prim};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TypeId(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FnId(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ConstId(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LocalId(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct MsgId(pub u32);

/// Where a panic comes from: a failed `assert`, an evaluation limit or another
/// panic. The message cannot tell them apart (§18.1 promises `assert
/// <source>` and the `msg` of `panic(msg)`, and messages are shared by text).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PanicOrigin {
    Assert,
    Panic,
    /// Only during compile-time evaluation (§12.5).
    StepLimit,
    DepthLimit,
    /// A generated exit from a clock initializer on an untaken path (§11.3).
    Untaken,
}

impl PanicOrigin {
    /// The `kind` of a failure of `onsa test --json` (§18.1, S-554).
    pub fn kind(self) -> &'static str {
        match self {
            PanicOrigin::Assert => "assert",
            PanicOrigin::Panic | PanicOrigin::DepthLimit | PanicOrigin::StepLimit | PanicOrigin::Untaken => "panic",
        }
    }
}

/// A concrete type: an index into the table of its module ([`Module::tys`]).
/// Two types of one module are the same exactly when their ids are, so that
/// comparing, hashing and copying one is O(1). Only [`Types`] makes one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CTy(u32);

impl CTy {
    /// The position in the table: the ids of the parts of a type are smaller.
    #[inline]
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// What a type is, one level deep: the parts are ids. Structs and enums
/// refer to `Module::types`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TyKind {
    Int(IntKind),
    Float(FloatKind),
    Bool,
    Char,
    Unit,
    Array(CTy, u32),
    Tuple(Box<[CTy]>),
    Struct(TypeId),
    Enum(TypeId),
    /// Second-class view (§5.3); only in parameters and temporaries.
    Span(CTy),
    /// Function pointer (captureless function value, §5.3).
    FnPtr(Box<FnSig>),
    /// A function and its environment, a value of a `fn!` type (§5.3): two
    /// words, Copy, nothing dropped, no aggregate (passed by value), a view
    /// of the places it captures by address ([`ExprKind::Closure`]).
    Closure(Box<FnSig>),
    /// Heap buffer; interpreter only in phase 1 (D-08).
    Buf(CTy),
    /// The pointer to the bulk struct of a split flow state (§12.4).
    Ref(TypeId),
}

impl TyKind {
    /// The parts of a form, in the order of `lower::limits::part_mut`.
    pub fn parts(&self) -> impl Iterator<Item = CTy> + '_ {
        let (one, many, params, ret): (_, &[CTy], &[(Mode, CTy)], _) = match self {
            TyKind::Array(e, _) | TyKind::Span(e) | TyKind::Buf(e) => (Some(*e), &[], &[], None),
            TyKind::Tuple(ts) => (None, ts, &[], None),
            TyKind::FnPtr(f) | TyKind::Closure(f) => (None, &[], &f.params, Some(f.ret)),
            _ => (None, &[], &[], None),
        };
        one.into_iter().chain(many.iter().copied()).chain(params.iter().map(|&(_, t)| t)).chain(ret)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FnSig {
    pub params: Vec<(Mode, CTy)>,
    pub ret: CTy,
}

/// The built-in types, at the ids of their positions (the constants of [`Types`]).
static BUILTINS: [TyKind; 13] = [
    TyKind::Int(IntKind::I8),
    TyKind::Int(IntKind::I16),
    TyKind::Int(IntKind::I32),
    TyKind::Int(IntKind::I64),
    TyKind::Int(IntKind::U8),
    TyKind::Int(IntKind::U16),
    TyKind::Int(IntKind::U32),
    TyKind::Int(IntKind::U64),
    TyKind::Float(FloatKind::F32),
    TyKind::Float(FloatKind::F64),
    TyKind::Bool,
    TyKind::Char,
    TyKind::Unit,
];

/// The types of a module, each kind once (interned). Lowering adds to it;
/// what reads a module after lowering only reads it.
#[derive(Debug, Clone)]
pub struct Types {
    kinds: Vec<TyKind>,
    ids: HashMap<TyKind, CTy>,
}

impl Default for Types {
    /// The table of the built-in types alone.
    fn default() -> Self {
        Types { kinds: BUILTINS.to_vec(), ids: HashMap::new() }
    }
}

impl Types {
    pub const U32: CTy = Types::int(IntKind::U32);
    pub const BOOL: CTy = CTy(10);
    pub const CHAR: CTy = CTy(11);
    pub const UNIT: CTy = CTy(12);

    /// The built-in integer type of `k`.
    pub const fn int(k: IntKind) -> CTy {
        CTy(k as u32)
    }

    /// The built-in floating-point type of `k`.
    pub const fn float(k: FloatKind) -> CTy {
        CTy(8 + k as u32)
    }

    /// The kind of `t` if it is a built-in type, which every table has at
    /// the same id.
    pub fn builtin(t: CTy) -> Option<&'static TyKind> {
        BUILTINS.get(t.index())
    }

    pub fn kind(&self, t: CTy) -> &TyKind {
        &self.kinds[t.index()]
    }

    /// The id of `k` if the table has it. A built-in type is at its fixed
    /// id, with no look-up (the most made of all).
    pub(crate) fn find(&self, k: &TyKind) -> Option<CTy> {
        Some(match *k {
            TyKind::Int(k) => Types::int(k),
            TyKind::Float(k) => Types::float(k),
            TyKind::Bool => Types::BOOL,
            TyKind::Char => Types::CHAR,
            TyKind::Unit => Types::UNIT,
            _ => return self.ids.get(k).copied(),
        })
    }

    /// The id of `k`: the one it has, or a new one at the end.
    pub fn intern(&mut self, k: TyKind) -> CTy {
        if let Some(t) = self.find(&k) {
            return t;
        }
        let t = CTy(self.kinds.len() as u32);
        self.kinds.push(k.clone());
        self.ids.insert(k, t);
        t
    }

    /// The kinds of every type, in the order of their ids.
    pub fn kinds(&self) -> &[TyKind] {
        &self.kinds
    }

    /// Every type, in the order of the ids.
    pub fn ids(&self) -> impl Iterator<Item = CTy> + use<> {
        (0..self.kinds.len() as u32).map(CTy)
    }

    pub fn is_aggregate(&self, t: CTy) -> bool {
        matches!(self.kind(t), TyKind::Array(..) | TyKind::Tuple(_) | TyKind::Struct(_) | TyKind::Enum(_))
    }

    /// Whether a call of a result of `t` writes it to the caller's slot
    /// (`FnDef::sret`, §12.7): an aggregate. The one rule of a call by name
    /// and of a call through a value, which has its type alone.
    pub fn sret(&self, t: CTy) -> bool {
        self.is_aggregate(t)
    }

    pub fn is_int(&self, t: CTy) -> bool {
        matches!(self.kind(t), TyKind::Int(_))
    }

    pub fn is_float(&self, t: CTy) -> bool {
        matches!(self.kind(t), TyKind::Float(_))
    }

    pub fn is_scalar(&self, t: CTy) -> bool {
        matches!(self.kind(t), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char)
    }

    /// Whether `t` is a planar array `[Span[T]; N]` (§5.3).
    pub fn is_planar(&self, t: CTy) -> bool {
        matches!(*self.kind(t), TyKind::Array(el, _) if matches!(self.kind(el), TyKind::Span(_)))
    }
}

/// Argument modes (§5.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Mode {
    Borrow,
    Inout,
    Move,
}

impl Mode {
    /// Whether an argument of type `ty` taken so is passed by its address:
    /// an `inout` but a span (whose bits are a reference), a borrowed
    /// aggregate. The one choice of the backends and of what a value made
    /// in place reads while it is made (`paths::built_reads`, which counts
    /// a value that holds a view too, however passed; D-15).
    pub fn by_address(self, tys: &Types, ty: CTy) -> bool {
        match self {
            Mode::Inout => !matches!(tys.kind(ty), TyKind::Span(_)),
            Mode::Borrow => tys.is_aggregate(ty),
            Mode::Move => false,
        }
    }
}

#[derive(Debug, Clone)]
pub struct TypeDef {
    /// `dsp.Point`, `std.core.Option__F32`, `Ring__F32__4`.
    pub name: String,
    pub kind: TypeDefKind,
}

#[derive(Debug, Clone)]
pub enum TypeDefKind {
    Struct {
        fields: Vec<(String, CTy)>,
    },
    Enum {
        variants: Vec<(String, Vec<CTy>)>,
    },
    /// §11.6: two U32s (position, input number) followed by a union.
    /// Unit inputs have a number but no member in the union (§14.2).
    Event {
        inputs: Vec<(String, CTy)>,
    },
    /// Fields not known (`target` / `extern` opaque types).
    Opaque,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstKind {
    Declaration,
    FieldDefault,
    Param,
    Latency,
    /// A flow expression at the constant clock (§11.3).
    Clock,
}

#[derive(Debug, Clone)]
pub struct Replica {
    pub var: onsa_sema::LocalId,
    pub name: String,
    pub from: u32,
    pub count: u32,
}

/// Zero-based coordinates of skipped (None) and panicking replicas.
pub type ReplicaHoles = BTreeMap<ConstId, BTreeMap<Vec<u32>, Option<Deferred>>>;

#[derive(Debug, Clone)]
pub struct ConstDef {
    /// One parameter per dimension of a clock constant, outermost first.
    pub replicas: Vec<Replica>,
    /// Source of a clock computation that can return to init (§11.3).
    pub clock_expr: Option<onsa_syntax::ast::ExprId>,
    pub name: String,
    pub ty: CTy,
    /// The initializer's position survives evaluation.
    pub span: Span,
    /// The declaration of all its instances, or the owning flow for Clock.
    pub decl: DefId,
    pub kind: ConstKind,
    /// The declaration carries `@mem(hot)` (§12.4).
    pub hot: bool,
    /// A runtime condition selects this clock expression (S-888).
    pub on_path: bool,
    body: ConstBody,
}

#[derive(Debug, Clone)]
enum ConstBody {
    Init(ConstInit),
    Done(Outcome, Option<FnId>),
}

#[derive(Debug, Clone)]
pub enum ConstInit {
    Expr(Expr),
    Fn(FnId),
    /// That a branch is never taken (§11.5, S-1555): `true` where its fold,
    /// read of the outcomes of its leaves alone, is `true`; a leaf with no
    /// value is unknown (S-1564). Of [`FoldNode`]s, each of those before it,
    /// the last the root. Evaluation reads it and runs nothing.
    Fold(Vec<FoldNode>),
    /// A guard for a shared constant (§11.5). Each dimension of the fold
    /// reads a coordinate of the guard, or requires all its entries.
    All(ConstId, Vec<Option<usize>>),
}

/// A node of a [`ConstInit::Fold`]: a `Bool` constant, or of the nodes before it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FoldNode {
    Leaf(ConstId),
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
    Unknown,
}

#[derive(Debug, Clone, Copy)]
pub enum Outcome {
    Value(crate::values::ValueId),
    Failed,
    Skipped,
    Deferred(Deferred),
}

#[derive(Debug, Clone, Copy)]
pub struct Deferred {
    pub origin: PanicOrigin,
    pub msg: MsgId,
    pub at: Span,
}

impl ConstDef {
    pub fn new(name: String, ty: CTy, span: Span, decl: DefId, init: ConstInit) -> Self {
        Self {
            name,
            ty,
            span,
            decl,
            kind: ConstKind::Declaration,
            hot: false,
            on_path: false,
            replicas: Vec::new(),
            clock_expr: None,
            body: ConstBody::Init(init),
        }
    }

    pub fn init(&self) -> Option<&ConstInit> {
        if let ConstBody::Init(i) = &self.body { Some(i) } else { None }
    }

    /// Keep the parameter ranges available to the bounds pass after evaluation.
    pub(crate) fn replica_init(&self) -> Option<FnId> {
        match self.body {
            ConstBody::Init(ConstInit::Fn(g)) if !self.replicas.is_empty() => Some(g),
            ConstBody::Done(_, g) => g,
            _ => None,
        }
    }

    pub fn init_expr(&self) -> Option<&Expr> {
        let ConstInit::Expr(e) = self.init()? else { return None };
        Some(e)
    }

    /// This clock constant is only read in untaken branches and has no value.
    pub fn skipped(&self) -> bool {
        matches!(self.outcome(), Some(Outcome::Skipped))
    }

    pub fn outcome(&self) -> Option<&Outcome> {
        if let ConstBody::Done(o, _) = &self.body { Some(o) } else { None }
    }

    pub(crate) fn value(&self) -> Option<crate::values::ValueId> {
        let Outcome::Value(v) = self.outcome()? else { return None };
        Some(*v)
    }
}

#[derive(Debug, Clone)]
pub struct Local {
    /// The name comes from a source binding (including a flow input).
    pub written: bool,
    pub name: String,
    pub ty: CTy,
    pub kind: LocalKind,
}

impl Local {
    /// A local that holds a value of its own.
    pub fn value(name: impl Into<String>, ty: CTy) -> Local {
        Local { written: false, name: name.into(), ty, kind: LocalKind::Value }
    }
}

/// What a local is: a value of its own, or a name of a place
/// ([`StmtKind::Alias`]) that the place is written through when `write`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LocalKind {
    Value,
    /// A value of its own, of a type not Copy, that it does not own: the
    /// bits of a value a place owns (a `Let` of tails that are all reads of
    /// places, W8-04), which a use of it does not take and its end drops not.
    Unowned,
    Alias {
        write: bool,
    },
}

impl LocalKind {
    /// It holds a value of its own: not an alias.
    pub fn holds_value(self) -> bool {
        matches!(self, LocalKind::Value | LocalKind::Unowned)
    }
}

#[derive(Debug, Clone)]
pub struct Param {
    pub local: LocalId,
    pub mode: Mode,
    pub ty: CTy,
}

#[derive(Debug, Clone)]
pub struct FnDef {
    /// `dsp.voice.wrap01`, `test.gcd`, `clamp__F32`.
    pub name: String,
    pub params: Vec<Param>,
    pub ret: CTy,
    /// The result is an aggregate built in the caller's slot (§12.7).
    pub sret: bool,
    /// Of an `sret` function with a body, the local of the caller's slot
    /// (V-14, `lower::result`): the local every value returned is a whole
    /// read of (NRVO), else one the body does not name; and how it is made.
    pub ret_local: Option<ResultLocal>,
    /// Borrowed parameter whose storage may also hold the result (V-40).
    pub reuse: Option<LocalId>,
    /// Resolved storage, ordered by (local, part). Empty before normalization.
    pub homes: Vec<Home>,
    /// Initial fills and copies proved dead (V-39), in increasing local order.
    pub no_fill: Vec<LocalId>,
    pub rt: bool,
    pub locals: Vec<Local>,
    /// `None`: declared only (`target` functions the backend provides).
    pub body: Option<Block>,
    pub span: Span,
    /// `@fp(relaxed)` (§15.5, S-287): the floating-point operations of a call of
    /// it may be contracted and reassociated, a permission a backend may leave
    /// unused (the interpreter does).
    pub fp_relaxed: bool,
    /// The function of a `test` block: what identifies the test (spec
    /// §11.8, S-55, R-68). `onsa test` runs the functions with this mark;
    /// the name of the function decides nothing.
    pub test: Option<TestMark>,
    /// The declaration this function is an instance of, which a diagnostic
    /// names (§18.1). `None`: only lowering makes it (`__eq`, what a flow
    /// generates but its members, §11.6); V-14 and V-27 read it.
    pub decl: Option<DefId>,
    /// The locals declared in a scope whose storage a view out of it reads,
    /// stored at the function's level (R-481, `lower::storage`), ascending.
    pub hoisted: Vec<LocalId>,
    /// The number of its last parameters the environment of a closure
    /// gives (`ExprKind::Closure`, one borrowed parameter each capture);
    /// 0 of a function no closure calls.
    pub env: u32,
    /// A wrapper lowering made of a function value (`lower::wrap`): no
    /// call of its own, its call the one a call of the value is (S-1312).
    pub wrapper: bool,
}

/// The local of the result of an `sret` function with a body (`FnDef::ret_local`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResultLocal {
    pub local: LocalId,
    pub by: ResultBy,
}

/// How the body makes the local of its result, recorded once
/// (`lower::result`): what V-04, V-11, V-14, the interpreter and C read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResultBy {
    /// By a `let` (NRVO, §12.7).
    Let,
    /// Field by field, with no `let`, in a function lowering makes (`init`,
    /// D-03): defined and live at the entry, no part written (of C, all 0).
    Fields,
    /// Not named by the body.
    Unnamed,
}

/// Storage of a value local or one field of a tuple (V-38).
#[derive(Debug, Clone)]
pub struct Home {
    pub local: LocalId,
    pub part: Option<u32>,
    pub at: Place,
}

/// Where a Let stores its value. A split tuple has one place per field,
/// with None for each field that requires a declaration of its own.
pub enum LetStorage<'a, Parts> {
    Declare,
    Result,
    At(&'a Place),
    Split(Parts),
}

impl FnDef {
    /// Hoisting changes where a declaration appears, not whether it is needed.
    pub fn let_storage<'a>(
        &'a self,
        l: LocalId,
        tys: &'a Types,
    ) -> LetStorage<'a, impl Iterator<Item = (CTy, Option<&'a Place>)>> {
        match self.homes_of(l) {
            [] if Some(l) == self.result_local() => LetStorage::Result,
            [] => LetStorage::Declare,
            [h] if h.part.is_none() => LetStorage::At(&h.at),
            homes => {
                let TyKind::Tuple(ts) = tys.kind(self.locals[l.0 as usize].ty) else { unreachable!() };
                let mut fields = homes.iter().peekable();
                LetStorage::Split(
                    (0..).zip(ts).map(move |(i, &t)| (t, fields.next_if(|h| h.part == Some(i)).map(|h| &h.at))),
                )
            }
        }
    }

    pub fn skips_fill(&self, l: LocalId) -> bool {
        self.no_fill.binary_search(&l).is_ok()
    }

    pub fn homes_of(&self, l: LocalId) -> &[Home] {
        let i = self.homes.partition_point(|h| h.local < l);
        &self.homes[i..i + self.homes[i..].partition_point(|h| h.local == l)]
    }

    /// Resolve a place against the homes chosen so far or the final sorted table.
    pub(crate) fn resolve_home<'a>(p: &mut Place, lookup: &dyn Fn(LocalId, Option<u32>) -> Option<&'a Place>) -> bool {
        let part = match p {
            Place::Field(b, i) if matches!(**b, Place::Local(_)) => Some(*i),
            Place::Local(_) => None,
            Place::Field(b, _) | Place::Index(b, ..) | Place::Payload(b, ..) => return Self::resolve_home(b, lookup),
            Place::Pick { .. } => return false,
        };
        if let Some(at) = lookup(p.root(), part) {
            *p = at.clone();
            return true;
        }
        if let Place::Field(b, _) = p { Self::resolve_home(b, lookup) } else { false }
    }

    /// A copy a backend can omit. Never erase an index check.
    pub fn same_storage(&self, dest: &Place, value: &Expr) -> bool {
        let source = match &value.kind {
            ExprKind::Payload { base, tag, index } if !self.homes.is_empty() => {
                base.as_place().map(|b| Place::Payload(Box::new(b), *tag, *index))
            }
            _ => value.read_place(),
        };
        let Some(mut q) = source else { return false };
        let same = dest.same_path(&q);
        if self.homes.is_empty() || same {
            return same;
        }
        fn checked(p: &Place) -> bool {
            match p {
                Place::Index(_, _, _, Bounds::Checked) => true,
                Place::Field(b, _) | Place::Index(b, ..) | Place::Payload(b, ..) => checked(b),
                _ => false,
            }
        }
        let mut p = dest.clone();
        let lookup = |l, part| self.home_at(l, part);
        (Self::resolve_home(&mut p, &lookup) | Self::resolve_home(&mut q, &lookup))
            && p.same_text(&q)
            && !checked(&p)
            && !checked(&q)
    }

    fn home_at(&self, l: LocalId, part: Option<u32>) -> Option<&Place> {
        let homes = self.homes_of(l);
        homes.binary_search_by_key(&part, |h| h.part).ok().map(|i| &homes[i].at)
    }

    /// A copy of the whole `reuse` argument to the whole storage of the
    /// result (by its local or one with a home there, V-40): a backend
    /// copies only when the caller gave two places (M11-02 K3).
    pub fn reused_copy(&self, dest: &Place, e: &Expr) -> bool {
        self.reuse.is_some_and(|b| self.reused_copy_of(b, dest, e))
    }

    /// Of [`FnDef::reused_copy`], with `b` for the `reuse` argument, taken or not.
    pub fn reused_copy_of(&self, b: LocalId, dest: &Place, e: &Expr) -> bool {
        let mut p = dest.clone();
        Self::resolve_home(&mut p, &|l, part| self.home_at(l, part));
        matches!(e.kind, ExprKind::Local(l) if l == b) && matches!(p, Place::Local(l) if Some(l) == self.result_local())
    }

    /// Elements of a literal already built in the corresponding field.
    pub fn same_fields<'a>(&self, dest: &Place, e: &'a Expr, mut skip: impl FnMut(&'a Expr)) {
        if self.homes.is_empty() {
            return;
        }
        let Some(fields) = e.literal_fields() else { return };
        for (i, x) in fields {
            if self.same_storage(&Place::Field(Box::new(dest.clone()), i), x) {
                skip(x);
            }
        }
    }

    /// Position of the parameter marked by V-40.
    pub fn reuse_index(&self) -> Option<usize> {
        let b = self.reuse?;
        self.params.iter().position(|p| p.local == b)
    }

    /// The local of the result ([`FnDef::ret_local`]).
    pub fn result_local(&self) -> Option<LocalId> {
        self.ret_local.map(|r| r.local)
    }

    /// The parameters a call writes, and its last `env` ones, which the
    /// environment of a closure gives ([`FnDef::env`]): the one place of
    /// that split. None of more of them than its parameters (V-32).
    pub fn env_split(&self) -> Option<(&[Param], &[Param])> {
        self.params.len().checked_sub(self.env as usize).map(|n| self.params.split_at(n))
    }
}

/// The mark of the function of a `test` block (spec §11.8, S-55): a test is
/// identified by the path of its module and its name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestMark {
    /// The module path (`dsp.voice`; the file name for a single file).
    pub module: String,
    /// The value of the name (the literal with its escapes read, S-244).
    pub name: String,
}

impl TestMark {
    /// The full name text (spec §11.8): the module path, one space, and the
    /// name written as an Onsa string literal (`dsp.voice "decays"`). What
    /// the result lines show and `onsa test --filter` matches.
    pub fn full_name(&self) -> String {
        format!("{} {}", self.module, onsa_syntax::test_name::quote(&self.name))
    }
}

/// Source positions of a user-written function or flow phase (§18.1).
#[derive(Debug, Clone, Default)]
pub struct WrittenFn {
    pub params: Vec<Span>,
    /// The names of the parameters, where a `move` one is copied at the head (R-664).
    pub names: Vec<Span>,
    pub ret: Option<Span>,
    pub instance: Option<(Span, Vec<crate::GenericArg>)>,
}

#[derive(Debug, Clone, Default)]
pub struct Module {
    pub written: HashMap<FnId, WrittenFn>,
    /// In declaration order, flattening the variants of an enum.
    pub field_spans: HashMap<TypeId, Vec<Span>>,
    /// The types every id of the module refers to.
    pub tys: Types,
    pub types: Vec<TypeDef>,
    pub consts: Vec<ConstDef>,
    pub values: crate::values::Values,
    /// Constants with one value per declaration, including numeric `@param` keys.
    pub const_ids: HashMap<DefId, ConstId>,
    /// Source declarations of named types, before mangling.
    pub type_decls: HashMap<TypeId, DefId>,
    /// First field added for audition. Its suffix costs no constant steps (§12.5).
    pub probe_start: HashMap<TypeId, u32>,
    /// Instances of structs declared with `@repr(c)`.
    pub repr_c: HashSet<TypeId>,
    /// §11.11: one-word event types, keyed by declaration instance.
    pub std_events: HashMap<TypeId, StdEvent>,
    /// Arguments of named instances for diagnostics before mangling.
    pub type_args: HashMap<TypeId, Vec<crate::GenericArg>>,
    /// Root values from earlier rounds, indexed after monomorphization.
    pub given: BTreeMap<ConstId, u32>,
    pub fns: Vec<FnDef>,
    /// Dependencies just after lowering, including any extension for soft.
    /// Folding and the rewrite after evaluation do not update this graph.
    pub graph: crate::ItemGraph,
    /// Implementations of transcendental primitives for the interpreter (§13.4).
    pub soft: BTreeMap<(MathFn, FloatKind), FnId>,
    /// Panic messages, by `MsgId`.
    pub messages: Vec<String>,
    pub exports: crate::export::Exports,
    /// Flows of the user package: generated functions, parameters.
    pub flows: Vec<crate::lower::flow::FlowMeta>,
    /// One table per flow declaration, shared across rate instances and export plans.
    pub knobs: HashMap<DefId, std::sync::Arc<crate::params::KnobTable>>,
    /// Places where an aggregate value is copied (§12.7; `onsa audit --memory`, T4-9).
    pub moves: Vec<MoveSite>,
    /// Caller, callee and upper bound on calls per invocation, after placement.
    pub move_calls: Vec<(FnId, FnId, Option<u32>)>,
    /// Why a home was refused (`lower::homes`), by function, span of the value it would have
    /// held and local (of `reuse` refused, the span of the function and the parameter): read by
    /// `lower::moves` for `MoveSite::why`.
    pub copy_why: HashMap<(FnId, Span, LocalId), CopyWhy>,
    /// A read of an old value waits for its constant index to be evaluated (`lower::old_reads`).
    pub pending_save: bool,
    /// The functions whose reads of old values are decided (`lower::old_reads`), each once.
    pub old_reads: std::collections::HashSet<FnId>,
    /// Placement on the target, filled after evaluation.
    pub layout: Option<crate::target::Layouts>,
    /// What is known of each type ([`Module::facts`]), filled by lowering.
    pub facts: crate::layout::Facts,
    /// What a call may write through each `inout` argument, by function and
    /// parameter: made before the normalization, which reads it as V-21 does
    /// (R-538, V-29).
    pub writes: crate::writes::Writes,
    /// The form the module is in, in which a stage verifies it
    /// (`verify::with_item`): made `Normal` by the normalization.
    pub form: crate::verify::Form,
}

/// Why an aggregate is copied (§12.7), one a value put where it goes or
/// given by `move` (`lower::moves`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MoveKind {
    /// `let y = x` / `p = x` from another place or a constant (a local, a field, an element).
    Copy,
    /// A choice of two tails or more, one of them at least copied: `if c { a } else { b }`, `match` arms.
    Branch,
    /// Extraction of a payload from `Option` / `Result` / an enum (`?`, `match`).
    Payload,
    /// An aggregate passed as a `move` argument (the callee owns a copy).
    MoveArg,
}

/// One copy of an aggregate value, at the value put or given (of a choice,
/// the whole choice). Its size on the target is [`crate::size_align`] of `ty`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MoveSite {
    pub fn_: FnId,
    pub span: onsa_diag::Span,
    pub ty: CTy,
    pub kind: MoveKind,
    /// Upper bound per invocation of `fn_`; unknown for dynamic loops or overflow.
    pub count: Option<u32>,
    pub why: Option<CopyWhy>,
}

/// Where a copy is needed (S-1520 (4)), of `P` a span or a shown position.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CopyWhy<P = Span> {
    /// The place it would share is written at `write` while it is read at `read`.
    Written { write: P, read: Option<P> },
    /// The arm of a choice whose value is taken from another place.
    Chosen(P),
}

impl<P: Copy> CopyWhy<P> {
    pub fn map<Q>(self, f: impl Fn(P) -> Q) -> CopyWhy<Q> {
        match self {
            CopyWhy::Written { write, read } => CopyWhy::Written { write: f(write), read: read.map(&f) },
            CopyWhy::Chosen(c) => CopyWhy::Chosen(f(c)),
        }
    }
}

impl Module {
    pub fn std_event(&self, ty: CTy) -> Option<StdEvent> {
        let TyKind::Struct(id) = self.tys.kind(ty) else { return None };
        self.std_events.get(id).copied()
    }

    /// Stored in the generated Event union and the C output record (§14.2).
    pub fn event_storage(&self, ty: CTy) -> CTy {
        if self.std_event(ty).is_some() { Types::U32 } else { ty }
    }

    /// For the Core a test makes by hand: a leaf of a value of `ty` of no
    /// effect, the same node of any type (of a value not Copy, a `Buf`, a
    /// base of a `Tag`), a read of a constant of `ty` it adds, whose
    /// initializer is a `panic`: no stage reads it but the interpreter and
    /// the C backend, which a test of a value does not use. Of a type not of
    /// the module, none is added: a reader stops at the type (V-20).
    #[doc(hidden)]
    pub fn leaf(&mut self, ty: CTy, span: Span) -> Expr {
        let c = ConstId(self.consts.len() as u32);
        if ty.index() < self.tys.kinds().len() {
            let msg = MsgId(self.messages.len() as u32);
            self.messages.push("a leaf of a test".into());
            let init = Expr::new(ty, span, ExprKind::Panic { msg, origin: PanicOrigin::Panic, shown: Vec::new() });
            self.consts.push(ConstDef::new(
                format!("{}leaf{}", crate::names::GEN, c.0),
                ty,
                span,
                DefId(c.0),
                ConstInit::Expr(init),
            ));
        }
        Expr::new(ty, span, ExprKind::Const(c))
    }

    pub fn ty(&self, id: TypeId) -> &TypeDef {
        &self.types[id.0 as usize]
    }
    pub fn fn_(&self, id: FnId) -> &FnDef {
        &self.fns[id.0 as usize]
    }
    pub fn const_(&self, id: ConstId) -> &ConstDef {
        &self.consts[id.0 as usize]
    }
    /// Functions used only to evaluate constants. Collect before `settle`
    /// replaces their initializers with outcomes.
    pub fn init_fns(&self) -> HashSet<FnId> {
        self.consts
            .iter()
            .filter_map(|c| match c.init()? {
                ConstInit::Fn(g) => Some(*g),
                ConstInit::Expr(_) | ConstInit::Fold(_) | ConstInit::All(..) => None,
            })
            .collect()
    }

    pub fn settle(&mut self, id: ConstId, outcome: Outcome) {
        let c = &mut self.consts[id.0 as usize];
        if c.outcome().is_some() {
            onsa_diag::internal::bug(Some(c.span), "constant evaluated twice");
        }
        c.body = ConstBody::Done(outcome, c.replica_init());
    }

    pub fn const_value(&self, id: ConstId) -> Option<crate::values::ValueId> {
        self.const_(id).value()
    }

    pub fn const_u32(&self, id: ConstId) -> Option<Result<u32, ()>> {
        use crate::values::ValueNode;
        match *self.const_(id).outcome()? {
            Outcome::Failed => Some(Err(())),
            Outcome::Value(v) if self.values.ty(v) == Types::U32 => {
                let ValueNode::Scalar(n) = *self.values.node(v) else { unreachable!() };
                Some(Ok(n as u32))
            }
            _ => None,
        }
    }

    /// The flow (its index in `flows`) whose generated function `f` is.
    pub fn flow_of(&self, f: FnId) -> Option<usize> {
        self.flows.iter().position(|flow| flow.fns.generated().any(|g| g == f))
    }
}

/// A statement list with an optional value (used by `If`, `Switch`, `Block`).
#[derive(Debug, Clone, Default)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub value: Option<Box<Expr>>,
}

impl Block {
    /// The block ends in a way out ([`StmtKind::way`]).
    pub fn diverges(&self) -> bool {
        self.stmts.last().is_some_and(|s| s.kind.way().is_some())
    }
}

#[derive(Debug, Clone)]
pub struct Stmt {
    pub span: Span,
    pub kind: StmtKind,
}

#[derive(Debug, Clone)]
pub enum StmtKind {
    Let(LocalId, Expr),
    /// The local (of `LocalKind::Alias`) names the place: its indices are
    /// evaluated and checked here, once, and a use of the local is a use of
    /// that element. It holds no value of its own, so nothing is dropped.
    Alias(LocalId, Place),
    /// `place = value`. From the source, the statement's span is the target
    /// (`xs[i]`): the position of a panic of the write (§18.1, R-185).
    Assign(Place, Expr),
    Expr(Expr),
    If(Expr, Block, Block),
    While(Expr, Block),
    /// `for local in lo..<hi`, or `lo..=hi` when `inclusive` (any integer
    /// type): `lo`, then `hi`, once before the loop (S-188); no iteration
    /// when `lo >= hi` (`..<`) or `lo > hi` (`..=`, S-219), and none past a
    /// `hi` that is the type's maximum (S-257).
    ForRange {
        local: LocalId,
        lo: Expr,
        hi: Expr,
        body: Block,
        inclusive: bool,
    },
    /// Leaves the loop whose body it is in, past `n` bodies of loops in it
    /// (V-07): the lowering makes `n = 0`; the normalization counts the
    /// `while true` of a head it is in (`order/cond.rs`). The condition of
    /// a loop is out of its body (§7).
    Break(u32),
    /// The next turn of that loop, as of [`StmtKind::Break`].
    Continue(u32),
    Return(Option<Expr>),
    /// Leaves the innermost `Exits` around it, from the end of one of its
    /// arms (V-07): no loop is between. Its value is the value of that
    /// `Exits`, none of one of `()` (V-34).
    Leave(Option<Expr>),
    /// Ends the value at `place` (W8-04): the kind of drop of its type is not
    /// `None`, and `via` is the generated `__drop` of a `Parts` one, of no
    /// other (V-12); a backend drops a leaf of its kind and calls `via`.
    /// `IfLive`: only if a path to here left it live (the place of a value
    /// some paths move).
    Drop {
        place: Place,
        when: DropWhen,
        via: Option<FnId>,
    },
}

/// When a [`StmtKind::Drop`] drops.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DropWhen {
    Sure,
    IfLive,
}

/// The way out of a statement past which no path goes on ([`StmtKind::way`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Way {
    Return,
    Break(u32),
    Continue(u32),
    Leave,
}

impl StmtKind {
    /// Its way out, `None` of a statement a path goes on past (one of a
    /// `Panic` is of the expression): the one list of them (D-15).
    pub fn way(&self) -> Option<Way> {
        match self {
            StmtKind::Return(_) => Some(Way::Return),
            StmtKind::Break(n) => Some(Way::Break(*n)),
            StmtKind::Continue(n) => Some(Way::Continue(*n)),
            StmtKind::Leave(_) => Some(Way::Leave),
            _ => None,
        }
    }

    /// The statement of an `Exits` of `()` of `arms` ([`ExprKind::Exits`]).
    pub fn exits(span: Span, arms: Vec<Block>) -> StmtKind {
        StmtKind::Expr(Expr::new(Types::UNIT, span, ExprKind::Exits { arms }))
    }

    /// `for local in lo..<hi`: the loops the lowering makes.
    pub fn for_excluded(local: LocalId, lo: Expr, hi: Expr, body: Block) -> StmtKind {
        StmtKind::ForRange { local, lo, hi, body, inclusive: false }
    }
}

/// A memory location: a local, or a field / element of one.
#[derive(Debug, Clone)]
pub enum Place {
    Local(LocalId),
    Field(Box<Place>, u32),
    /// `base[index]`, with the position of the whole element (`xs[i]`): where
    /// its index out of range panics (§18.1, R-188).
    Index(Box<Place>, Box<Expr>, Span, Bounds),
    /// Field `index` of the variant `tag` of an enum, its tag that one: the
    /// place of [`ExprKind::Payload`].
    Payload(Box<Place>, u32, u32),
    /// The place of a binding of a choice (`a | b`, W8-06): the alt the
    /// value of `choice` (a read of a `U32` local, below the number of the
    /// alts: the interpreter stops at another, C takes the last) numbers.
    /// At the top of a place of an `Alias`, a `Move` and a `Drop` alone, or
    /// an alt of a `Pick` (V-35).
    Pick {
        choice: Box<Expr>,
        alts: Vec<Place>,
    },
}

/// Whether an index is checked against the length of its sequence (§18.1),
/// or known in range (V-25): one of an array proved below its length
/// (`bounds/`, §9.2), and in the sample loop of `process` the inputs and
/// outputs, whose lengths it compared before the loop (S-196), and the
/// constant channels of a planar `[Span; N]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Bounds {
    Checked,
    Known,
}

impl Place {
    pub fn root(&self) -> LocalId {
        let mut p = self;
        loop {
            p = match p {
                Place::Local(l) => return *l,
                Place::Field(p, _) | Place::Index(p, ..) | Place::Payload(p, ..) => p,
                // Of every alt the same (V-35).
                Place::Pick { alts, .. } => match alts.first() {
                    Some(p) => p,
                    None => return LocalId(u32::MAX),
                },
            };
        }
    }

    /// Its places but its `Pick`s, each given to `f`: of a `Pick`, those of
    /// each alt; of another, itself.
    pub fn alts(&self, f: &mut dyn FnMut(&Place)) {
        match self {
            Place::Pick { alts, .. } => alts.iter().for_each(|a| a.alts(f)),
            p => f(p),
        }
    }

    /// Whether it has a step `Index` (reads an element, with its check):
    /// not a local or fields of it.
    pub fn indexed(&self) -> bool {
        match self {
            Place::Local(_) => false,
            Place::Field(p, _) | Place::Payload(p, ..) => p.indexed(),
            Place::Index(..) => true,
            Place::Pick { alts, .. } => alts.iter().any(Place::indexed),
        }
    }

    /// The same local, or the same fields of it, never an element (its index
    /// is checked): of an assignment of a place to itself (S-288, R-539).
    pub fn same_path(&self, q: &Place) -> bool {
        match (self, q) {
            (Place::Local(a), Place::Local(b)) => a == b,
            (Place::Field(a, i), Place::Field(b, j)) => i == j && a.same_path(b),
            (Place::Payload(a, t, i), Place::Payload(b, u, j)) => (t, i) == (u, j) && a.same_path(b),
            (Place::Pick { choice: c, alts: a }, Place::Pick { choice: d, alts: b }) => {
                same_choice(c, d) && a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.same_path(b))
            }
            _ => false,
        }
    }

    /// The same place as written: the same local and steps, each index the
    /// same local, literal or constant, whatever its `Bounds` (a stage may
    /// know one in range and not the other). Of the pair of an overwrite
    /// (`walk::overwritten`, W8-04 U5).
    pub fn same_text(&self, q: &Place) -> bool {
        let (mut p, mut q) = (self, q);
        loop {
            (p, q) = match (p, q) {
                (Place::Local(a), Place::Local(b)) => return a == b,
                (Place::Field(a, i), Place::Field(b, j)) if i == j => (a, b),
                (Place::Payload(a, t, i), Place::Payload(b, u, j)) if (t, i) == (u, j) => (a, b),
                (Place::Index(a, x, ..), Place::Index(b, y, ..)) => {
                    match (&x.kind, &y.kind) {
                        (ExprKind::Local(k), ExprKind::Local(l)) if k == l => {}
                        (ExprKind::Lit(k), ExprKind::Lit(l)) if k == l => {}
                        (ExprKind::Const(k), ExprKind::Const(l)) if k == l => {}
                        _ => return false,
                    }
                    (a, b)
                }
                (Place::Pick { choice: c, alts: a }, Place::Pick { choice: d, alts: b }) => {
                    return same_choice(c, d) && a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.same_text(b));
                }
                _ => return false,
            };
        }
    }
}

/// Whether two choices of `Pick`s read the same local.
fn same_choice(c: &Expr, d: &Expr) -> bool {
    matches!((&c.kind, &d.kind), (ExprKind::Local(k), ExprKind::Local(l)) if k == l)
}

/// The types of the parts of a type and of a place, of the tables of a
/// module that may not have them ([`NoPart`]): the verifier and the stage
/// of the bounds read them here (D-15).
#[derive(Clone, Copy)]
pub struct Parts<'m> {
    pub tys: &'m Types,
    pub types: &'m [TypeDef],
}

/// Why [`Parts`] finds no type: an id out of its table, a part past the
/// end, a field of what has none (a part `Field` of a struct, a tuple).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NoPart {
    Ty(CTy),
    Type(TypeId),
    Local,
    Field,
    TupleField,
    Opaque,
    EnumField,
    NoFields(CTy),
    NoElems(CTy),
}

impl<'m> Parts<'m> {
    pub fn kind(self, t: CTy) -> Result<&'m TyKind, NoPart> {
        self.tys.kinds().get(t.index()).ok_or(NoPart::Ty(t))
    }

    pub fn field(self, base: CTy, i: u32) -> Result<CTy, NoPart> {
        match self.kind(base)? {
            TyKind::Struct(id) | TyKind::Ref(id) => match &self.types.get(id.0 as usize).ok_or(NoPart::Type(*id))?.kind
            {
                TypeDefKind::Struct { fields } => fields.get(i as usize).map(|f| f.1).ok_or(NoPart::Field),
                TypeDefKind::Opaque | TypeDefKind::Event { .. } => Err(NoPart::Opaque),
                TypeDefKind::Enum { .. } => Err(NoPart::EnumField),
            },
            TyKind::Tuple(ts) => ts.get(i as usize).copied().ok_or(NoPart::TupleField),
            _ => Err(NoPart::NoFields(base)),
        }
    }

    pub fn elem(self, base: CTy) -> Result<CTy, NoPart> {
        match self.kind(base)? {
            TyKind::Array(e, _) | TyKind::Span(e) | TyKind::Buf(e) => Ok(*e),
            _ => Err(NoPart::NoElems(base)),
        }
    }

    /// A place has no `ty`: its type is of its form, of the `locals` of its function.
    pub fn place(self, locals: &[Local], p: &Place) -> Result<CTy, NoPart> {
        self.below(locals.get(p.root().0 as usize).map(|x| x.ty).ok_or(NoPart::Local)?, p)
    }

    /// Of [`Parts::place`], given the type of the root of `p`.
    pub fn below(self, root: CTy, p: &Place) -> Result<CTy, NoPart> {
        match p {
            Place::Local(_) => Ok(root),
            Place::Field(b, i) => self.field(self.below(root, b)?, *i),
            Place::Index(b, ..) => self.elem(self.below(root, b)?),
            Place::Payload(b, tag, i) => self.payload(self.below(root, b)?, *tag, *i),
            // Of every alt the same (V-35): of the first.
            Place::Pick { alts, .. } => self.below(root, alts.first().ok_or(NoPart::Field)?),
        }
    }

    pub fn payload(self, base: CTy, tag: u32, i: u32) -> Result<CTy, NoPart> {
        let TyKind::Enum(id) = self.kind(base)? else { return Err(NoPart::NoFields(base)) };
        match &self.types.get(id.0 as usize).ok_or(NoPart::Type(*id))?.kind {
            TypeDefKind::Enum { variants } => {
                let fields = variants.get(tag as usize).map(|v| &v.1).ok_or(NoPart::Field)?;
                fields.get(i as usize).copied().ok_or(NoPart::Field)
            }
            _ => Err(NoPart::NoFields(base)),
        }
    }

    /// The part of a value of `base` one step of a path down.
    pub fn step(self, base: CTy, step: Step) -> Result<CTy, NoPart> {
        match step {
            Step::Field(i) => self.field(base, i),
            Step::Index => self.elem(base),
            Step::Payload(tag, i) => self.payload(base, tag, i),
        }
    }

    /// Each part a value of `t` holds, with its step: the element of an
    /// array of one or more, a field, a field of each variant (none of a
    /// view, of a `Buf`, of an id out of the tables).
    pub fn each(self, t: CTy, f: &mut dyn FnMut(Step, CTy)) {
        let fields = |ts: &[CTy], f: &mut dyn FnMut(Step, CTy)| (0..).zip(ts).for_each(|(i, &p)| f(Step::Field(i), p));
        match self.kind(t) {
            Ok(TyKind::Array(e, n)) if *n > 0 => f(Step::Index, *e),
            Ok(TyKind::Tuple(ts)) => fields(ts, f),
            Ok(TyKind::Struct(id) | TyKind::Enum(id)) => match self.types.get(id.0 as usize).map(|d| &d.kind) {
                Some(TypeDefKind::Struct { fields: fs }) => (0..).zip(fs).for_each(|(i, x)| f(Step::Field(i), x.1)),
                Some(TypeDefKind::Enum { variants }) => (0..).zip(variants).for_each(|(v, (_, ts))| {
                    (0..).zip(ts).for_each(|(i, &p)| f(Step::Payload(v, i), p));
                }),
                _ => {}
            },
            _ => {}
        }
    }
}

impl Expr {
    /// Fields in evaluation order. An empty literal still has a field list.
    pub(crate) fn literal_fields(&self) -> Option<impl Iterator<Item = (u32, &Expr)>> {
        let (fields, items): (&[(u32, Expr)], &[Expr]) = match &self.kind {
            ExprKind::Struct { fields, .. } => (fields, &[]),
            ExprKind::Tuple(xs) => (&[], xs),
            _ => return None,
        };
        Some(fields.iter().map(|(i, x)| (*i, x)).chain((0..).zip(items)))
    }

    /// Of an atom of a tag `tag(q) == k` (either order), `q` and `k`: what
    /// V-11 reads a fact of, and the lowering keeps of the test of an arm
    /// it wraps (R-590).
    pub fn tag_atom(&self) -> Option<(&Expr, u32)> {
        let ExprKind::Cmp { op: CmpOp::Eq, lhs, rhs } = &self.kind else { return None };
        match (&lhs.kind, &rhs.kind) {
            (ExprKind::Tag(q), ExprKind::Lit(Lit::Int(k))) | (ExprKind::Lit(Lit::Int(k)), ExprKind::Tag(q)) => {
                u32::try_from(*k).ok().map(|k| (&**q, k))
            }
            _ => None,
        }
    }

    /// The local at the root of an expression that is a place
    /// ([`Expr::as_place`], then [`Place::root`]), with no place made.
    pub fn place_root(&self) -> Option<LocalId> {
        match &self.kind {
            ExprKind::Local(l) => Some(*l),
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => base.place_root(),
            _ => None,
        }
    }

    /// Whether this expression is a chain on a constant (W8-04 U9, R-530): a
    /// `Const`, or a `Field`, an `Index` (of any index) or a `Payload` of
    /// one. A backend reads it in the constant's storage (C as an lvalue), so
    /// a view may point at it (V-01) and a read copies its leaf only.
    pub fn const_chain(&self) -> bool {
        match &self.kind {
            ExprKind::Const(_) => true,
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } | ExprKind::Payload { base, .. } => {
                base.const_chain()
            }
            _ => false,
        }
    }

    pub(crate) fn const_aggregate(&self, tys: &Types) -> bool {
        tys.is_aggregate(self.ty) && self.const_chain()
    }

    /// The place whose value this expression is, read ([`Expr::as_place`])
    /// or taken by a `Move` (W8-04): a backend reads both alike (C copies
    /// its bytes), so it is the one place of the NRVO, of a place assigned
    /// itself and of the copies counted (`lower::moves`).
    pub fn read_place(&self) -> Option<Place> {
        match &self.kind {
            ExprKind::Move(p) => Some(p.clone()),
            _ => self.as_place(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnOp {
    /// `-`: checked on signed integers, plain on floats.
    Neg,
    /// `!`: logical not on `Bool`, bitwise not on integers.
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

/// Integer overflow behavior (§3.4). Floats are always IEEE; the field is
/// `Checked` on them and means nothing.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Overflow {
    /// Panic on overflow, division by zero, `MIN / -1`, shift >= bits.
    Checked,
    /// As `Checked`, of a sum the stage of the bounds proved not to overflow
    /// (`bounds::Env::fits`; the verifier proves it again, V-41).
    Known,
    /// Two's complement wraparound (`+% -% *%`).
    Wrap,
    /// Saturate at the type's range (`+| -| *|`).
    Sat,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LogicOp {
    And,
    Or,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Lit {
    /// Value fits the expression's integer type.
    Int(i128),
    /// Parsed directly from the source text as `f32` (no double rounding).
    F32(f32),
    F64(f64),
    Bool(bool),
    Char(char),
    Unit,
}

#[derive(Debug, Clone)]
pub struct Arg {
    pub mode: Mode,
    pub expr: Expr,
}

/// What a [`ExprKind::Call`] calls, evaluated before its arguments (§3.5).
#[derive(Debug, Clone)]
pub enum Callee {
    /// A function by its name.
    Fn(FnId),
    /// A value of a function type (§10 rule 5: no call by name).
    Value(Box<Expr>),
}

impl Callee {
    /// The function called by its name.
    pub fn fn_id(&self) -> Option<FnId> {
        match self {
            Callee::Fn(g) => Some(*g),
            Callee::Value(_) => None,
        }
    }

    /// The value called.
    pub fn value(&self) -> Option<&Expr> {
        match self {
            Callee::Fn(_) => None,
            Callee::Value(x) => Some(x),
        }
    }
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub ty: CTy,
    pub span: Span,
    pub kind: ExprKind,
}

/// A read of an opaque event inside the generated boundary (§11.6).
#[derive(Debug, Clone, Copy)]
pub enum EventPart {
    Pos,
    Input,
    /// Only under the matching input number.
    Value(u32),
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    EventRead(Box<Expr>, EventPart),
    Lit(Lit),
    Local(LocalId),
    Const(ConstId),
    /// A clock read that may become a panic after evaluation (§11.3).
    ConstOnPath(ConstId),
    /// A value not yet written, of a Copy type (V-27): the initializer of a
    /// `Let` of a function flow lowering makes, whose elements it writes
    /// before it reads them (D-03, a place of the work of a tick).
    Unset,
    Unary(UnOp, Box<Expr>),
    /// Both operands have the expression's numeric type (shifts: rhs is `U32`).
    Binary {
        op: BinOp,
        overflow: Overflow,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// Scalar comparison; operands share one type. Aggregates use generated `eq` functions.
    Cmp {
        op: CmpOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// Short-circuit `&&` / `||`.
    Logic {
        op: LogicOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// Lossless widening `as` to the expression's type (§3.3).
    Cast(Box<Expr>),
    Call {
        callee: Callee,
        args: Vec<Arg>,
    },
    /// A primitive the backend provides (`prim.rs`).
    Prim {
        prim: Prim,
        args: Vec<Arg>,
    },
    /// Struct field or tuple element by position.
    Field {
        base: Box<Expr>,
        index: u32,
    },
    /// Element of an array / `Span` / `Buf`; the index is `U32`.
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
        bounds: Bounds,
    },
    /// A `Span` over an array or `Buf` place, or over an array a chain on a
    /// `const` reads ([`Expr::const_chain`], V-01).
    SpanOf(Box<Expr>),
    /// A function as a value, of type `FnPtr` (§5.3).
    FnRef(FnId),
    /// An anonymous function that captures as a value of type `Closure` (of a
    /// `fn!` type; one that captures none is `AsClosure(FnRef(g))`): `fn_`
    /// takes its captures last (`FnDef::env`, one or more, V-32), each the
    /// value of a child here, read as a place when it is passed by its
    /// address (`Mode::Borrow.by_address`), else as a value.
    Closure {
        fn_: FnId,
        caps: Vec<Expr>,
    },
    /// A value of an `FnPtr` type as one of the `Closure` type of its
    /// signature, of no environment.
    AsClosure(Box<Expr>),
    /// Each field once (V-01): its number in the declaration and its value,
    /// in the order of evaluation, that of the source (§3.5), the fields it
    /// does not write after.
    Struct {
        ty: TypeId,
        fields: Vec<(u32, Expr)>,
    },
    /// The position and the value of event input `input`, in declaration order.
    Event {
        input: u32,
        fields: Box<[Expr; 2]>,
    },
    Variant {
        ty: TypeId,
        tag: u32,
        fields: Vec<Expr>,
    },
    Array(Vec<Expr>),
    Repeat {
        elem: Box<Expr>,
        n: u32,
    },
    Tuple(Vec<Expr>),
    /// The tag of an enum value (its type is the tag integer).
    Tag(Box<Expr>),
    /// Field `index` of variant `tag` of an enum value (the tag must match).
    Payload {
        base: Box<Expr>,
        tag: u32,
        index: u32,
    },
    IfExpr {
        cond: Box<Expr>,
        then: Block,
        else_: Block,
    },
    /// Switch on the tag of an enum; every tag is covered or `default` is present.
    Switch {
        scrutinee: Box<Expr>,
        arms: Vec<(u32, Block)>,
        default: Option<Block>,
    },
    Block(Block),
    /// The arms in order, until one leaves by a `Leave`: the arms after it
    /// are not run (the general `match`, R-554: each arm `if test { binds;
    /// [if guard] { body; leave v } }`). Each arm is a block a backend opens.
    /// Its value is that of the `Leave` it is left by (`walk::leaving`): of
    /// a type not `()`, no path falls through its last arm (V-34).
    Exits {
        arms: Vec<Block>,
    },
    /// An array of type `[T; n]` built in place, element by element (V-36):
    /// for `var` in `0..n`, increasing, `body` is evaluated and its value
    /// (of type `T`) made in element `var` of where the value goes; with
    /// `n == 0`, never. `var` is a `U32` local of the body only, which no
    /// statement of the body writes (V-28) nor leaves by (a loop of
    /// expressions, `walk::Eval::Loop`); element `var` needs no check.
    /// `call`: the body is that of an anonymous function written in the call
    /// of the source at its span (`array.from_fn`), expanded: a panic in it
    /// is out of that call (§18.1, R-363), which is not counted (§12.5).
    Build {
        var: LocalId,
        n: u32,
        body: Block,
        call: bool,
    },
    /// The value of a place, which is gone after (W8-04): of a type not Copy
    /// (V-12). A backend reads the place (C copies its bytes).
    Move(Place),
    /// A copy of the value of a place of a type not Copy that is Dup (V-12):
    /// of a `RefCount` type, none in phase 1.
    Dup(Place),
    /// The address of the bulk storage supplied to `init`.
    RefOf(Place),
    /// Abort (§9.2); has whatever type the context needs.
    Panic {
        msg: MsgId,
        origin: PanicOrigin,
        /// Of a failed `assert` of a comparison whose operands have `Show`
        /// (§18.1, S-1261), the two values compared, each a read with no
        /// effect; else empty. Only the interpreter evaluates them.
        shown: Vec<Expr>,
    },
}

impl Expr {
    /// A read of exactly one replica, before projections of its own value.
    pub(crate) fn replica(&self, defs: &[ConstDef]) -> Option<ConstId> {
        let mut root = self;
        let mut rank = 0;
        while let ExprKind::Index { base, .. } = &root.kind {
            root = base;
            rank += 1;
        }
        let ExprKind::ConstOnPath(id) = root.kind else { return None };
        (rank > 0 && rank == defs.get(id.0 as usize)?.replicas.len()).then_some(id)
    }

    pub fn new(ty: CTy, span: Span, kind: ExprKind) -> Expr {
        Expr { ty, span, kind }
    }

    /// The place this expression denotes, if it is one.
    pub fn as_place(&self) -> Option<Place> {
        match &self.kind {
            ExprKind::Local(l) => Some(Place::Local(*l)),
            ExprKind::Field { base, index } => Some(Place::Field(Box::new(base.as_place()?), *index)),
            ExprKind::Index { base, index, bounds } => {
                Some(Place::Index(Box::new(base.as_place()?), index.clone(), self.span, *bounds))
            }
            _ => None,
        }
    }
}
