//! Types (spec §4, `design/03-types.md`). Interned: a `TyId`
//! identifies one structural type, so equality is `TyId` equality.

use onsa_diag::hash::{HashMap, HashSet};
use onsa_syntax::ast::Mode;
use serde::{Deserialize, Serialize};

use crate::def::DefId;
use crate::poly::{Over, Poly};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TyId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum IntKind {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
}

impl IntKind {
    pub fn name(self) -> &'static str {
        match self {
            IntKind::I8 => "I8",
            IntKind::I16 => "I16",
            IntKind::I32 => "I32",
            IntKind::I64 => "I64",
            IntKind::U8 => "U8",
            IntKind::U16 => "U16",
            IntKind::U32 => "U32",
            IntKind::U64 => "U64",
        }
    }

    pub fn parse(s: &str) -> Option<IntKind> {
        Some(match s {
            "I8" => IntKind::I8,
            "I16" => IntKind::I16,
            "I32" => IntKind::I32,
            "I64" => IntKind::I64,
            "U8" => IntKind::U8,
            "U16" => IntKind::U16,
            "U32" => IntKind::U32,
            "U64" => IntKind::U64,
            _ => return None,
        })
    }

    pub fn bits(self) -> u32 {
        match self {
            IntKind::I8 | IntKind::U8 => 8,
            IntKind::I16 | IntKind::U16 => 16,
            IntKind::I32 | IntKind::U32 => 32,
            IntKind::I64 | IntKind::U64 => 64,
        }
    }

    pub fn signed(self) -> bool {
        matches!(self, IntKind::I8 | IntKind::I16 | IntKind::I32 | IntKind::I64)
    }

    pub fn in_range(self, v: i128) -> bool {
        let (lo, hi) = self.range();
        lo <= v && v <= hi
    }

    /// Inclusive range of values.
    pub fn range(self) -> (i128, i128) {
        let b = self.bits();
        if self.signed() { (-(1i128 << (b - 1)), (1i128 << (b - 1)) - 1) } else { (0, (1i128 << b) - 1) }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum FloatKind {
    F32,
    F64,
}

impl FloatKind {
    pub fn name(self) -> &'static str {
        match self {
            FloatKind::F32 => "F32",
            FloatKind::F64 => "F64",
        }
    }

    /// The width for the value of a float literal ([`onsa_syntax::float_value`]).
    pub fn width(self) -> onsa_syntax::FloatWidth {
        match self {
            FloatKind::F32 => onsa_syntax::FloatWidth::F32,
            FloatKind::F64 => onsa_syntax::FloatWidth::F64,
        }
    }
}

/// Builtin generic types (spec §4.1). The kind column of §4.1 is in `kind.rs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BuiltinTy {
    /// `Str` (Shared, 0 args)
    Str,
    /// `Bytes` (Shared, 0 args)
    Bytes,
    /// `Array[T]` (Shared)
    Array,
    /// `Map[K, V]` (Shared)
    Map,
    /// `Set[T]` (Shared)
    Set,
    /// `Buf[T]` (Affine; interpreter-only in phase 1, D-08)
    Buf,
    /// `Span[T]` (second-class, §5.3)
    Span,
    /// `Ptr[T]` (Copy, §14)
    Ptr,
}

impl BuiltinTy {
    pub fn name(self) -> &'static str {
        match self {
            BuiltinTy::Str => "Str",
            BuiltinTy::Bytes => "Bytes",
            BuiltinTy::Array => "Array",
            BuiltinTy::Map => "Map",
            BuiltinTy::Set => "Set",
            BuiltinTy::Buf => "Buf",
            BuiltinTy::Span => "Span",
            BuiltinTy::Ptr => "Ptr",
        }
    }

    pub fn parse(s: &str) -> Option<BuiltinTy> {
        Some(match s {
            "Str" => BuiltinTy::Str,
            "Bytes" => BuiltinTy::Bytes,
            "Array" => BuiltinTy::Array,
            "Map" => BuiltinTy::Map,
            "Set" => BuiltinTy::Set,
            "Buf" => BuiltinTy::Buf,
            "Span" => BuiltinTy::Span,
            "Ptr" => BuiltinTy::Ptr,
            _ => return None,
        })
    }

    pub fn arity(self) -> usize {
        match self {
            BuiltinTy::Str | BuiltinTy::Bytes => 0,
            BuiltinTy::Map => 2,
            _ => 1,
        }
    }
}

/// How a const argument (including an array length) reads at a use.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstArg<'a> {
    Poly(&'a Poly),
    Over(Over),
    Value(u32),
    Param(u32),
    Var(u32),
    Error,
}

/// Function type (§4.1). What it captures is not part of the type; whether
/// it may capture is, `may_capture`, the mark of `fn!(…)` (S-1029).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct FnTy {
    pub rt: bool,
    pub may_capture: bool,
    pub params: Vec<(Mode, TyId)>,
    pub ret: TyId,
    pub effects: EffectSet,
}

/// Effect row (§8): the effects by the ids of their declarations (R-83 (2),
/// D-08), which tell what each is (the lang item `Alloc` is
/// `Analysis::alloc`, `Analysis::uses_alloc`; whether one is `blocking` is
/// its declaration's, `Analysis::def`), and its effect row variables.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct EffectSet {
    /// A set, in the order of the declarations (of their ids), which is the
    /// order a row is shown in.
    effects: Vec<DefId>,
    /// The names written that name no effect (`uses {I32}`, an E0308), as
    /// written: the row keeps them, shown and compared by name, as no effect
    /// of an open row (a name not found is left out, S-691).
    pub not_effects: Vec<String>,
    /// Effect-row variables (`e`), as generic parameter indices.
    pub vars: Vec<u32>,
    /// What the names not read (§18.1, S-691) may have meant, as a set of
    /// declarations: the effects of the last name of each. Only where the
    /// row is wanted ([`EffectSet::admits`]); not shown nor counted for a
    /// caller.
    meant: Vec<DefId>,
}

impl EffectSet {
    /// The effects of the row, in the order of their declarations.
    pub fn effects(&self) -> &[DefId] {
        &self.effects
    }

    /// Whether the row has the effect declared by `d`.
    pub fn has(&self, d: DefId) -> bool {
        self.effects.binary_search(&d).is_ok()
    }

    /// Add the effect declared by `d` (once: a set).
    pub fn insert(&mut self, d: DefId) {
        if let Err(i) = self.effects.binary_search(&d) {
            self.effects.insert(i, d);
        }
    }

    /// Add `d` to what a name not read may have meant (S-691).
    pub fn insert_meant(&mut self, d: DefId) {
        if let Err(i) = self.meant.binary_search(&d) {
            self.meant.insert(i, d);
        }
    }

    /// Whether the row, as wanted, admits the effect declared by `d`: it has
    /// it or a name not read may have meant it (§18.1, S-691). The one test
    /// of [`EffectSet::meant`].
    pub fn admits(&self, d: DefId) -> bool {
        self.has(d) || self.meant.binary_search(&d).is_ok()
    }

    /// Add what `other` has and the row has not, its variables not counted
    /// (the join of two branches, §4.7).
    pub fn union(&mut self, other: &EffectSet) {
        other.effects.iter().for_each(|&d| self.insert(d));
        other.meant.iter().for_each(|&d| self.insert_meant(d));
        let new: Vec<String> = other.not_effects.iter().filter(|x| !self.not_effects.contains(x)).cloned().collect();
        self.not_effects.extend(new);
    }

    /// Whether the row has no name at all, shown as no row (§8.1): no
    /// effect, no name that names no effect, no variable. Of the effects
    /// alone, [`EffectSet::effects`]; of the variables alone,
    /// [`EffectSet::is_open`].
    pub fn is_empty(&self) -> bool {
        self.effects.is_empty() && self.not_effects.is_empty() && self.vars.is_empty()
    }

    /// Whether the row has an effect row variable: no judgement of a use
    /// leans on its variables (an E0200 of the declaration, R-27 (3), §8.1).
    pub fn is_open(&self) -> bool {
        !self.vars.is_empty()
    }

    /// Whether each effect of the row is in `wider` (§8.1 rule 2), its
    /// variables not counted ([`EffectSet::is_open`]): of `wider`, what a
    /// name not read may have meant too, not of the row (S-691).
    pub fn within(&self, wider: &EffectSet) -> bool {
        self.effects.iter().all(|&d| wider.admits(d)) && self.not_effects.iter().all(|e| wider.not_effects.contains(e))
    }

    /// The names of the row, as shown (§8.1): the effects by `name_of`, in
    /// the order of their declarations, then the names that name no effect,
    /// then the variables by `var_name`.
    pub fn names(&self, name_of: &dyn Fn(DefId) -> String, var_name: &dyn Fn(u32) -> String) -> Vec<String> {
        let mut names: Vec<String> = self.effects.iter().map(|&d| name_of(d)).collect();
        names.extend(self.not_effects.iter().cloned());
        names.extend(self.vars.iter().map(|&v| var_name(v)));
        names
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Ty {
    Int(IntKind),
    Float(FloatKind),
    Bool,
    Char,
    Unit,
    Array(TyId, TyId),
    Tuple(Vec<TyId>),
    /// A user struct / enum / flow-generated type, with generic arguments.
    Named(DefId, Vec<TyId>),
    Builtin(BuiltinTy, Vec<TyId>),
    Fn(FnTy),
    /// A generic type or const parameter of the enclosing item (index into its generics).
    Param(u32),
    /// An array length or a const argument in a `Named` argument list (`Ring[F32, 4]`
    /// is `Named(Ring, [F32, ConstVal(4)])`).
    ConstVal(u32),
    Poly(Poly),
    Over(Over),
    /// Inference variable (T2-5; unused in this half).
    Var(u32),
    /// A type that failed to resolve; suppresses follow-on errors.
    Error,
}

impl Ty {
    /// Whether it is a number type (§3.3): an integer or a float.
    pub(crate) fn is_number(&self) -> bool {
        matches!(self, Ty::Int(_) | Ty::Float(_))
    }
}

/// The limits of the types the check makes (§4.4, S-264): the one place.
pub const TYPE_DEPTH_LIMIT: u32 = 256;
pub const TYPE_SIZE_LIMIT: u32 = 4096;

/// The rule of an E0422 of a type the check makes (§4.4): written, or of a
/// body (the lowering has its own, of the instances).
pub const LIMIT_RULE: &str = "name an inner part of the type with a `struct`: a declared type counts as one name, \
                              and an alias stands for the whole type it names";

/// The depth and the size of a type (§4.4), each held at its limit + 1: a
/// form (a type with arguments, a tuple, an array, a function type) is a level
/// and one, a name and a const argument (a length) one each; `()` is a form
/// with no parts. The one way of adding them: the check over its interned
/// types, lowering over the types of the instances (`onsa_core`, S-290).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Measure {
    pub depth: u16,
    pub size: u32,
}

impl Measure {
    /// A name or a const argument, and a declared type with no arguments.
    pub const LEAF: Measure = Measure { depth: 0, size: 1 };

    /// A form that counts `own`, before its parts are added.
    pub const fn form(own: u32) -> Measure {
        Measure { depth: 1, size: own }
    }

    /// This form with the part `p` added.
    pub fn with(self, p: Measure) -> Measure {
        let depth = self.depth.max(p.depth + 1).min(TYPE_DEPTH_LIMIT as u16 + 1);
        Measure { depth, size: self.size.saturating_add(p.size).min(TYPE_SIZE_LIMIT + 1) }
    }

    /// Whether it is deeper or larger than the limits (§4.4, E0422).
    pub fn over_limit(self) -> bool {
        u32::from(self.depth) > TYPE_DEPTH_LIMIT || self.size > TYPE_SIZE_LIMIT
    }

    /// The message of an E0422.
    pub fn limit_message(self) -> String {
        if u32::from(self.depth) > TYPE_DEPTH_LIMIT {
            format!("the type is deeper than {TYPE_DEPTH_LIMIT} levels (§4.4)")
        } else {
            format!("the type is larger than {TYPE_SIZE_LIMIT} names and forms (§4.4)")
        }
    }
}

/// The arguments a type is read under (R-30): `Param(i)` stands for
/// `args[i]`, read under `outer`. The walks behind `&Analysis` (kinds,
/// layouts, the drops of `rt`) read a field of a generic type under the
/// arguments of its use, without making the substituted type. `key`: the
/// number of the item a walk made it for (`walk::Known`, R-317).
#[derive(Debug, Clone, Copy)]
pub struct Env<'e> {
    pub args: &'e [TyId],
    pub outer: Option<&'e Env<'e>>,
    pub key: Option<u32>,
}

/// The interner.
#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct Types {
    tys: Vec<Ty>,
    map: HashMap<Ty, TyId>,
    /// What is known of each type from its parts once when it is interned:
    /// so a shared type is judged without being expanded.
    facts: Vec<Facts>,
}

/// What [`Types`] keeps of a type: its measure (§4.4), and whether it holds
/// a type parameter or an inference variable ([`Types::open`]), an inference
/// variable ([`Types::holds_infer_var`]), the error type ([`Types::has_error`]).
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
struct Facts {
    measure: Measure,
    open: bool,
    var: bool,
    error: bool,
    over: Option<Over>,
}

/// The forms of a type a measure counts (§4.4).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    Unit,
    Tuple,
    Array,
    /// A name with its arguments (`Option[T]`, `Span[T]`).
    Applied,
    Fn,
}

/// What a form of `s` counts of its own in a measure (§4.4), besides its
/// parts: the one table, for the check and for lowering.
pub fn form_count(s: Shape) -> u32 {
    match s {
        Shape::Unit | Shape::Tuple | Shape::Fn => 1,
        Shape::Array | Shape::Applied => 2,
    }
}

/// The form of `ty` for its measure (§4.4): what it counts of its own and
/// its parts; `None` for a leaf (a declared type with no arguments is one).
/// The one reading of the forms, for the interner and [`crate::infer::Infer::measure`].
pub(crate) fn form_of(ty: &Ty) -> Option<(u32, Vec<TyId>)> {
    Some(match ty {
        Ty::Unit => (form_count(Shape::Unit), Vec::new()),
        Ty::Tuple(ts) => (form_count(Shape::Tuple), ts.clone()),
        // Core counts the length in the form. Here it is a part of its own.
        Ty::Array(t, n) => (form_count(Shape::Array) - 1, vec![*t, *n]),
        Ty::Named(_, ts) | Ty::Builtin(_, ts) if !ts.is_empty() => (form_count(Shape::Applied), ts.clone()),
        Ty::Fn(f) => (form_count(Shape::Fn), f.params.iter().map(|&(_, t)| t).chain([f.ret]).collect()),
        _ => return None,
    })
}

impl Types {
    pub fn intern(&mut self, ty: Ty) -> TyId {
        if let Some(&id) = self.map.get(&ty) {
            return id;
        }
        let id = TyId(self.tys.len() as u32);
        self.facts.push(self.facts_of(&ty));
        self.tys.push(ty.clone());
        self.map.insert(ty, id);
        id
    }

    /// What is known of `ty`, from what is known of its parts.
    fn facts_of(&self, ty: &Ty) -> Facts {
        let var = matches!(ty, Ty::Var(_)) || matches!(ty, Ty::Poly(p) if p.atoms().any(|x| self.holds_infer_var(x)));
        let open = var || matches!(ty, Ty::Param(_) | Ty::Poly(_));
        let over = if let Ty::Over(e) = ty { Some(*e) } else { None };
        let leaf = Facts { measure: Measure::LEAF, open, var, over, error: matches!(ty, Ty::Error) };
        let Some((own, parts)) = form_of(ty) else { return leaf };
        parts.iter().fold(Facts { measure: Measure::form(own), ..leaf }, |f, p| {
            let pf = self.facts[p.0 as usize];
            Facts {
                measure: f.measure.with(pf.measure),
                open: f.open || pf.open,
                var: f.var || pf.var,
                error: f.error || pf.error,
                over: f.over.or(pf.over),
            }
        })
    }

    /// Whether a type parameter or an inference variable, of a type or of a
    /// length, is in `id`: what a type that is not open holds is the same
    /// wherever it is read (`walk::Known`).
    pub fn open(&self, id: TyId) -> bool {
        self.facts[id.0 as usize].open
    }

    /// Whether an inference variable, of a type or of a length, is in `id`:
    /// the walks of `crate::infer` return at once from a type with none.
    pub fn holds_infer_var(&self, id: TyId) -> bool {
        self.facts[id.0 as usize].var
    }

    /// The measure of `id` (§4.4).
    pub fn measure_of(&self, id: TyId) -> Measure {
        self.facts[id.0 as usize].measure
    }

    /// The depth of `id` (§4.4), at most [`TYPE_DEPTH_LIMIT`] + 1.
    pub fn depth(&self, id: TyId) -> u32 {
        u32::from(self.measure_of(id).depth)
    }

    /// The size of `id` (§4.4), at most [`TYPE_SIZE_LIMIT`] + 1.
    pub fn size(&self, id: TyId) -> u32 {
        self.measure_of(id).size
    }

    /// Whether `id` is deeper or larger than the limits (§4.4, E0422).
    pub fn over_limit(&self, id: TyId) -> bool {
        self.measure_of(id).over_limit()
    }

    pub(crate) fn over(&self, id: TyId) -> Option<Over> {
        self.facts[id.0 as usize].over
    }

    /// Whether the error type is in `id`.
    pub fn has_error(&self, id: TyId) -> bool {
        self.facts[id.0 as usize].error
    }

    /// `ty` read under `env`: a parameter is followed to its argument, read
    /// under the environment around; one with no argument stays.
    pub fn resolve<'e>(&self, mut ty: TyId, mut env: Option<&'e Env<'e>>) -> (TyId, Option<&'e Env<'e>>) {
        while let (Ty::Param(i), Some(e)) = (self.get(ty), env) {
            let Some(&arg) = e.args.get(*i as usize) else { break };
            (ty, env) = (arg, e.outer);
        }
        (ty, env)
    }

    /// Read a generic argument. A parameter or variable can also stand for a
    /// type. Only a type of a known form gives `None`.
    pub fn const_arg(&self, id: TyId) -> Option<ConstArg<'_>> {
        Some(match self.get(id) {
            Ty::ConstVal(n) => ConstArg::Value(*n),
            Ty::Poly(p) => ConstArg::Poly(p),
            Ty::Over(e) => ConstArg::Over(*e),
            Ty::Param(i) => ConstArg::Param(*i),
            Ty::Var(i) => ConstArg::Var(*i),
            Ty::Error => ConstArg::Error,
            Ty::Int(_)
            | Ty::Float(_)
            | Ty::Bool
            | Ty::Char
            | Ty::Unit
            | Ty::Tuple(_)
            | Ty::Array(..)
            | Ty::Named(..)
            | Ty::Builtin(..)
            | Ty::Fn(_) => return None,
        })
    }

    /// Substitute `Ty::Param(i)` with `args[i]` (variables
    /// or concrete), interning the types it makes (R-30: the one substitution).
    pub fn subst(&mut self, ty: TyId, args: &[TyId]) -> TyId {
        if args.is_empty() {
            return ty;
        }
        match self.get(ty).clone() {
            Ty::Param(i) => args.get(i as usize).copied().unwrap_or(ty),
            Ty::Poly(p) => self.rewrite(ty, p, |t, x| match t.get(x) {
                Ty::Param(i) => args.get(*i as usize).copied().unwrap_or(x),
                _ => x,
            }),
            Ty::Array(e, len) => {
                let e2 = self.subst(e, args);
                let len2 = self.subst(len, args);
                self.rebuild_array(e2, len, len2)
            }
            Ty::Tuple(ts) => {
                let ns: Vec<TyId> = ts.iter().map(|&t| self.subst(t, args)).collect();
                self.intern(Ty::Tuple(ns))
            }
            Ty::Named(d, ts) => {
                let ns: Vec<TyId> = ts.iter().map(|&t| self.subst(t, args)).collect();
                self.intern(Ty::Named(d, ns))
            }
            Ty::Builtin(b, ts) => {
                let ns: Vec<TyId> = ts.iter().map(|&t| self.subst(t, args)).collect();
                self.intern(Ty::Builtin(b, ns))
            }
            Ty::Fn(f) => {
                let params: Vec<(Mode, TyId)> = f.params.iter().map(|(m, t)| (*m, self.subst(*t, args))).collect();
                let ret = self.subst(f.ret, args);
                self.intern(Ty::Fn(FnTy { params, ret, ..f }))
            }
            _ => ty,
        }
    }

    /// `ty` with `to` where it has `from`: one walk of its structure, which
    /// does not go into `to`. A declaration of a representative type read at
    /// a type parameter (`crate::traits::MEMBERS`).
    pub fn replace(&mut self, ty: TyId, from: TyId, to: TyId) -> TyId {
        if ty == from {
            return to;
        }
        let t = match self.get(ty).clone() {
            Ty::Array(e, len) => Ty::Array(self.replace(e, from, to), len),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|&t| self.replace(t, from, to)).collect()),
            Ty::Named(d, ts) => Ty::Named(d, ts.iter().map(|&t| self.replace(t, from, to)).collect()),
            Ty::Builtin(b, ts) => Ty::Builtin(b, ts.iter().map(|&t| self.replace(t, from, to)).collect()),
            Ty::Fn(f) => {
                let params = f.params.iter().map(|&(m, t)| (m, self.replace(t, from, to))).collect();
                let ret = self.replace(f.ret, from, to);
                Ty::Fn(FnTy { params, ret, ..f })
            }
            _ => return ty,
        };
        self.intern(t)
    }

    pub fn get(&self, id: TyId) -> &Ty {
        &self.tys[id.0 as usize]
    }

    /// Look up an already-interned structure without interning it.
    pub fn find(&self, ty: &Ty) -> Option<TyId> {
        self.map.get(ty).copied()
    }

    pub fn int(&mut self, k: IntKind) -> TyId {
        self.intern(Ty::Int(k))
    }

    pub fn float(&mut self, k: FloatKind) -> TyId {
        self.intern(Ty::Float(k))
    }

    pub fn unit(&mut self) -> TyId {
        self.intern(Ty::Unit)
    }

    pub fn bool(&mut self) -> TyId {
        self.intern(Ty::Bool)
    }

    pub fn error(&mut self) -> TyId {
        self.intern(Ty::Error)
    }

    pub(crate) fn array(&mut self, elem: TyId, length: u32) -> TyId {
        let n = self.intern(Ty::ConstVal(length));
        self.intern(Ty::Array(elem, n))
    }

    /// A failed const argument leaves the parameter (or its inference
    /// variable) in a length. Replacing it by the error type would change
    /// field mismatches and suppress the note about parameter modes.
    pub(crate) fn rebuild_array(&mut self, elem: TyId, original: TyId, length: TyId) -> TyId {
        let n = match self.const_arg(length) {
            Some(ConstArg::Poly(_) | ConstArg::Over(_)) => length,
            Some(ConstArg::Value(_) | ConstArg::Param(_) | ConstArg::Var(_)) => length,
            Some(ConstArg::Error) | None => original,
        };
        self.intern(Ty::Array(elem, n))
    }

    pub fn builtin(&mut self, b: BuiltinTy, args: Vec<TyId>) -> TyId {
        self.intern(Ty::Builtin(b, args))
    }

    pub fn len(&self) -> usize {
        self.tys.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tys.is_empty()
    }

    /// Scalar type by name (`F32`, `Bool`, ...), if it is one.
    pub fn scalar(&mut self, name: &str) -> Option<TyId> {
        Some(match name {
            "Bool" => self.bool(),
            "Char" => self.intern(Ty::Char),
            "F32" => self.float(FloatKind::F32),
            "F64" => self.float(FloatKind::F64),
            _ => self.int(IntKind::parse(name)?),
        })
    }

    /// Whether the type `ty` is written in parentheses when a `uses` or an
    /// `at` follows it (`follows`): a function type there would take that
    /// `uses` or `at` as its own result's (`fn() -> (fn()) uses {Alloc}` is
    /// not `fn() -> fn() uses {Alloc}`, §8.1; `g: (fn(F32) -> F32) at block`,
    /// §11.3, S-367). The one rule, for [`Self::display`] and the signatures
    /// of `onsa interface` (W3-20/b, W3-10).
    pub fn parens_before_uses(&self, ty: TyId, follows: bool) -> bool {
        follows && matches!(self.get(ty), Ty::Fn(_))
    }

    /// The user types named in `id`, its types within types included (the
    /// arguments, the elements, the parameters and result of a function
    /// type), in the order written (§15.1, S-700). Each type is visited once,
    /// so the work is linear in the types interned, not in the tree they
    /// stand for (`type A2 = (A1, A1)`).
    pub fn named(&self, id: TyId) -> Vec<DefId> {
        let mut out = Vec::new();
        self.named_in(id, &mut HashSet::default(), &mut out);
        out
    }

    /// Whether `id` holds a type or a const parameter, its types within types
    /// included. Each type is visited once, as in [`Self::named`].
    pub fn mentions_param(&self, id: TyId) -> bool {
        self.param_in(id, &mut HashSet::default())
    }

    fn param_in(&self, id: TyId, seen: &mut HashSet<TyId>) -> bool {
        if !seen.insert(id) {
            return false;
        }
        let mut any = |ts: &[TyId]| ts.iter().any(|&t| self.param_in(t, seen));
        match self.get(id) {
            Ty::Param(_) => true,
            Ty::Named(_, ts) | Ty::Tuple(ts) | Ty::Builtin(_, ts) => any(ts),
            Ty::Array(t, n) => any(&[*t, *n]),
            Ty::Fn(f) => {
                let ts: Vec<TyId> = f.params.iter().map(|&(_, t)| t).chain([f.ret]).collect();
                any(&ts)
            }
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Unit => false,
            Ty::Poly(p) => p.atoms().any(|x| matches!(self.get(x), Ty::Param(_))),
            Ty::Over(_) | Ty::ConstVal(_) | Ty::Var(_) | Ty::Error => false,
        }
    }

    fn named_in(&self, id: TyId, seen: &mut HashSet<TyId>, out: &mut Vec<DefId>) {
        if !seen.insert(id) {
            return;
        }
        let mut each = |ts: &[TyId], out: &mut Vec<DefId>| ts.iter().for_each(|&t| self.named_in(t, seen, out));
        match self.get(id) {
            Ty::Named(d, args) => {
                out.push(*d);
                each(args, out);
            }
            Ty::Array(t, _) => each(&[*t], out),
            Ty::Tuple(ts) | Ty::Builtin(_, ts) => each(ts, out),
            Ty::Fn(f) => {
                let ts: Vec<TyId> = f.params.iter().map(|&(_, t)| t).chain([f.ret]).collect();
                each(&ts, out);
            }
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Unit => {}
            Ty::Poly(_) | Ty::Over(_) | Ty::Param(_) | Ty::ConstVal(_) | Ty::Var(_) | Ty::Error => {}
        }
    }

    /// Source-like rendering, with user types by name via `name_of`; a type variable is `?N`.
    pub fn display(&self, id: TyId, name_of: &dyn Fn(DefId) -> String, generic_name: &dyn Fn(u32) -> String) -> String {
        self.display_vars(id, name_of, generic_name, &|i| format!("?{i}"))
    }

    /// [`Types::display`] with the type variables named by `var_name` (a diagnostic does not
    /// show the internal `?N`, R-353).
    pub fn display_vars(
        &self,
        id: TyId,
        name_of: &dyn Fn(DefId) -> String,
        generic_name: &dyn Fn(u32) -> String,
        var_name: &dyn Fn(u32) -> String,
    ) -> String {
        let ty = self.get(id);
        let display = |t: TyId| self.display_vars(t, name_of, generic_name, var_name);
        let list = |xs: &[TyId]| xs.iter().map(|&t| display(t)).collect::<Vec<_>>().join(", ");
        match ty {
            Ty::Int(k) => k.name().to_string(),
            Ty::Float(k) => k.name().to_string(),
            Ty::Bool => "Bool".into(),
            Ty::Char => "Char".into(),
            Ty::Unit => "()".into(),
            Ty::Array(t, len) => format!("[{}; {}]", display(*t), display(*len)),
            Ty::Tuple(ts) => format!("({})", list(ts)),
            Ty::Named(d, args) => {
                if args.is_empty() {
                    name_of(*d)
                } else {
                    format!("{}[{}]", name_of(*d), list(args))
                }
            }
            Ty::Builtin(b, args) => {
                if args.is_empty() {
                    b.name().to_string()
                } else {
                    format!("{}[{}]", b.name(), list(args))
                }
            }
            Ty::Fn(f) => {
                let ps = f
                    .params
                    .iter()
                    .map(|(m, t)| {
                        let m = match m {
                            Mode::Borrow => "",
                            Mode::Inout => "inout ",
                            Mode::Move => "move ",
                        };
                        format!("{m}{}", display(*t))
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let rt = if f.rt { "rt " } else { "" };
                let ret = match display(f.ret) {
                    _ if matches!(self.get(f.ret), Ty::Unit) => String::new(),
                    r if self.parens_before_uses(f.ret, !f.effects.is_empty()) => format!(" -> ({r})"),
                    r => format!(" -> {r}"),
                };
                let eff = if f.effects.is_empty() {
                    String::new()
                } else {
                    format!(" uses {{{}}}", f.effects.names(name_of, generic_name).join(", "))
                };
                let bang = if f.may_capture { "!" } else { "" };
                format!("{rt}fn{bang}({ps}){ret}{eff}")
            }
            Ty::Param(i) => generic_name(*i),
            Ty::ConstVal(n) => n.to_string(),
            Ty::Poly(p) => p.display(display),
            Ty::Over(_) => "_".into(),
            Ty::Var(i) => var_name(*i),
            // What a syntax error left unread (S-59): shown as a hole, so that a
            // diagnostic about the type around it does not name an inner error.
            Ty::Error => "_".into(),
        }
    }
}
