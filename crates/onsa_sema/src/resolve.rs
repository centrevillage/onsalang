//! Modules, their tables of names, imports and cycles (spec §15.1, S-11,
//! S-17, S-20, S-611). The lookups of a path are in `crate::names::lookup`.

use onsa_diag::hash::{HashMap, HashSet};
use onsa_diag::{Code, Diagnostic, FileId, Fix, Span, Stage};
use onsa_syntax::ast::{Ident, ItemId, Path, Vis};
use serde::{Deserialize, Serialize};

use crate::def::{Declared, DefId, DefKind, ModId};
use crate::ty::{BuiltinTy, TyId};

/// Names in scope everywhere (prelude, §15.1) and builtin types (§4.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Builtin {
    /// `I32`, `F32`, `Bool`, `Char`
    Scalar(TyId),
    /// `Str`, `Array`, `Buf`, `Span`, ...
    Generic(BuiltinTy),
    /// `panic` (§9.2).
    Panic,
    /// An operator trait or a standard trait (§6.3): its row of
    /// [`crate::def::TRAITS`]. The compiler's until std declares it (S-659).
    Trait(u8),
    /// A kind constraint, `Copy` or `Dup` (§4.6).
    Kind(crate::def::Bound),
}

/// What a path resolves to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Entity {
    Module(ModId),
    Def(DefId),
    Builtin(Builtin),
    /// A variant of a user enum: `Shape.Circle`.
    Variant(DefId, u32),
    /// A member of a flow namespace (`voice.State`, `voice.init`), or an
    /// associated item of a type (`Point.new`, `F32.PI`); the def itself.
    Member(DefId),
}

/// The kind of a name (§15.1), which a place takes or not: the one table of
/// the E0308 of a name of the wrong kind (S-103, S-713, S-719, S-721).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameKind {
    Function,
    Constant,
    Variant,
    Type,
    Module,
    Flow,
    Trait,
    KindConstraint,
    /// `Escape`: a property of a value, no kind (§4.5, §4.6), written with
    /// the `?` that lifts it.
    Escape,
    Effect,
    /// An effect row variable (§8.1), which §15.1 counts among the names that
    /// are no namespace.
    EffectVar,
    Handler,
    /// A const parameter, a value and a constant (§15.1) that a pattern does
    /// not take (§7, S-185).
    ConstParam,
    /// A local binding or a parameter of a body (§5.1, S-729).
    Local,
}

impl NameKind {
    /// The kind of the name of a def; none of what has no name (an `impl`,
    /// a `test`, an `extern` block).
    pub fn of_def(kind: &DefKind) -> Option<NameKind> {
        Some(match kind {
            DefKind::Fn(_) | DefKind::Unsupported(Declared::Fn) => NameKind::Function,
            DefKind::Const(_) => NameKind::Constant,
            DefKind::Struct(_) | DefKind::Enum(_) | DefKind::Alias(_) | DefKind::Unsupported(Declared::Type) => {
                NameKind::Type
            }
            DefKind::Flow(_) => NameKind::Flow,
            DefKind::Effect { .. } | DefKind::Unsupported(Declared::Effect) => NameKind::Effect,
            DefKind::Unsupported(Declared::Trait) => NameKind::Trait,
            DefKind::Unsupported(Declared::Handler) => NameKind::Handler,
            DefKind::Impl(_) | DefKind::Test { .. } | DefKind::Unsupported(Declared::Block) => return None,
        })
    }

    /// [`Self::of`] of what is named at `span`, which has a kind.
    pub fn of_named(e: Entity, defs: &[crate::def::Def], span: Span) -> NameKind {
        NameKind::of(e, defs).unwrap_or_else(|| onsa_diag::internal::bug(Some(span), "a name of what has no name"))
    }

    /// The kind of what a name resolves to, of the defs `defs`.
    pub fn of(e: Entity, defs: &[crate::def::Def]) -> Option<NameKind> {
        match e {
            Entity::Module(_) => Some(NameKind::Module),
            Entity::Def(d) | Entity::Member(d) => NameKind::of_def(&defs[d.0 as usize].kind),
            Entity::Variant(..) => Some(NameKind::Variant),
            Entity::Builtin(b) => Some(NameKind::of_builtin(b)),
        }
    }

    /// The kind of a name of the prelude or a builtin type.
    pub fn of_builtin(b: Builtin) -> NameKind {
        match b {
            Builtin::Scalar(_) | Builtin::Generic(_) => NameKind::Type,
            Builtin::Panic => NameKind::Function,
            Builtin::Trait(_) => NameKind::Trait,
            Builtin::Kind(crate::def::Bound::Escape) => NameKind::Escape,
            Builtin::Kind(_) => NameKind::KindConstraint,
        }
    }

    /// The kind of a parameter of a heading (§15.1): a type parameter is a
    /// type, a const parameter a value and a constant, an effect-row
    /// variable neither a value nor a namespace.
    pub fn of_generic(kind: &crate::def::GenericKind) -> NameKind {
        match kind {
            crate::def::GenericKind::Type { .. } => NameKind::Type,
            crate::def::GenericKind::Const(_) => NameKind::ConstParam,
            crate::def::GenericKind::Effect => NameKind::EffectVar,
        }
    }

    /// What a name of the kind is at the callee of `x(...)`, or of `x!(...)`
    /// when `bang` (§15.1, §6.1, §5.2): the one table of a body and a
    /// constant expression.
    pub fn at_callee(self, bang: bool) -> Callee {
        match self {
            NameKind::Flow => Callee::Flow,
            NameKind::Constant | NameKind::ConstParam if bang => Callee::NoFunction,
            NameKind::Constant | NameKind::ConstParam => Callee::Value,
            kind if kind.is_value() => Callee::Called,
            _ => Callee::NoValue,
        }
    }

    /// A function, a constant or a variant.
    pub fn is_value(self) -> bool {
        matches!(self, NameKind::Function | NameKind::Constant | NameKind::Variant | NameKind::ConstParam)
    }

    /// A package, a module, a type, a flow or an effect, after which a name
    /// is a member (§15.1).
    pub fn is_namespace(self) -> bool {
        matches!(self, NameKind::Type | NameKind::Module | NameKind::Flow | NameKind::Effect)
    }

    pub fn noun(self) -> &'static str {
        match self {
            NameKind::Function => "a function",
            NameKind::Constant => "a constant",
            NameKind::Variant => "a variant",
            NameKind::Type => "a type",
            NameKind::Module => "a module",
            NameKind::Flow => "a flow",
            NameKind::Trait => "a trait",
            NameKind::KindConstraint => "a kind constraint",
            NameKind::Escape => "the implicit requirement of a type parameter",
            NameKind::Effect => "an effect",
            NameKind::EffectVar => "an effect row variable",
            NameKind::Handler => "a handler",
            NameKind::ConstParam => "a const parameter",
            NameKind::Local => "a local",
        }
    }
}

/// What a name is at the callee of `x(...)` ([`NameKind::at_callee`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Callee {
    /// What is called so, or what a later stage reads there.
    Called,
    /// A flow: in a flow body called with `~` (E0811, §2.6), outside one
    /// the E0821 of §11.1.
    Flow,
    /// A value that is no function: the E0020 of the row `value_call`.
    Value,
    /// A value that is no function called with `!`: E0401, of the types
    /// stage (§5.2, S-812).
    NoFunction,
    /// What is no value: E0308.
    NoValue,
}

/// A name a `use` bound in its module (§15.1): of the module's body only,
/// never of the namespace other modules read (S-611). `span` is the name in
/// the `use`.
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub enum UseBinding {
    Bound {
        entity: Entity,
        span: Span,
    },
    /// A name of a `use` that failed (§18.1, S-462): in the names stage, or
    /// in the syntax stage with the name read. No binding (no E0304 with
    /// another), and an error where it is used when nothing else binds it.
    Failed {
        span: Span,
    },
}

impl UseBinding {
    pub fn entity(&self) -> Option<Entity> {
        match *self {
            UseBinding::Bound { entity, .. } => Some(entity),
            UseBinding::Failed { .. } => None,
        }
    }

    pub fn span(&self) -> Span {
        match *self {
            UseBinding::Bound { span, .. } | UseBinding::Failed { span } => span,
        }
    }
}

/// Where a fix candidate adds a `use` in the file of a module (spec §15.1,
/// R-39): after the last `use` of its top level read whole, or else before
/// its first unit (its doc comments and attributes included).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UseAt {
    /// `"\nuse x"` at the end of the unit of the last `use`.
    After(u32),
    /// `"use x\n"` at the start of the first unit.
    Before(u32),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Import {
    pub path: Path,
    pub names: Option<Vec<Ident>>,
    pub vis: Vis,
    pub span: Span,
    pub item: ItemId,
}

/// What a dependency of a `use` reaches (§15.1, S-594): the module of an
/// item taken, or a module taken and every module below it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DepTarget {
    At(ModId),
    Below(ModId),
}

impl DepTarget {
    /// The module the dependency is on, with what is below it or not.
    pub fn module(self) -> ModId {
        let (DepTarget::At(t) | DepTarget::Below(t)) = self;
        t
    }
}

/// A dependency of a `use`: `name` is the name it takes (or the last
/// element read), `span` the `use`.
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct Dep {
    pub target: DepTarget,
    pub name: Span,
    pub span: Span,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModInfo {
    /// `dsp.voice`; empty for a package root.
    pub path: String,
    /// Index into the flattened package list (`crate::flatten`).
    pub pkg: usize,
    /// Index of the module in `Package::modules`; `None` for directory-only
    /// modules and package roots.
    pub module: Option<usize>,
    pub file: Option<FileId>,
    pub parent: Option<ModId>,
    /// The child modules (of a file, or of a directory only).
    pub children: HashMap<String, ModId>,
    /// The items of the module, by name: of its body and of its namespace.
    pub items: HashMap<String, DefId>,
    /// The names its `use` bound: of its body only (S-611). The first of a
    /// name is in the table.
    pub uses: HashMap<String, UseBinding>,
    /// The names its `pub use` take, the E0200 (§15.1, S-596): failed, and
    /// an error where another `use` takes them from it ([`UseBinding::Failed`]).
    pub pub_use_names: HashSet<String>,
    /// Every name its `use` bound, in the order written (E0304,
    /// `crate::names::clash`).
    pub bound: Vec<(String, Span)>,
    pub imports: Vec<Import>,
    /// The dependencies its `use` make (§15.1, S-594), in the order written.
    pub deps: Vec<Dep>,
    /// The names of its body and of its namespace that are an E0304 or an
    /// E0305 (§15.1, §18.1, S-675): a use of them is an error, whatever
    /// binds them.
    pub clashed: Clashed,
    /// A `use` of it was cut before its names were all read (R-180): a name
    /// of its body that is not found is an error.
    pub unread_use: bool,
    /// It has an `impl` whose heading was not read: the members and the traits
    /// of the types it declares are not all read ([`Modules::unread_members`]).
    pub unread_impl: bool,
    /// Where a candidate adds a `use`; `None` for a module with no file.
    pub use_at: Option<UseAt>,
}

/// The names of an E0304 or an E0305 in the spaces of a module (§15.1).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Clashed {
    pub body: HashSet<String>,
    pub namespace: HashSet<String>,
}

/// The rule of an [`ResolveError::OfAType`] (§15.1): of a type of the name
/// of one of the prelude, written with no `use` (a `use` of it is an E0304),
/// and none when the rule of the prelude names the member too (S-703,
/// `Sema::use_diagnostic`); else the `use` of the type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeRule {
    None,
    Prelude,
    Take,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolveError {
    /// A name the names stage holds as an error (§18.1, S-462, S-675): of a
    /// `use` that failed or of an E0304 or E0305, reported where it is
    /// bound. Its uses get no diagnostic.
    Failed,
    NotFound {
        name: String,
        span: Span,
    },
    /// A name not visible here (E0303): `why` is from [`Modules::hidden_why`].
    NotVisible {
        name: String,
        span: Span,
        defined: Span,
        why: String,
    },
    /// `use kp.Shape.{Circle}`: a variant or an associated item of the
    /// type `ty`, which a `use` does not take (§15.1, R-50).
    OfAType {
        ty: String,
        name: String,
        span: Span,
        rule: TypeRule,
    },
    /// `Self` out of the body of an `impl` and its members' headings (§2.2,
    /// S-595): the one wording of a heading and a body.
    SelfOutsideImpl {
        span: Span,
    },
    /// `a.b` where `a` has no members (`span` is `b`), of the kind `kind`:
    /// after a name that is no namespace, E0308 (§15.1).
    NotANamespace {
        name: String,
        span: Span,
        kind: Option<NameKind>,
    },
    /// The name written `shown` at `span` is of the kind `kind`, which the
    /// place does not take (`want`, "a value"): E0308 (§15.1).
    Kind {
        shown: String,
        span: Span,
        kind: NameKind,
        want: &'static str,
    },
    /// The head of a path outside a `use` names a module or a package with
    /// no `use` of it (§15.1, R-39), or names the own package or module
    /// (`own`, S-673): the candidate of `crate::names::lookup`, or a rule
    /// that shows the form.
    NeedsUse {
        name: String,
        span: Span,
        own: bool,
        fix: Option<Fix>,
        rule: Option<String>,
    },
}

impl ResolveError {
    /// The diagnostic of the error; none of a name held as an error.
    pub fn diagnostic(self) -> Option<Diagnostic> {
        (self != ResolveError::Failed).then(|| self.into_diagnostic())
    }

    pub fn into_diagnostic(self) -> Diagnostic {
        match self {
            ResolveError::Failed => onsa_diag::internal::bug(None, "a diagnostic of a name held as an error"),
            ResolveError::NotFound { name, span } => {
                Diagnostic::new(Stage::Names, Code::E0302, span, format!("cannot find `{name}`")).with_found(name)
            }
            ResolveError::NotVisible { name, span, defined, why } => {
                Diagnostic::new(Stage::Names, Code::E0303, span, format!("`{name}` is not visible here: {why}"))
                    .with_found(name)
                    .with_note(defined, "defined here")
            }
            ResolveError::OfAType { ty, name, span, rule } => {
                let d = Diagnostic::new(
                    Stage::Names,
                    Code::E0302,
                    span,
                    format!(
                        "`{ty}.{name}` is not taken by a `use`: the variants, the associated functions and the \
                         associated constants of a type are named through it"
                    ),
                )
                .with_found(name.clone());
                match rule {
                    TypeRule::None => d,
                    // The names stage does not know the kind of the member: both forms.
                    TypeRule::Prelude => d.with_rule(format!(
                        "`{ty}` is written with no `use`: write `{ty}.{name}`, or `value.{name}(…)` for a method, \
                         where it is used"
                    )),
                    TypeRule::Take => d.with_rule(format!("take `{ty}`, and write `{ty}.{name}` where it is used")),
                }
            }
            ResolveError::SelfOutsideImpl { span } => {
                Diagnostic::new(Stage::Names, Code::E0302, span, "`Self` is only valid inside `impl`")
                    .with_found("Self")
            }
            ResolveError::NotANamespace { name, span, kind: Some(kind) } if !kind.is_namespace() => {
                no_members(&name, kind, span).with_found(name)
            }
            ResolveError::NotANamespace { name, span, .. } => {
                Diagnostic::new(Stage::Names, Code::E0302, span, format!("`{name}` has no members")).with_found(name)
            }
            ResolveError::Kind { shown, span, kind, want } => {
                let msg = format!("`{shown}` is {}, not {want} (§15.1)", kind.noun());
                Diagnostic::new(Stage::Names, Code::E0308, span, msg).with_found(shown)
            }
            ResolveError::NeedsUse { name, span, own, fix, rule } => {
                let msg = if own {
                    format!("cannot find `{name}`: a path does not name its own package or module (§15.1)")
                } else {
                    format!("cannot find `{name}`: another module or a package is named only through a `use`")
                };
                let mut d = Diagnostic::new(Stage::Names, Code::E0302, span, msg).with_found(name);
                if let Some(fix) = fix {
                    d = d.with_fix(fix);
                }
                if let Some(rule) = rule {
                    d = d.with_rule(rule);
                }
                d
            }
        }
    }
}

/// E0308 for a `.` after the name `name` of the kind `kind`, which is no
/// namespace (§15.1), at `span`.
pub(crate) fn no_members(name: &str, kind: NameKind, span: Span) -> Diagnostic {
    let msg = format!("`{name}` is {}, which has no members (§15.1)", kind.noun());
    Diagnostic::new(Stage::Names, Code::E0308, span, msg)
}

/// The order of the visibilities (§15.1): `priv` < no word < `pub`.
fn rank(vis: Vis) -> u8 {
    match vis {
        Vis::Priv => 0,
        Vis::Default => 1,
        Vis::Pub => 2,
    }
}

/// The narrower of two visibilities: how far a member of an inherent `impl`
/// reaches, of its own and its type's (§15.1, S-665), in a heading and in a
/// use (`Modules::member_reach`).
pub fn narrower(a: Vis, b: Vis) -> Vis {
    if rank(a) <= rank(b) { a } else { b }
}

/// Whether a name of `vis` reaches as far as `reach` (§15.1, S-665).
pub fn reaches(vis: Vis, reach: Vis) -> bool {
    rank(vis) >= rank(reach)
}

/// Where a name of `vis` is seen (§15.1): the one wording of the reaches.
pub fn seen(vis: Vis) -> &'static str {
    match vis {
        Vis::Priv => "in its module",
        Vis::Default => "in its package",
        Vis::Pub => "out of its package",
    }
}

/// Why a name of `vis` does not reach a place out of it (§15.1): it is
/// `priv` out of its module, or has no word out of its package.
pub fn hidden_words(vis: Vis) -> String {
    match vis {
        Vis::Priv => format!("is `priv`, seen {} alone", seen(Vis::Priv)),
        Vis::Default | Vis::Pub => format!("is not `pub`, seen {} alone", seen(Vis::Default)),
    }
}

/// What holds a field or a member, as the message of its E0303 names it
/// ([`Modules::hidden_why`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Owner {
    /// The struct of a field.
    Struct,
    /// The type of a member.
    Type,
}

impl Owner {
    fn word(self) -> &'static str {
        match self {
            Owner::Struct => "struct",
            Owner::Type => "type",
        }
    }
}

/// The module graph and the tables of names. Owned by `Analysis`.
#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct Modules {
    pub mods: Vec<ModInfo>,
    /// Package roots, by package index.
    pub roots: Vec<ModId>,
    /// Package names (`std`, the user package), by package index.
    pub names: Vec<String>,
    /// Package roles, by package index (R-88 (1)): what [`Self::is_std`] reads.
    pub roles: Vec<crate::PackageRole>,
    /// The heads of the paths of `use` (§15.1, S-37), by package index: the
    /// modules under the package's root and the roots of the packages it
    /// depends on, by name.
    pub heads: Vec<HashMap<String, ModId>>,
    /// The heads of each package that are an E0304 (a module under the
    /// root of the name of a package depended on, S-246): a path from them
    /// is an error (§18.1, S-675).
    pub clashed_heads: Vec<HashSet<String>>,
    /// Associated items of user types: `impl` methods and consts (§6.2, §6.6).
    pub assoc: HashMap<DefId, HashMap<String, DefId>>,
    /// Associated items of builtin types (`impl F32 { const PI }` in std),
    /// keyed by the scalar's `TyId`, or by `Builtin(b, [])` for generic
    /// builtins (`Buf.zeroed`, `Str.len`).
    pub assoc_builtin: HashMap<TyId, HashMap<String, DefId>>,
    /// The members first of a name that is an E0304 in their table (§6.2,
    /// S-737): no name where it is used, of either (§18.1).
    pub clashed_assoc: HashSet<DefId>,
    /// The types whose members of a trait are not read: their list is not
    /// known (§18.1, S-460, S-774). A use of a name of the trait is an error
    /// with no diagnostic ([`Self::holds_member`]).
    pub held: HashSet<(DefId, crate::def::Bound)>,
    /// The types of an `impl Tr for Ty` of their module whose trait name was
    /// not read (§18.1, S-1019): what it gives them is not known
    /// ([`Self::unread_members`]).
    pub unknown_impls: HashSet<DefId>,
    /// The `impl` written of a trait for a type, the first in the source: a
    /// row is one `impl` (R-127), of the same trait key as `held` and the
    /// members of the bounds.
    pub trait_impls: HashMap<(crate::def::Bound, DefId), DefId>,
    /// The module `std.core`, where the names of the prelude std declares are
    /// (§15.1, S-659); set by `crate::names::prelude::declared`.
    pub core: Option<ModId>,
    /// The enums of `std.core` the compiler knows (S-71); set with `core`.
    pub lang: crate::lang::LangItems,
    /// The graph of the dependencies of the `use` (E0310), made once every
    /// `use` is resolved (`crate::names::cycles`).
    pub(crate) graph: Option<crate::names::ImportGraph>,
}

impl Modules {
    /// Whether the name `name` is one a trait gives the type `d` and is not
    /// read of it ([`Self::held`]).
    pub fn holds_member(&self, d: DefId, name: &str) -> bool {
        crate::traits::member_trait(name).is_some_and(|b| self.held.contains(&(d, b)))
    }

    /// The member `name` of the table `t` of an `impl` (`assoc`,
    /// `assoc_builtin`), named in `from`: `Failed` of an E0304 (§18.1, S-737).
    /// In std it is std's, the first of its table: a member of the user of the
    /// same name is an error of the user alone (R-624). The one test of the
    /// readers of a table (D-15).
    pub(crate) fn assoc_member(
        &self,
        t: Option<&HashMap<String, DefId>>,
        name: &str,
        from: ModId,
    ) -> Result<Option<DefId>, ResolveError> {
        match t.and_then(|t| t.get(name)) {
            // SPEC-GAP(S-1416): an error of the user's `impl` does not reach the paths in std.
            Some(a) if self.clashed_assoc.contains(a) && !self.is_std(from) => Err(ResolveError::Failed),
            a => Ok(a.copied()),
        }
    }

    pub fn get(&self, m: ModId) -> &ModInfo {
        &self.mods[m.0 as usize]
    }

    /// The source of the module `m`, of the packages `flat`
    /// ([`crate::flatten`]): none of a directory alone and of a package root.
    pub(crate) fn source<'p>(&self, flat: &[&'p crate::Package], m: ModId) -> Option<&'p crate::Module> {
        let info = self.get(m);
        flat.get(info.pkg).and_then(|p| info.module.and_then(|i| p.modules.get(i)))
    }

    pub fn get_mut(&mut self, m: ModId) -> &mut ModInfo {
        &mut self.mods[m.0 as usize]
    }

    pub fn add(&mut self, info: ModInfo) -> ModId {
        self.mods.push(info);
        ModId(self.mods.len() as u32 - 1)
    }

    pub fn pkg_of(&self, m: ModId) -> usize {
        self.get(m).pkg
    }

    /// Whether `m` is a module of the package itself, the last of
    /// [`crate::flatten`] (R-88), not of a dependency: what every reader of
    /// the package itself reads (D-15).
    pub fn is_own(&self, m: ModId) -> bool {
        self.pkg_of(m) + 1 == self.names.len()
    }

    /// Whether `m` is a module of the embedded std, by its package's role
    /// (R-88 (1)): the privileges of std read this.
    pub fn is_std(&self, m: ModId) -> bool {
        self.roles[self.pkg_of(m)] == crate::PackageRole::Std
    }

    /// Whether `vis` declared in `decl` is usable from `from` (§15.1, S-36):
    /// `pub` out of the package, no word within the package, `priv` within
    /// the module. Every check of a visibility reads this one.
    pub fn visible(&self, vis: Vis, decl: ModId, from: ModId) -> bool {
        match vis {
            Vis::Pub => true,
            Vis::Default => self.pkg_of(decl) == self.pkg_of(from),
            Vis::Priv => decl == from,
        }
    }

    /// Why a name of visibility `own` is not visible from `from` (§15.1,
    /// S-36), for the message of its E0303: a member or a field whose type
    /// (`owner`, of the kind named) is not visible there is hidden by the
    /// type, else by its own visibility. Not visible, a name is `priv` out of
    /// its module or has no word out of its package.
    pub fn hidden_why(&self, own: Vis, owner: Option<(Owner, &crate::def::Def)>, from: ModId) -> String {
        match owner {
            Some((kind, ty)) if !self.visible(ty.vis, ty.module, from) => {
                format!("its {} `{}` {}", kind.word(), ty.name, hidden_words(ty.vis))
            }
            _ => format!("it {}", hidden_words(own)),
        }
    }

    /// The root module of the package containing `m`.
    pub fn root_of(&self, m: ModId) -> ModId {
        self.roots[self.pkg_of(m)]
    }

    /// The module the head `name` of the path of a `use` written in `from`
    /// names (§15.1, S-37): a module under the package's root or the root
    /// of a package it depends on; never an item or a name a `use` bound.
    pub fn head(&self, from: ModId, name: &str) -> Option<ModId> {
        self.heads[self.pkg_of(from)].get(name).copied()
    }

    /// The path of `m` in a `use` written in `from` (§15.1): from the root of
    /// its package, after the name of the package when it is another one
    /// (`std.math`; `std` for its root). O(its length).
    pub fn abs_path(&self, from: ModId, m: ModId) -> Vec<String> {
        let info = self.get(m);
        let package = (info.pkg != self.pkg_of(from)).then(|| self.names[info.pkg].clone());
        package.into_iter().chain(info.path.split('.').filter(|s| !s.is_empty()).map(String::from)).collect()
    }
}
