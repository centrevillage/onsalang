//! Name resolution, types, effects, rt, exclusivity, and flow checks (M2, M3).
//!
//! This crate takes parsed packages and produces an [`Analysis`]: every
//! definition with its lowered signature, interned types, module scopes, and
//! diagnostics. Bodies are checked by `stages::check_bodies` (T2-5 ..
//! T2-12), in the order of the stages (§18.1).

mod base;
#[cfg(test)]
mod base_tests;
pub mod binding;
pub mod body;
#[cfg(test)]
mod body_tests;
mod bounds;
mod builtin;
pub(crate) mod cast;
#[cfg(test)]
mod choice_guard_tests;
mod chunk;
pub mod clock;
#[cfg(test)]
mod clock_tests;
mod constarg;
pub mod def;
mod deferred;
mod drop_alloc;
mod effects;
#[cfg(test)]
mod effects_tests;
mod exhaust;
#[cfg(test)]
mod exhaust_tests;
#[cfg(test)]
mod exits_tests;
pub mod flow;
pub mod flow_names;
#[cfg(test)]
mod flow_tests;
#[cfg(test)]
mod fn_bang_tests;
pub mod infer;
pub mod int_ops;
pub mod kind;
#[cfg(test)]
mod kind_tests;
pub mod lang;
mod lazy_ast;
mod limits;
mod modes;
mod names;
#[cfg(test)]
mod operator_fix_tests;
pub mod overlap;
#[cfg(test)]
mod overlap_tests;
/// The files of a package tree (§15.1): the driver reads packages with it, and
/// `build.rs` includes the same file to generate the std table.
pub mod package_tree;
#[cfg(test)]
mod par_tests;
mod pat;
pub mod prim;
#[cfg(test)]
mod prim_tests;
mod requirement;
pub mod resolve;
mod rt;
mod sig;
mod signal;
mod slot;
mod sources;
#[cfg(test)]
mod sources_tests;
mod stages;
#[cfg(test)]
mod stages_tests;
mod structpat;
mod summary;
mod tables;
#[cfg(test)]
mod tests;
mod unread;
#[cfg(test)]
mod unread_tests;
mod uses;
#[cfg(test)]
mod uses_tests;
mod walk;
#[cfg(test)]
mod walk_tests;

/// For the unit tests: the text of the diagnostic's range in `text` after
/// applying its candidate `k` (the candidates edit inside that range).
#[cfg(test)]
pub(crate) fn fixed_region(text: &str, d: &onsa_diag::Diagnostic, k: usize) -> String {
    let fix = &d.fixes[k];
    let edits: Vec<&onsa_diag::Edit> = fix.edits().iter().collect();
    let after = onsa_diag::apply_text(text, &edits).expect("the candidate applies");
    let end = d.span.end as usize + after.len() - text.len();
    after[d.span.start as usize..end].to_string()
}
pub mod poly;
#[cfg(test)]
mod poly_tests;
pub mod tails;
#[cfg(test)]
mod tails_tests;
mod traits;
#[cfg(test)]
mod traits_tests;
pub mod ty;
#[cfg(test)]
mod ty_tests;

use std::sync::{Arc, OnceLock};

use onsa_diag::hash::{HashMap, HashSet};
use onsa_diag::timing::{Phase, phase};
use onsa_diag::{Diagnostic, FileId, Span};
use onsa_syntax::{Parsed, Tree};
use serde::{Deserialize, Serialize};

pub use base::{Base, BaseError, analyze_on, analyze_on_with, fresh_std, read_std, std_bytes, std_files};
pub use body::{BodyInfo, Instance, LocalId, LocalInfo, LocalKind, Target};
pub use cast::widens;
pub use clock::{Clock, ClockName, ClockStage};
pub use constarg::{ConstInputs, ConstKey, Fallen, Given, Need, NeverParts, Through, TyKey};
pub use def::{Def, DefId, DefKind, Defs, ModId};
pub use flow::{ClockInfo, FlowId, FlowInfo, FlowLet, InitArg, NodeId, Owner, PlanKind, PlanNode};
pub use kind::Kind;
pub use lazy_ast::LazyAst;
pub use names::body::{named, receiver};
mod position;
pub use names::rename::rename_fixes;
pub use names::{CONST_CYCLE, cycle_diagnostic, cyclic, file_key};
pub use position::Name;
pub use resolve::{Builtin, Entity, ModInfo, Modules, ResolveError};
pub use rt::{CycleCall, RtCall, cycle_calls};
pub use tables::DefTable;
pub use ty::{Ty, TyId, Types};
pub use unread::Held;

/// One parsed source file (spec §15.1: one file = one module).
#[derive(Debug)]
pub struct Module {
    /// Module path from the package root, a name for each part (S-313):
    /// `["dsp", "voice"]` for `dsp/voice.onsa`. A part is the name of a
    /// directory or the file's name without `.onsa`, not split at a `.`
    /// (`a.b.onsa` is `["a.b"]`, another module than `a/b.onsa`, R-46).
    pub segments: Vec<String>,
    pub file: FileId,
    pub text: String,
    /// Read back when first read in a module of a std read back ([`LazyAst`]).
    pub parsed: LazyAst,
    /// None in a module of a std read back ([`Base::decode`], W5-19), whose
    /// analysis has no diagnostic: what reads it is on the way to one.
    pub tree: Option<Tree>,
    /// The words of `text`, made when first asked: the names of a wrapping
    /// function in a note avoid them (S-874).
    pub words: OnceLock<HashSet<String>>,
}

impl Module {
    /// The module of a file just parsed.
    pub fn new(segments: Vec<String>, file: FileId, text: String, parsed: Parsed) -> Module {
        let (parsed, tree) = parsed.split();
        Module { segments, file, text, parsed: LazyAst::new(parsed), tree: Some(tree), words: OnceLock::new() }
    }

    /// The module path as diagnostics show it: `dsp.voice`.
    pub fn path(&self) -> String {
        self.segments.join(".")
    }
}

/// Parse one file; a panic names the file (S-67).
pub fn parse_file(file: FileId, text: &str) -> Parsed {
    parse_file_with(file, text, false)
}

/// Only position queries reread files with failed units (§18.1).
pub fn parse_file_with(file: FileId, text: &str, recover: bool) -> Parsed {
    let _syntax = phase(Phase::Syntax);
    let _scope = onsa_diag::internal::item_scope(Span::new(file, 0, 0));
    let parsed = onsa_syntax::parse(file, text);
    if recover && parsed.units.list.iter().any(|u| u.syntax_failed) {
        drop(parsed);
        onsa_syntax::parse_recovering(file, text)
    } else {
        parsed
    }
}

/// Which package the driver loaded: the embedded std or an ordinary one
/// (R-88 (1)). The privileges of std (the effects phase 1 does not implement,
/// D-08; `target` declarations, D-07) read this, not the package's name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum PackageRole {
    Std,
    Ordinary,
}

/// A package: its modules and the packages it depends on (spec §15.1, §15.3).
///
/// The dependencies are the table of the packages visible to this one, the
/// implicit `std` included; each is visible by its name (in this version a
/// key of `[dependencies]` is a package name). They are shared: a package
/// that two others depend on is one value, which [`flatten`] lists, and so
/// analysis reads, once (R-88 (1)). Making one value of one package is the
/// driver's, which builds the graph once (design 3.3).
#[derive(Debug)]
pub struct Package {
    pub name: String,
    pub modules: Vec<Module>,
    pub deps: Vec<Arc<Package>>,
    pub role: PackageRole,
}

impl Package {
    /// An ordinary package.
    pub fn new(name: impl Into<String>, modules: Vec<Module>, deps: Vec<Arc<Package>>) -> Package {
        Package { name: name.into(), modules, deps, role: PackageRole::Ordinary }
    }

    /// The embedded std: no dependencies.
    pub fn std(modules: Vec<Module>) -> Package {
        Package { name: STD_PACKAGE.into(), modules, deps: Vec::new(), role: PackageRole::Std }
    }
}

/// The name of the embedded standard library's package.
pub const STD_PACKAGE: &str = "std";

/// The version of the embedded std (§15.3), which `onsa --version` shows and
/// a `std = "x.y.z"` entry is compared with: the compiler's version, with
/// which the embedded std changes (S-626).
pub const STD_VERSION: &str = env!("CARGO_PKG_VERSION");

/// One module of the embedded std.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct StdModule {
    /// The module path under `std`, a name for each part: `["dsp", "test"]`.
    pub segments: &'static [&'static str],
    /// The file under `std/`, `/` between the parts: `dsp/test.onsa`.
    pub file: &'static str,
    pub text: &'static str,
}

/// The modules of the embedded std, generated by `build.rs` from the files
/// under `std/` (R-80 (4)), in the order of their paths. Embedded, so that
/// `wasm32` builds need no file I/O.
pub fn std_modules() -> &'static [StdModule] {
    const STD: &[StdModule] = include!(concat!(env!("OUT_DIR"), "/std_modules.rs"));
    STD
}

/// Packages in analysis order: dependencies first (depth-first), the package
/// itself last, each package once however many packages depend on it.
/// `ModInfo::pkg`, the package's ID, indexes this list. A package is the same
/// one when it is the same value (the driver shares it); the graph has no
/// cycle, since a package's dependencies are made before it and do not change.
pub fn flatten(pkg: &Package) -> Vec<&Package> {
    fn go<'a>(p: &'a Package, seen: &mut HashSet<*const Package>, out: &mut Vec<&'a Package>) {
        for d in &p.deps {
            if seen.insert(Arc::as_ptr(d)) {
                go(d, seen, out);
            }
        }
        out.push(p);
    }
    let mut out = Vec::new();
    let mut seen = HashSet::default();
    go(pkg, &mut seen, &mut out);
    out
}

/// Result of analysis (T2-1 .. T2-4). Everything the body checker needs.
#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct Analysis {
    /// The items the build exports (§14.2): those with `@export` of the
    /// package itself, the last of [`flatten`] (a dependency's are not
    /// exported), in the order of the paths of their modules and, in a
    /// module, of their declarations.
    #[serde(skip)]
    pub exports: Vec<DefId>,
    /// Types of ports invalidated by a clock error, by input or flow name (S-1530).
    #[serde(skip)]
    pub bad_clock_types: HashMap<Span, TyId>,
    /// Boundary errors of flows without `@export`, for audition only (S-1509).
    #[serde(skip)]
    pub export_errors: HashMap<DefId, Vec<Diagnostic>>,
    /// Reads of constants with no value yet, in this analysis only.
    #[serde(skip)]
    pub needs: Vec<Need>,
    #[serde(skip)]
    inputs: ConstInputs,
    /// Current type numbers of the closed instances read in this round.
    #[serde(skip)]
    pub const_args: HashMap<ConstKey, Vec<TyId>>,
    /// Earlier roots read again, for lowering to reuse their values.
    #[serde(skip)]
    pub given: HashMap<DefId, Vec<(Vec<TyId>, u32)>>,
    /// Alias references lost on expansion, for the provenance of a wait.
    #[serde(skip)]
    alias_reads: std::cell::RefCell<HashMap<DefId, Vec<DefId>>>,
    /// Modules in an import cycle already reported as E0310 (§18.1).
    #[serde(skip)]
    import_cycles: HashSet<ModId>,
    /// Declarations whose cycle of initializers or instances was reported
    /// on a use instead (E0310, §18.1).
    #[serde(skip)]
    import_cycle_decls: HashSet<DefId>,
    pub modules: Modules,
    #[serde(skip)] // Written separately with the flow chunks (Base::encode).
    pub defs: Defs,
    /// The declarations of effects ([`Def::declares_effect`]) of each name,
    /// in the order of the defs (`Sema::add_def`): what a name not read may
    /// have meant (S-691) and the candidate of an effect not found read them.
    pub(crate) effect_decls: HashMap<String, Vec<DefId>>,
    pub types: Types,
    /// Prelude and builtin type names (§15.1): the compiler's, and the
    /// items of `std.core` (S-659).
    pub prelude: HashMap<String, Entity>,
    /// `TyId` keys of generic builtins in `Modules::assoc_builtin`.
    pub builtin_key: HashMap<ty::BuiltinTy, TyId>,
    /// The key of the members of `[T; N]` there, of std's `impl` of the
    /// arrays (`std/core/seq.onsa`, §15.2, S-861): no type of a program.
    pub array_key: Option<TyId>,
    /// The primitive of each `target` declaration of std (S-69 (2),
    /// [`prim::record`]): lowering reads it, not the name.
    pub prims: HashMap<DefId, prim::PrimRow>,
    /// The names of each body, resolved by the names stage
    /// ([`names::body::walk_bodies`]). Of a base, the chunks after it (W9-10).
    #[serde(skip)]
    pub(crate) names: DefTable<names::body::BodyNames>,
    /// The order of the declarations of types and their cycles (E0311,
    /// `sig::decls`).
    pub(crate) decls: sig::Decls,
    /// Summaries of kinds and drops by declaration.
    pub(crate) known: walk::Known,
    /// Typed bodies of functions, tests and `const` initializers (T2-5).
    /// Of a base, the chunks after it (W9-10).
    #[serde(skip)]
    pub bodies: DefTable<BodyInfo>,
    /// Typed and rated flow bodies (T3-1), the input of flow lowering (T3-5).
    pub flows: flow::Flows,
    /// The defs of failed items (`onsa_syntax::ast::Item::failed`, S-59):
    /// their bodies are not checked, and a use of what was not read gets no
    /// diagnostic (R-71, S-260). A name the names stage holds as an error is
    /// no error of its unit (§18.1, S-692): it leaves no mark here.
    pub failed: HashMap<DefId, onsa_syntax::ast::Failed>,
    /// The defs whose signature or declaration reads what the check does not
    /// read and gets no diagnostic for it: a name the names stage holds as an
    /// error, by its spelling (`Self::record_if_held`) or as a path
    /// (`Self::unread_path`), or a member of a def a syntax error cut. Their
    /// check goes on (§18.1, S-692), and a fix of the name can show an error
    /// they did not report. A read in a body marks the body instead
    /// ([`BodyInfo::read_unread`]).
    pub read_held: HashSet<DefId>,
    pub diagnostics: Vec<Diagnostic>,
    /// The diagnostics of the paths of the modules, outside every unit (the
    /// E0304 of a module under the root of the name of a package, §15.1):
    /// each is reported, as those of the input's paths. Those the driver
    /// makes from the paths of the files (`Loaded::input_diagnostics`)
    /// meet these at one place, `onsa_driver::analyze`: two paths, as they
    /// are made at two stages (the files read, the table of the heads).
    pub path_diagnostics: Vec<Diagnostic>,
    /// The names the stages resolved, each with the position of its use (§2.3, S-82): what the candidate of an
    /// E0320 renames ([`rename_fixes`]). A cell, as the one resolution of a
    /// path ([`Analysis::typed_members`]) reads the analysis. A base holds
    /// none of std's ([`Base::new`]): no E0320 of a package renames them.
    pub(crate) uses: std::cell::RefCell<Vec<(position::Reference, Span)>>,
    /// The earliest stage that failed in the unit of each def, as of the
    /// last stage of the bodies that read it (`stages::check_bodies`).
    pub(crate) failures: stages::Failures,
    /// What its stages run on: the part before is of the base it continues
    /// ([`analyze_on`]), none of a fresh analysis.
    pub(crate) start: base::Start,
}

impl Analysis {
    /// A provisional E0818 on a constant may disappear on fallback (§11.3).
    pub fn has_constant_bulk_error(&self) -> bool {
        !self.flows.constant_bulk.is_empty()
    }

    /// After evaluation the remaining E0818s block lowering like other flow errors.
    pub fn finish_constant_bulk(&mut self, pkg: &Package) {
        if self.has_constant_bulk_error() {
            self.failures = stages::Failures::of(pkg, self);
            self.flows.constant_bulk.clear();
        }
    }

    pub fn def(&self, id: DefId) -> &Def {
        &self.defs[id.0 as usize]
    }

    pub fn is_prelude(&self, d: DefId) -> bool {
        self.prelude.get(&self.def(d).name) == Some(&Entity::Def(d))
    }

    /// The declarations of effects of the name `name`, in the order of the defs.
    pub(crate) fn effects_named(&self, name: &str) -> &[DefId] {
        self.effect_decls.get(name).map_or(&[], Vec::as_slice)
    }

    /// The flow the call `call` in the flow body of `body` makes an instance
    /// of (`f~(x)`, `util.lp~(x)`, §11.5), as the names stage decided it
    /// (`names/body/flow.rs`, D-15); `None` of any other call (a delay,
    /// `sample_rate()`). The one place a reader outside the checker (the
    /// reference evaluator) takes it from.
    pub fn instance_of(&self, body: DefId, call: onsa_syntax::ast::ExprId) -> Option<DefId> {
        self.names.get(&body)?.instance(call)
    }

    /// The modifier the call `call` in the flow body of `body` is
    /// (`lp~(x).when~(c)`, §11.9, §11.10), with its receiver and the head
    /// of its chain, as the names stage decided it
    /// (`names/body/modifiers.rs`, D-15); `None` of any other call. The one
    /// place a reader outside the checker (the reference evaluator) takes
    /// it from (R-512).
    pub fn modifier_of(
        &self,
        body: DefId,
        call: onsa_syntax::ast::ExprId,
    ) -> Option<(flow_names::Modifier, onsa_syntax::ast::ExprId, onsa_syntax::ast::ExprId)> {
        self.names.get(&body)?.modifier(call).map(|m| (m.modifier, m.receiver, m.head))
    }

    /// The builtin of a flow (a delay, `sample_rate`, `sample_tick`; §2.2,
    /// §11.4) that the name `name` of a callee in the flow body of `body`
    /// is ([`named`] of the callee), as the names stage found it: a name an
    /// item or a `use` of the module takes is no builtin (E0304, S-675;
    /// `names/body/paths.rs`, D-15). `None` of any other name.
    pub fn flow_builtin(&self, body: DefId, name: onsa_syntax::ast::ExprId) -> Option<flow_names::FlowBuiltin> {
        match self.names.get(&body)?.paths.get(&name)? {
            names::body::PathRes::FlowBuiltin(b) => Some(*b),
            _ => None,
        }
    }

    /// A predeclared flow binding that hides a visible name (E0304).
    pub fn clashing_binding(&self, body: DefId, pat: onsa_syntax::ast::PatId) -> bool {
        self.names.get(&body).is_some_and(
            |n| matches!(n.pats.get(&pat), Some(names::body::PatRes::Bind(b)) if n.clashes.contains_key(b)),
        )
    }

    /// A type annotation already lowered by the names stage, even when a
    /// name error kept the types stage from checking the body (S-1530).
    pub fn body_annotation(&self, body: DefId, annotation: onsa_syntax::ast::TypeId) -> Option<TyId> {
        let (ty, diagnostic) = self.names.get(&body)?.types.get(&annotation)?;
        diagnostic.is_none().then_some(*ty)
    }

    /// The effect `Alloc` of `std.core`, a lang item (D-08, [`lang::LangItems`]).
    pub fn alloc(&self) -> Option<DefId> {
        self.modules.lang.alloc()
    }

    /// Whether the effect row `row` has `Alloc`, the lang item (D-08).
    pub fn uses_alloc(&self, row: &ty::EffectSet) -> bool {
        self.alloc().is_some_and(|d| row.has(d))
    }

    /// Whether a row of the module `from` can have the effect declared by
    /// `d` in this version: `Alloc`, and of std every effect of it (D-08,
    /// S-74). The one test of it: the names stage reads a row by it
    /// (`crate::sig::read_effects`), and an E0601 has a fix by it (S-97).
    pub(crate) fn effect_written(&self, d: DefId, from: ModId) -> bool {
        Some(d) == self.alloc() || self.def(d).declares_effect() && self.modules.is_std(from)
    }

    /// The field `name` of the struct `d`, with its index, when `d` is a
    /// struct of named fields that declares it (§6.1): the first of that
    /// name, as every use of a field reads it (a pattern's reach asks for the
    /// first of that name not visible, `structpat.rs::written_reach`);
    /// whether it is visible, reached or of a struct a syntax error cut
    /// ([`Self::partly_read`]) is the caller's.
    pub(crate) fn named_field(&self, d: DefId, name: &str) -> Option<(usize, &def::FieldDef)> {
        let def::Fields::Named(fields) = &self.def(d).as_struct()?.fields else { return None };
        fields.iter().enumerate().find(|(_, f)| f.name == name)
    }

    /// The name of `owner` in the path of its member: the type of an `impl`,
    /// with its flow if a flow generates it (`voice.State`).
    pub fn owner_name(&self, owner: DefId) -> String {
        let def = self.def(owner);
        let DefKind::Impl(i) = &def.kind else { return def.name.clone() };
        if let Ty::Named(d, _) = self.types.get(i.self_ty) {
            return self.shown_name(*d);
        }
        // `[T; N]`, `Span[T]` of std (§5.3): by the names of the parameters.
        self.display_under(i.self_ty, &i.generics)
    }

    pub fn defs_of_module(&self, m: ModId) -> impl Iterator<Item = (DefId, &Def)> {
        self.defs_in(move |module| module == m)
    }

    /// In definition order, without opening flow chunks of dependencies.
    pub fn own_defs(&self) -> impl Iterator<Item = (DefId, &Def)> {
        self.defs_in(|m| self.modules.is_own(m))
    }

    fn defs_in(&self, select: impl Fn(ModId) -> bool) -> impl Iterator<Item = (DefId, &Def)> {
        (0..self.defs.len()).filter(move |&i| select(self.defs.module(i))).map(|i| (DefId(i as u32), &self.defs[i]))
    }

    /// The parsed AST of a module, given the package that was analyzed.
    pub fn ast<'a>(&self, pkg: &'a Package, m: ModId) -> Option<&'a Module> {
        self.modules.source(&flatten(pkg), m)
    }

    /// Module of a file, if the file is one.
    pub fn module_of_file(&self, file: FileId) -> Option<ModId> {
        self.modules.mods.iter().position(|m| m.file == Some(file)).map(|i| ModId(i as u32))
    }

    /// Resolve a path from inside module `from`.
    pub fn resolve_path(&self, from: ModId, path: &onsa_syntax::ast::Path) -> Result<Entity, ResolveError> {
        self.modules.resolve_path(from, path, (&self.prelude, &self.defs, &self.builtin_key))
    }

    /// Whether the path names what the names stage holds as an error (§18.1,
    /// S-462, S-675), and if it does, records `def` in [`Self::read_held`]
    /// (the side effect). The one test of the places of `def` that read a
    /// name by its spelling and do not resolve it (an effect, a bound, a
    /// derived trait): there, such a name gets no diagnostic either.
    pub(crate) fn record_if_held(&mut self, def: DefId, from: ModId, path: &onsa_syntax::ast::Path) -> bool {
        let held = matches!(self.resolve_path(from, path), Err(ResolveError::Failed));
        if held {
            self.read_held.insert(def);
        }
        held
    }

    /// Whether the path that did not resolve (`err`) names what the check
    /// does not read (§18.1): a name the names stage holds as an error
    /// (S-462, S-675) or a member of a def a syntax error cut or of an alias
    /// of the error type ([`Self::through_partly_read`]). Such a path gets no
    /// diagnostic: the error type in a type place, the end of the check of
    /// the body in a value place (S-692). If it is one, records `def` in
    /// [`Self::read_held`] (the side effect).
    pub(crate) fn unread_path(
        &mut self,
        def: DefId,
        from: ModId,
        path: &onsa_syntax::ast::Path,
        err: &ResolveError,
    ) -> bool {
        let unread = self.unread(from, path, err);
        if unread {
            self.read_held.insert(def);
        }
        unread
    }

    /// Whether the path that did not resolve (`err`) names what the check
    /// does not read, as of [`Self::unread_path`], which records it.
    pub(crate) fn unread(&self, from: ModId, path: &onsa_syntax::ast::Path, err: &ResolveError) -> bool {
        *err == ResolveError::Failed || self.through_partly_read(from, path)
    }

    /// Only exports of this package reach the target (§14.2).
    pub fn has_exports(&self) -> bool {
        !self.exports.is_empty()
    }

    fn collect_exports(&self) -> Vec<DefId> {
        let module = |d: &DefId| self.def(*d).module;
        let mut out: Vec<DefId> = self.own_defs().filter_map(|(id, d)| d.export.is_some().then_some(id)).collect();
        out.sort_by(|a, b| self.modules.get(module(a)).path.cmp(&self.modules.get(module(b)).path));
        out
    }

    /// Fully qualified name of a def (`dsp.voice.State`), for diagnostics.
    pub fn qualified_name(&self, id: DefId) -> String {
        let def = self.def(id);
        let mut parts = Vec::new();
        if let Some(owner) = def.owner {
            parts.push(self.qualified_name(owner));
        } else {
            let m = self.modules.get(def.module);
            if !m.path.is_empty() {
                parts.push(m.path.clone());
            }
        }
        parts.push(def.name.clone());
        parts.join(".")
    }

    /// The name of a def as its module writes it: of an item a flow
    /// generates, with the flow (`voice.State`); of a default, with its
    /// struct (`S.x`); of a member of an `impl`, with its type (`P.K`).
    pub fn shown_name(&self, id: DefId) -> String {
        let def = self.def(id);
        let Some(o) = def.owner else { return def.name.clone() };
        match &self.def(o).kind {
            DefKind::Impl(i) if matches!(self.types.get(i.self_ty), Ty::Error) => def.name.clone(),
            DefKind::Flow(_) | DefKind::Struct(_) | DefKind::Impl(_) => format!("{}.{}", self.owner_name(o), def.name),
            _ => def.name.clone(),
        }
    }

    /// Render a type with user types by their short names, where the list of
    /// its type parameters is not known (`<i>`, [`Analysis::param_names`]).
    pub fn display_type(&self, ty: TyId) -> String {
        self.display_under(ty, &[])
    }

    /// `ty` of the body of `def`, its type parameters by the names it (or the
    /// `impl` of a method) writes (R-256), else as [`Analysis::display_type`].
    pub(crate) fn display_in(&self, ty: TyId, def: DefId) -> String {
        self.display_under(ty, &body::generics_of(self, def))
    }

    /// `ty` with user types by their short names, a type a flow generates
    /// with the flow (`g.Params`, R-437, [`Analysis::shown_name`]), and its
    /// type parameters by the names of `generics` ([`Analysis::param_names`]).
    pub fn display_under(&self, ty: TyId, generics: &[def::GenericDef]) -> String {
        self.types.display(ty, &|d| self.shown_name(d), &Self::param_names(generics))
    }

    /// The type parameter `i` by its name in `generics`, the list it is of
    /// (R-256), else `<i>` (a list not known where it is shown). The one
    /// naming of the type parameters a diagnostic and the interface show.
    pub fn param_names(generics: &[def::GenericDef]) -> impl Fn(u32) -> String + '_ {
        |i| generics.get(i as usize).map_or_else(|| format!("<{i}>"), |g| g.name.clone())
    }

    /// The body of `id`, by what it is: of a function, a `test`, an
    /// initializer and a flow, which may have no expression (a declaration of
    /// a `trait`, §6.3); none of another def. The one table of them (D-15).
    pub(crate) fn body_kind(&self, id: DefId) -> Option<def::BodyKind<'_>> {
        use def::BodyKind;
        Some(match &self.def(id).kind {
            DefKind::Fn(f) => BodyKind::Fn(f),
            DefKind::Test { body, .. } => BodyKind::Test(*body),
            DefKind::Const(c) => BodyKind::Initializer(c),
            DefKind::Flow(f) => BodyKind::Flow(f),
            DefKind::Struct(_)
            | DefKind::Enum(_)
            | DefKind::Alias(_)
            | DefKind::Impl(_)
            | DefKind::Effect { .. }
            | DefKind::Unsupported(_) => return None,
        })
    }

    /// The def is of an item whose heading a syntax error cut
    /// ([`onsa_syntax::ast::Failed::Heading`]): a function of it is an error
    /// to its users (a call of it is not checked against it).
    pub fn heading_failed(&self, id: DefId) -> bool {
        self.failed.get(&id) == Some(&onsa_syntax::ast::Failed::Heading)
    }

    /// The def is of an item a syntax error cut before its end
    /// ([`onsa_syntax::ast::Failed::Body`] or `Heading`): some of its fields,
    /// variants or value were not read, and their uses get no diagnostic
    /// (S-260). An item read whole whose unit has another syntax error
    /// (`Failed::Unit`) is not one.
    pub fn partly_read(&self, id: DefId) -> bool {
        matches!(self.failed.get(&id), Some(onsa_syntax::ast::Failed::Body | onsa_syntax::ast::Failed::Heading))
    }

    /// The longest prefix of `path` that names a def names a def a syntax
    /// error cut (S-260) or an alias of the error type (§18.1, R-271): the
    /// rest of the path is not known, and a path that does not resolve gets
    /// no diagnostic (R-71).
    pub fn through_partly_read(&self, from: ModId, path: &onsa_syntax::ast::Path) -> bool {
        for k in (1..path.segments.len()).rev() {
            let prefix = onsa_syntax::ast::Path { segments: path.segments[..k].to_vec(), span: path.span };
            match self.resolve_path(from, &prefix) {
                Ok(Entity::Def(d)) => return self.partly_read(d) || self.error_alias(d),
                // A generated type may have a failed heading of its own
                // (§18.1, S-1411). Otherwise keep looking for its owner.
                Ok(Entity::Member(d)) if self.heading_failed(d) => return true,
                _ => {}
            }
        }
        false
    }

    /// A conversion flow whose port failed after the names stage keeps
    /// its boundary items as failed headings (§18.1).
    pub(crate) fn unknown_conversion_member(&self, d: DefId) -> bool {
        self.heading_failed(d) && self.conversion_member(d).is_some()
    }

    /// The flow of `d` when `d` is an item it made but did not generate: not
    /// in its members once its signature is lowered (§11.6, S-1087).
    pub(crate) fn not_generated(&self, d: DefId) -> Option<DefId> {
        let flow = self.def(d).owner?;
        let members = &self.def(flow).as_flow()?.members;
        (!members.iter().any(|&(_, x)| x == d)).then_some(flow)
    }

    /// The E0302 or E0810 at `span` of `d` when its flow does not generate it
    /// ([`Self::not_generated`]): of the types stage, which decides it, at a
    /// `use`, a type and a path of a body alike (§11.6, §18.1, S-1087).
    pub(crate) fn not_generated_error(&self, d: DefId, span: Span) -> Option<Diagnostic> {
        Some(self.missing_member_error(self.not_generated(d)?, d, span))
    }

    fn missing_member_error(&self, flow: DefId, d: DefId, span: Span) -> Diagnostic {
        if self.def(d).as_fn().is_some() && self.conversion_member(d).is_some() {
            let what = format!("the use of `{}`", self.shown_name(d));
            return Self::conversion_error(onsa_diag::Stage::Types, span, &what);
        }
        let msg = format!("cannot find `{}`", self.shown_name(d));
        let err = Diagnostic::new(onsa_diag::Stage::Types, onsa_diag::Code::E0302, span, msg);
        self.with_ungenerated_notes(err, flow, &self.def(d).name)
    }

    fn conversion_error(stage: onsa_diag::Stage, span: Span, what: &str) -> Diagnostic {
        let msg = format!("{what} requires a flow with no input or output at `sample / N` or `sample * N` (§11.9)");
        Diagnostic::new(stage, onsa_diag::Code::E0810, span, msg)
            .with_rule("run the flow inside a flow at `sample` with `.down~(N)` or `.up~(N)`")
    }

    /// Uses of boundary functions of a derived clock and the flow's `@export` (§18.1).
    pub(crate) fn boundary_gate(&self, d: DefId, span: Span) -> Option<Diagnostic> {
        if self.def(d).as_fn().and_then(|f| f.flow_fn).is_some_and(def::FlowFn::crosses_boundary) {
            let flow = self.def(d).owner?;
            self.def(flow).as_flow().filter(|fd| !fd.ports_in_error)?;
            return self.not_generated_error(d, span);
        }
        let fd = self.def(d).as_flow().filter(|fd| !fd.ports_in_error)?;
        let stage = onsa_diag::Stage::Flow;
        if fd.has_ratio {
            return Some(Self::conversion_error(stage, span, "`@export`"));
        }
        None
    }

    /// The def is an alias of the error type (§18.1, R-271): a struct, a
    /// variant or a member written through it is not known.
    pub fn error_alias(&self, id: DefId) -> bool {
        matches!(self.def(id).kind, DefKind::Alias(t) if matches!(self.types.get(t), Ty::Error))
    }

    /// The type `Self` stands for in the def `id` (§2.2, S-595): the type of
    /// the `impl` it is a member of; none out of one.
    pub(crate) fn self_ty_of(&self, id: DefId) -> Option<TyId> {
        match &self.def(self.def(id).owner?).kind {
            DefKind::Impl(i) => Some(i.self_ty),
            _ => None,
        }
    }

    pub fn kind_of(&self, ty: TyId) -> Option<Kind> {
        kind::kind_of(self, ty)
    }
}

/// Analyze a package and its dependencies (T2-1 .. T2-4).
pub fn analyze(pkg: &Package) -> Analysis {
    fresh(pkg, &ConstInputs::default())
}

fn fresh(pkg: &Package, inputs: &ConstInputs) -> Analysis {
    match run(pkg, Analysis::default(), inputs) {
        Ok(a) => a,
        Err(base::Fallback) => onsa_diag::internal::bug(None, "a fresh analysis fell back to itself"),
    }
}

/// The stages of `pkg` on `a`, from its start (the one way of a fresh
/// analysis and of a continued one): a continued one falls back when the
/// package writes in the base ([`base::Fallback`]).
fn run(pkg: &Package, mut a: Analysis, inputs: &ConstInputs) -> Result<Analysis, base::Fallback> {
    a.inputs = inputs.clone();
    // Finish a dependency before collecting the next package: even defs
    // made late (field defaults and flow attributes) keep their base ids.
    let run = base::Start::through(&a, flatten(pkg).len());
    for k in run.pkgs.clone() {
        a.start = base::Start::through(&a, k + 1);
        a = sig::collect_and_lower(pkg, a)?;
        stages::check_bodies(pkg, &mut a);
    }
    a.start = run;
    // Allow the driver to evaluate these constants before blocking their units.
    a.diagnostics.extend(a.flows.constant_bulk.iter().cloned());
    a.exports = a.collect_exports();
    a.inputs = ConstInputs::default();
    Ok(a)
}

/// The module (file) a def was declared in.
pub(crate) fn module_of_def<'p>(pkg: &'p Package, a: &Analysis, id: DefId) -> Option<&'p Module> {
    a.ast(pkg, a.def(id).module)
}

/// The noun of the form `kind` of a value that is no integer, as a message
/// names it (§7, §4.5): a float, string, character or `Bool` literal
/// ([`literal_noun`]), a tuple, an array. The one table of
/// `body::Checker::non_integer_form` and of a constant expression
/// (`constarg`).
pub(crate) fn non_integer_noun(kind: &onsa_syntax::ast::ExprKind) -> Option<&'static str> {
    use onsa_syntax::ast::{ExprKind, Lit};
    match kind {
        ExprKind::Lit(Lit::Int { .. }) => None,
        ExprKind::Lit(lit) => Some(literal_noun(lit)),
        ExprKind::Tuple(_) => Some("a tuple"),
        ExprKind::Array(_) | ExprKind::Repeat { .. } => Some("an array"),
        _ => None,
    }
}

/// The noun of the literal `lit`, as a message names it.
pub(crate) fn literal_noun(lit: &onsa_syntax::ast::Lit) -> &'static str {
    use onsa_syntax::ast::Lit;
    match lit {
        Lit::Int { .. } => "an integer literal",
        Lit::Float { .. } => "a float literal",
        Lit::Bool(_) => "a `Bool` literal",
        Lit::Str(_) => "a string literal",
        Lit::Char(_) => "a character literal",
    }
}
