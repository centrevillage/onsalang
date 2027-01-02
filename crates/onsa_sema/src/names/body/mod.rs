//! The names stage of the bodies (spec §5.1, §15.1, §18.1): one walk of each
//! body (a function, a test, a `const` initializer, a flow) that resolves
//! its names once and keeps them in a record ([`BodyNames`]), which the
//! types stage, modes and the later stages read (D-15).
//!
//! The parts: this module (the record and the entry [`walk_bodies`]),
//! `scope` (the tree of the scopes, the bindings and the lookup of a local),
//! `exprs` (the walk of the statements, expressions and patterns, and of
//! a flow body), `calls` (the form of a call its callee decides), `flow`
//! (the `~` of a call of a flow body and its instances), `flow_forms` (what
//! a flow body cannot contain), `flow_order` (the order of its names and
//! its clocks), `paths` (the names
//! whose head is no local) and `cycles` (the cycles of the constants and of
//! the flow instances, from the records).
//!
//! The walk reports the first error of the names of a body (§18.1), and
//! the types stage does not check a body it reported in. The types stage
//! reads the record for the names of the expressions, patterns, struct
//! literals and types of the body, and makes its locals from the bindings
//! of the record.

mod calls;
mod consts;
mod cycles;
mod exprs;
mod flow;
mod flow_forms;
mod flow_order;
mod kinds;
mod modifiers;
mod paths;
pub(crate) use calls::unwrapped;
pub(crate) use consts::{ConstScope, const_names, const_path_names};
pub(crate) use exprs::heads;
pub(crate) use flow::{clock_after, misplaced_default, par_head};
pub(crate) use flow_forms::{FLOW_ARG, no_flow_form};
pub(crate) use kinds::METHOD_IS_CALLED;
pub(crate) use modifiers::ModifierCall;
pub(crate) use paths::{is_value, not_a_struct};
pub(crate) use scope::{unused, unused_binding};
pub(crate) use type_args::{Form, names_only, own_count_error, own_kinds, own_params};
mod scope;
#[cfg(test)]
mod tests;
mod type_args;

use std::collections::{BTreeSet, VecDeque};

use onsa_diag::Diagnostic;
use onsa_diag::hash::{HashMap, HashSet};
use onsa_syntax::ast::{
    Ast, ExprId, ExprKind, Ident, ItemKind, Mode, Param, ParamName, PatId, StmtId, StmtKind, TypeId,
};
use serde::{Deserialize, Serialize};

use crate::def::{BodyKind, DefKind, FlowInput, GenericDef, ModId};
use crate::flow_names::FlowBuiltin;
use crate::resolve::Entity;
use crate::sig::Pos;
use crate::ty::TyId;
use crate::{Analysis, DefId, Package, flatten};

/// A binding of a body: an index of [`BodyNames::bindings`], in the order the
/// walk declares them: the source order, except that a `let` and a `var`
/// are declared after their value (`let x = { let y = 1; y }` declares `y`,
/// then `x`). The types stage gives the binding `b` the local `LocalId(b.0)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub(crate) struct BindingId(pub u32);

/// A scope of a body: an index of [`BodyNames::scopes`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub(crate) struct ScopeId(pub u32);

/// The names of one body, made once by the names stage. A name chain
/// (`a.b.c`, `Field(Field(Path(a), b), c)`) has a record at each node the
/// names stage resolves: the nodes of the namespaces it passes and the node
/// where it stops, an item ([`PathRes::Item`]) whatever its kind; what
/// follows is a field or a method, which the types stage resolves. A chain
/// with a name the names stage holds as an error (§18.1, S-692) has no
/// record at any node, the namespaces before that name included. A binding
/// that hides a name it sees is the walk's E0304 (§5.1), which stops it
/// there: no use of the name after it has a record (§18.1). An
/// expression with no record is one the names stage does not decide (a
/// literal, an operator, a field of a value), one of a chain held as an
/// error, or one after the name that stopped the walk.
#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub(crate) struct BodyNames {
    /// The bindings, by [`BindingId`].
    pub bindings: Vec<Binding>,
    /// A `Path`, `Field` or `Feedback` (`^y`) node of a name chain.
    pub paths: HashMap<ExprId, PathRes>,
    /// The bindings that hide a name (E0304, §5.1), which is read above
    /// them, to the local they hide (none: a name of the module).
    pub clashes: HashMap<BindingId, Option<BindingId>>,
    /// A pattern that binds a name or names a constructor.
    pub pats: HashMap<PatId, PatRes>,
    /// A struct literal (`P { … }`, `Self { … }`, through an alias).
    pub structs: HashMap<ExprId, StructRes>,
    /// What the struct literals with a last `...` make (§4.4, S-919), each
    /// once: the body reads all the defaults of each of them.
    pub filled: BTreeSet<DefId>,
    /// A hole of a string literal (§2.4): the literal and the index of the
    /// hole in its [`onsa_syntax::ast::StrLit::segments`], to the names of
    /// the hole the names stage resolves (the index of the name in the path
    /// of the hole, and its record), in order; the last one is the end.
    pub interp: HashMap<(ExprId, u32), Vec<(u32, PathRes)>>,
    /// The tree of the scopes, by [`ScopeId`]; the first is the scope of the
    /// parameters of the body. A scope is opened by a block, an arm of a
    /// `match` (its pattern, guard and body), a `for` (its pattern and body,
    /// not the iterated value), the parameters of an anonymous function and
    /// the variable of a `par` (with its body).
    pub scopes: Vec<ScopeInfo>,
    /// An anonymous function to the bindings outside it that it reads (it
    /// captures them, §5.3), in the order of their first read: those
    /// that the anonymous functions inside it read too. A `par` outside a
    /// flow body is one too (§7: its body reads as one captures); a reader
    /// tells them by the kind of the expression.
    pub captures: HashMap<ExprId, Vec<BindingId>>,
    /// A typed hole `_` (E0421, §18.1) to the bindings visible at it, from
    /// the outermost scope, each in the order of the walk.
    pub holes: HashMap<ExprId, Vec<BindingId>>,
    /// The types written in the body (an annotation, the type after `as`, a
    /// parameter and the result of an anonymous function, §4.4), lowered once
    /// by the names stage: the type, and the diagnostic of the types stage at
    /// it (E0412, …), which the types stage reports when it reaches it.
    pub types: HashMap<TypeId, (TyId, Option<Diagnostic>)>,
    /// The type arguments `::[…]` of the body (§4.5) that go to a name of
    /// it, lowered once by the names stage: of a `TypeArgs` node (`0`) or of
    /// the segment `k` of a struct literal. The type they make with a type
    /// before them, which the record after them has as its `owner` (none for
    /// a name that takes none), and the diagnostic of the types stage at them
    /// (E0412, E0416, …), which it reports when it reaches them.
    pub type_args: HashMap<(ExprId, u32), (Option<TyId>, Option<Diagnostic>)>,
    /// The node of a function with type arguments for its own parameters
    /// (`id` of `id::[U8]`, §4.5) to them, as [`Self::type_args`] has them:
    /// the tuple of them, in the order of [`own_params`]; the error type when
    /// they have an error.
    pub own: HashMap<ExprId, TyId>,
    /// The type arguments after a member of a value (`v.m::[I32]`, §4.5,
    /// S-977), whose method the types stage finds: at their node, whether
    /// each is a constant expression by its form (S-981), the tuple of them
    /// lowered so, and the diagnostic of the types stage in them, which the
    /// check of the method reports after their kinds and count (none of a
    /// method it does not know, §18.1: not in [`Self::all_reported`]).
    pub members: HashMap<ExprId, (Vec<bool>, TyId, Option<Diagnostic>)>,
    /// The effect row of an anonymous function, read once by the names stage
    /// as the row of a signature (§8.1, S-738).
    pub effects: HashMap<ExprId, crate::ty::EffectSet>,
    /// The instances of flows (`f~(x)`, §11.5) of a flow body, in the order
    /// of the walk: the call, the flow and its name; the edges of the cycles
    /// of E0817, and the calls the flow stage checks as instances (`flow.rs`,
    /// the one place that decides it, D-15).
    pub instances: Vec<(ExprId, DefId, onsa_diag::Span)>,
    /// A call of [`Self::instances`] to its index there.
    pub instance_of: HashMap<ExprId, usize>,
    /// The calls of the modifiers of an instance (`lp~(x).down~(2)`,
    /// §11.10) of a flow body, which the types stage and the flow stage
    /// check: the one place that decides one (`modifiers.rs`, D-15).
    pub modifiers: HashMap<ExprId, ModifierCall>,
    /// The clock of each `e at k` of a flow body, its name looked up (§11.3,
    /// R-472, S-1078): the one lookup that the types stage reads, which
    /// evaluates the N of a derived clock for the clocks.
    pub clocks: HashMap<ExprId, crate::clock::ClockRef>,
    /// The `if`s and `match`es in the first argument of a delay that choose
    /// by a `^name` (§11.2): an `if` by its condition, a `match` by its
    /// scrutinee or a guard of any arm. The one judgment (`flow_order.rs`, D-15)
    /// of what may hold state in their branches, which the walk of the clocks reads.
    pub past_chosen: HashSet<ExprId>,
    /// §11.2: every name of such a pattern counts as a feedback read.
    pub past_lets: HashSet<StmtId>,
    /// What diverges (§7), which [`crate::body::BodyInfo::diverging`] takes.
    pub diverging: crate::tails::Diverging,
    /// `false` when the walk stopped before the end of the body: at an error
    /// of the names stage ([`Self::reported`]), or at a name the names stage
    /// holds as an error (§18.1, S-692), where the types stage stops too with
    /// no diagnostic. The record is partial, and what comes after the stop is
    /// missing from it, the bindings, the [`Binding::reads`] and the captures
    /// included (a stage that reports E0309 from the record reads only a
    /// complete one). A name held as an error in a type does not stop it.
    pub complete: bool,
    /// The walk reported an error of the names stage (the first of the
    /// body): the types stage does not check the body (§18.1).
    pub reported: bool,
    /// A type of the body reads what the check does not read (a name held as
    /// an error, S-690): [`crate::body::BodyInfo::read_unread`].
    pub read_unread: bool,
    /// The chains held as an error (§18.1, S-692), at the node the walk
    /// read them at: the uses of a name of E0304 or E0305, which get no
    /// diagnostic. Also the constant expression where such a chain
    /// stopped the walk, so a flow can stop at it too (§18.1).
    /// Every other node with no record is a form whose names the
    /// walk does not read (a field of what is no name, `f().x`).
    pub held: HashSet<ExprId>,
}

impl BodyNames {
    /// The node of the name at the root of the place `e` and its binding: a
    /// local, and its fields, tuple elements and elements, through
    /// parentheses (§5.1, [`Ast::place_root_node`]); `None` of any other
    /// value. The one definition of a place (D-15): of the types stage, the
    /// binding stage, [`crate::sources`] and the modes.
    pub(crate) fn place_root(&self, ast: &Ast, e: ExprId) -> Option<(ExprId, BindingId)> {
        let root = ast.place_root_node(e)?;
        match self.paths.get(&root) {
            Some(PathRes::Local(b)) => Some((root, *b)),
            _ => None,
        }
    }

    /// The flow the call `e` makes an instance of ([`Self::instances`]).
    pub(crate) fn instance(&self, e: ExprId) -> Option<DefId> {
        self.instance_of.get(&e).map(|&k| self.instances[k].1)
    }

    /// The modifier the call `e` is ([`Self::modifiers`]).
    pub(crate) fn modifier(&self, e: ExprId) -> Option<ModifierCall> {
        self.modifiers.get(&e).copied()
    }

    /// The first diagnostic of the type arguments `::[…]` of the chain `e`
    /// ends, from its head ([`Self::type_args`]): the one part the types
    /// stage (`Checker::type_args_of`) and the reader of the constant
    /// expressions (`crate::constarg`, S-329) report them by.
    pub(crate) fn args_diag(&self, ast: &Ast, e: ExprId) -> Option<&Diagnostic> {
        let (mut first, mut cur) = (None, e);
        while let ExprKind::Field { base, .. } | ExprKind::TypeArgs { base, .. } = &ast.expr(cur).kind {
            first = self.type_args.get(&(cur, 0)).and_then(|(_, d)| d.as_ref()).or(first);
            cur = *base;
        }
        first
    }

    /// The safety net of the readers of the type arguments (the check's
    /// `Checker::type_args_of`, the reader of a constant expression of a
    /// type, `reader`): one that read to its end (`done`) reported every
    /// diagnostic of them, else an internal error at the one left (R-426).
    pub(crate) fn all_reported(&self, done: bool, reader: &str) {
        if let (true, Some((_, Some(d)))) = (done, self.type_args.values().find(|v| v.1.is_some())) {
            onsa_diag::internal::bug(Some(d.span), format!("type arguments whose diagnostic {reader} did not report"));
        }
    }

    /// Keep the type arguments `at` as `lowered` (the type, and the
    /// diagnostics of `crate::sig`'s one lowering of them): the type in
    /// [`Self::type_args`] and in the `owner` of the record after them (in
    /// [`Self::members`] after a member of a value), with the first
    /// diagnostic; one of the names stage is `Err`, which stops the walk there.
    fn put_args(&mut self, at: Listed, (ty, diags): (TyId, Vec<Diagnostic>)) -> Result<(), Diagnostic> {
        let d = diags.into_iter().next();
        if let Some(d) = d.as_ref().filter(|d| d.stage == onsa_diag::Stage::Names) {
            return Err(d.clone());
        }
        let (key, to) = (at.key, at.to);
        let x = to.filter(|_| matches!(at.of, ArgsOf::Own(_)));
        match (at.of, x, to.and_then(|x| self.paths.get_mut(&x))) {
            (ArgsOf::Member(kinds), ..) => return Ok(_ = self.members.insert(key.0, (kinds, ty, d))),
            (_, Some(x), _) => _ = self.own.insert(x, ty),
            (_, _, Some(PathRes::Item { owner, .. })) => *owner = Some(ty),
            _ => to.and_then(|x| self.structs.get_mut(&x)).into_iter().for_each(|s| s.owner = Some(ty)),
        }
        self.type_args.insert(key, (Some(ty), d));
        Ok(())
    }
}

/// One binding of a body (§5.1).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct Binding {
    pub name: String,
    /// The name where it is first bound.
    pub span: onsa_diag::Span,
    pub kind: BindingKind,
    /// The patterns that bind it: one, or one in each branch of a choice
    /// (`(x, 0) | (0, x)`, §7). Empty for a binding no pattern makes (a
    /// parameter, `self`, a `var`, an input of a flow, the variable of a
    /// `par`).
    pub sites: Vec<PatId>,
    /// Where its value comes from (W4-16 reads it with `sites`).
    pub origin: Origin,
    /// The scope it is declared in.
    pub scope: ScopeId,
    /// The reads of it (E0309, §5.1): every use of its name, a read in an
    /// anonymous function that captures it, a hole of a string (§2.4) and
    /// `^y` included, and an index in the target of an assignment. The root of
    /// the target of an assignment is no read, through fields, indexes, tuple
    /// elements and parentheses (`t.q = 1`, `xs[n] = 1` reads `n` and not
    /// `xs`, `(a).0 = 1`).
    pub reads: u32,
}

/// What a binding is; one-to-one with [`crate::body::LocalKind`], except the
/// bindings of a flow (an input, a `let`, the variable of a `par`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum BindingKind {
    Param(Mode),
    SelfParam(Mode),
    Let,
    Var,
    For { moved: bool },
    MatchBind,
    ClosureParam(Mode),
    FlowInput,
    FlowLet,
    ParVar,
}

/// The root of the value of a binding; of a binding no pattern makes, the
/// one key the types stage finds it by.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub(crate) enum Origin {
    /// A parameter of the function, by its index in the parameters of the
    /// signature (`FnDef::params`, which `self` is not one of).
    Param(u32),
    SelfParam,
    Let(StmtId),
    Var(StmtId),
    For(StmtId),
    /// A pattern of the arm `arm` of a `match` on `scrutinee`.
    Arm {
        scrutinee: ExprId,
        arm: u32,
    },
    /// A parameter of an anonymous function, by its index in its list.
    Closure {
        closure: ExprId,
        param: u32,
    },
    FlowInput(u32),
    /// The variable of the `par` expression.
    Par(ExprId),
}

/// What a node of a name chain resolves to.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub(crate) enum PathRes {
    Local(BindingId),
    /// A const parameter of the item, by its index.
    ConstParam(u32),
    /// A type parameter of the item (`T.…`), by its index.
    TypeParam(u32),
    /// A namespace the chain passes: a module, a flow, a type (an alias by
    /// its def, `Self` by the type it stands for), at a node before the one
    /// it stops at.
    Namespace(Entity),
    /// The item at the node where the chain stops, whatever its kind: at
    /// its last name, or at the name after which a name is no member (a
    /// value, whose fields and methods follow: `g` of `g.y`; the receiver
    /// of a method, which the types stage reports when it is no value). A
    /// module or a type at the place of a value is the types stage's error
    /// (E0308 from W4-04 U8); a member of a def whose heading a syntax error
    /// cut is an error with no diagnostic there (S-59, R-71). `owner` is the
    /// type an alias or `Self` before it stands for (§4.4, S-91, S-595;
    /// `crate::names::typed`), which decides its type arguments; `Self`
    /// alone is the type, with its own `owner`.
    Item {
        entity: Entity,
        owner: Option<TyId>,
        /// A missing conversion (§3.3): the signature stands in for one on `owner`.
        missing: bool,
    },
    /// A member the bounds of the type parameter `param` give (`T.ZERO`,
    /// `T.from`, §15.1, §3.3): `member` is the declaration of the
    /// representative type of its row ([`crate::traits::MEMBERS`]), and the
    /// types stage reads it as a member of the parameter.
    BoundMember {
        param: u32,
        member: DefId,
    },
    /// A builtin name of a flow body (§2.2, §11.4), recorded where the flow
    /// stage reads it (the callee of a delay or of `sample_rate()`); anywhere
    /// else it is not found (S-720, `paths.rs`).
    FlowBuiltin(FlowBuiltin),
}

impl PathRes {
    pub(crate) fn item(entity: Entity, owner: Option<TyId>) -> Self {
        Self::Item { entity, owner, missing: false }
    }
}

/// What a pattern binds or names.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub(crate) enum PatRes {
    Bind(BindingId),
    /// The item the path of a pattern names (`None`, `Shape.Circle(r)`,
    /// `Point { x, y }`, `LIMIT`): a constructor, a constant, or what the
    /// types stage reports as neither; `owner` as of [`PathRes::Item`].
    Ctor {
        entity: Entity,
        owner: Option<TyId>,
    },
    /// The member of a type parameter (`T.ZERO`, §7), as of
    /// [`PathRes::BoundMember`]: this stage cannot make the type `T`, which
    /// its signature may not name.
    BoundMember {
        param: u32,
        member: DefId,
    },
}

/// The item the path of a struct literal names (a struct, or what the types
/// stage reports as none), and the type the literal names it by.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub(crate) struct StructRes {
    pub entity: Entity,
    pub owner: Option<TyId>,
}

/// A scope of a body: its parent, and the bindings declared in it in order.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct ScopeInfo {
    pub parent: Option<ScopeId>,
    pub bindings: Vec<BindingId>,
}

/// A type written in a body, or the effect row of the anonymous function,
/// with the visible locals it names ([`Walker::site`]).
type Site = (Typed, HashSet<String>);

#[derive(Debug, Clone)]
enum Typed {
    /// A type written at its place (`sig::wellformed`).
    Type(TypeId, Pos),
    Row(ExprId),
    /// The type arguments after a type ([`BodyNames::type_args`]).
    Args(Box<Listed>),
}

/// The type arguments `args` at `key` after the name `path` (the chain up
/// to it), of `of`; the type they make goes to the `owner` of the record of
/// `to`, the next name, the struct literal or a variant of the prelude. Of
/// the own parameters of a function, they go to [`BodyNames::own`] at `to`,
/// its name; after a member of a value, to [`BodyNames::members`].
#[derive(Debug, Clone)]
struct Listed {
    key: (ExprId, u32),
    of: ArgsOf,
    path: onsa_syntax::ast::Path,
    args: onsa_syntax::ast::TypeArgList,
    to: Option<ExprId>,
}

/// What type arguments of an expression are of (§4.5): the one decision of
/// the names stage, which `crate::sig` lowers them by (D-15, R-426).
#[derive(Debug, Clone)]
pub(crate) enum ArgsOf {
    /// The type `Entity` names, or the enum of a variant of the prelude.
    Type(Entity),
    /// The own parameters of the function.
    Own(DefId),
    /// A member of a value, a method or a field, which the types stage
    /// finds: whether each is a constant expression by its form (S-981).
    Member(Vec<bool>),
}

/// The node of the names of `e`: through the type arguments after them
/// (`id::[U8]` of `id::[U8](250)`, §4.5), the node with their record; of
/// a callee, the member whose base is the receiver (`v.m::[I32]`). The one
/// reading of the callee through them for the later stages and Core.
pub fn named(ast: &Ast, e: ExprId) -> ExprId {
    match ast.expr(e).kind {
        ExprKind::TypeArgs { base, .. } => base,
        _ => e,
    }
}

/// The receiver of the method call whose callee is `callee` (`v` of
/// `v.m(x)` and of `v.m::[I32](x)`), when the callee is a member of a
/// value. The one reading of the receiver for the later stages and Core.
pub fn receiver(ast: &Ast, callee: ExprId) -> Option<ExprId> {
    match ast.expr(named(ast, callee)).kind {
        ExprKind::Field { base, .. } => Some(base),
        _ => None,
    }
}

/// The walk of a body stopped: the record is partial
/// ([`BodyNames::complete`]).
struct Stop;
type W = Result<(), Stop>;

/// Why the walk of a body stops at a name.
enum Fail {
    /// The error of the names stage at it.
    Report(Diagnostic),
    /// A name the names stage holds as an error, or what the check does not
    /// read ([`Analysis::unread`]): no diagnostic.
    Held,
    /// A form whose error is of a later stage, and which the walk does not
    /// read into: `unsafe` and `handle` outside a flow body (E0200, whose
    /// names this version does not read, S-713).
    Later,
}

/// Walk the body of every function, test, `const` initializer and flow of
/// the package and its dependencies (the defs `crate::body::check_all`
/// checks), after the names of the modules and the signatures are known,
/// and keep their records in [`Analysis::names`].
pub(crate) fn walk_bodies(pkg: &Package, a: &mut Analysis) {
    let flat = flatten(pkg);
    let mut names = HashMap::default();
    for id in a.new_defs() {
        let def = a.def(id);
        let Some(item) = def.item else { continue };
        let Some(module) = a.modules.source(&flat, def.module) else { continue };
        if a.skip_body(id, module) {
            continue;
        }
        let ast = &module.parsed.ast;
        // The type and const parameters a body sees (`crate::body::generics_of`,
        // S-918); `Self` of an `impl`. The inputs of a flow.
        let self_ty = a.self_ty_of(id);
        let (body, params, inputs): (ExprId, &[Param], Option<&[FlowInput]>) = match a.body_kind(id) {
            Some(BodyKind::Fn(f)) => match f.body {
                Some(b) => (b, fn_params(ast, item), None),
                None => continue,
            },
            Some(BodyKind::Test(body)) => (body, &[], None),
            Some(BodyKind::Initializer(c)) => match c.value {
                Some(v) => (v, &[], None),
                None => continue,
            },
            Some(BodyKind::Flow(f)) => (f.body, &[], Some(&f.inputs)),
            None => continue,
        };
        let generics = crate::body::generics_of(a, id);
        // A panic names this declaration (S-67).
        let _scope = onsa_diag::internal::item_scope(def.span);
        let mut w = Walker::new(a, id, ast, &module.text, (&generics, self_ty, body));
        let flow = inputs.is_some();
        let done = match inputs {
            Some(inputs) => w.walk_flow(inputs, body),
            None => {
                // `self` is a binding of a method of an `impl`.
                let has_self = def.owner.is_some_and(|o| matches!(a.def(o).kind, DefKind::Impl(_)));
                w.walk_fn(params, has_self, body)
            }
        };
        let (mut out, fail, sites) = (w.out, w.failure, (w.type_sites, w.flow_types));
        out.complete = done.is_ok();
        let fail = lower_types(a, id, (ast, &module.text), (&generics, self_ty), sites, &mut out).or(fail);
        match fail {
            Some(Fail::Report(d)) => {
                out.complete = false;
                out.reported = true;
                a.diagnostics.push(d);
            }
            Some(Fail::Held | Fail::Later) => out.complete = false,
            None => {}
        }
        // The unused bindings of a flow body are the flow stage's, which
        // knows what is reached (`flow::reads`, S-726).
        if out.complete && !flow {
            a.diagnostics.extend(unused(&out, &|_| None).map(|(b, r)| unused_binding(b, ast, r)));
        }
        names.insert(id, out);
    }
    a.names.extend(names);
    cycles::report(&flat, a);
}

pub(crate) fn lifted_names(a: &mut Analysis, id: DefId, module: &crate::Module) -> Option<BodyNames> {
    let f = a.def(id).as_flow()?;
    let src = (&module.parsed.ast, module.text.as_str());
    let generics = crate::body::generics_of(a, id);
    let mut w = Walker::new(a, id, src.0, src.1, (&generics, None, f.body));
    w.walk_flow(&f.inputs, f.body).ok()?;
    let (mut names, sites) = (w.out, (w.type_sites, w.flow_types));
    names.complete = true;
    lower_types(a, id, src, (&generics, None), sites, &mut names).is_none().then_some(names)
}

/// Lower the types written in the body of `def`, in the order of the walk
/// (`sites`, those before the name that stopped it), into the record: the
/// first error of the names stage among them comes before that name's, and
/// stops the body (§18.1). The types of the `let`s of a flow the walk did
/// not reach (`late`), which the types stage reads ahead of the statements,
/// are after the stop: an error of the names stage there is none, and the
/// locals they name are not looked up.
fn lower_types(
    a: &mut Analysis,
    def: DefId,
    (ast, text): (&Ast, &str),
    (generics, self_ty): (&[GenericDef], Option<TyId>),
    (sites, late): (Vec<Site>, VecDeque<(StmtId, Site)>),
    out: &mut BodyNames,
) -> Option<Fail> {
    let held = a.read_held.contains(&def);
    let m = a.def(def).module;
    let mut fail = None;
    let late = late.into_iter().map(|(_, (t, _))| ((t, HashSet::default()), true));
    for ((site, locals), late) in sites.into_iter().map(|t| (t, false)).chain(late) {
        let (t, pos) = match site {
            Typed::Type(t, pos) => (t, pos),
            Typed::Args(at) => {
                let site = (&at.of, &at.path, &at.args);
                let lowered = crate::sig::lower_args_in_body(a, (m, ast, text), (generics, self_ty, def), site, locals);
                if let Err(d) = out.put_args(*at, lowered) {
                    fail = Some(Fail::Report(d));
                    break;
                }
                continue;
            }
            Typed::Row(e) => {
                let ExprKind::Closure { effects, .. } = &ast.expr(e).kind else { continue };
                let (set, errors) = crate::sig::read_effects(a, def, m, (generics, self_ty, &locals), effects.as_ref());
                out.effects.insert(e, set);
                if let Some(d) = errors.into_iter().next() {
                    fail = Some(Fail::Report(d));
                    break;
                }
                continue;
            }
        };
        let (ty, diags) = crate::sig::lower_type_in_body(a, m, ast, text, generics, self_ty, def, (t, locals, pos));
        let d = diags.into_iter().next();
        let names = d.as_ref().filter(|d| d.stage == onsa_diag::Stage::Names);
        match names {
            Some(_) if late => drop(out.types.insert(t, (ty, None))),
            Some(d) => {
                fail = Some(Fail::Report(d.clone()));
                break;
            }
            None => drop(out.types.insert(t, (ty, d))),
        }
    }
    // What a type reads and the check does not is the body's (S-690).
    out.read_unread = !held && a.read_held.remove(&def);
    fail
}

/// The parameters written in the heading of the function `item`.
fn fn_params(ast: &Ast, item: onsa_syntax::ast::ItemId) -> &[Param] {
    match &ast.item(item).kind {
        ItemKind::Fn(fd) => &fd.params,
        ItemKind::Target(inner) => match inner.as_ref() {
            ItemKind::Fn(fd) => &fd.params,
            _ => &[],
        },
        _ => &[],
    }
}

/// The walk of one body of the module `m`.
struct Walker<'a> {
    a: &'a Analysis,
    def: DefId,
    m: ModId,
    ast: &'a Ast,
    text: &'a str,
    /// The type and const parameters of the heading (§4.5).
    generics: &'a [GenericDef],
    /// The type of the `impl` whose member's body it is, which `Self` names
    /// (§2.2, S-595).
    self_ty: Option<TyId>,
    /// A flow body, whose builtin names are its own (§2.2, §11.4).
    flow: bool,
    out: BodyNames,
    scopes: scope::Scopes,
    choices: Vec<exprs::Choice>,
    /// What stopped the walk at a name.
    failure: Option<Fail>,
    /// The types written in the body, in the order of the walk, with the
    /// locals they name ([`Walker::typed`]).
    type_sites: Vec<Site>,
    /// While the `let`s of a flow body are declared ahead of it, the one
    /// declared; and the first stop among them, where the walk stops when
    /// it reaches its `let` (§18.1: in the order of the text).
    prescan: Option<StmtId>,
    flow_stop: Option<(StmtId, Fail)>,
    /// The types of the `let`s of a flow body, in order, until the walk
    /// reaches each (`lower_types`).
    flow_types: VecDeque<(StmtId, Site)>,
    /// In a constant expression of §4.5 (`Walker::const_expr`).
    in_const: bool,
    /// A name of the constant expression walked is held as an error: the
    /// walk stops after the expression (`Walker::const_expr`).
    const_held: bool,
    /// The expression of the body, under which a candidate finds the place
    /// of an expression (`crate::slot`).
    root: ExprId,
    /// The parameters of the anonymous function whose heading is walked,
    /// which the whole heading sees (§5.1, S-739).
    heading: HashMap<String, onsa_diag::Span>,
    /// The locals a type sees, of the walk of a constant expression of it
    /// (`consts.rs`), by name: found after the bindings of the walk.
    outer: HashMap<String, BindingId>,
    /// The type arguments of the chain resolved, as [`onsa_syntax::ast::Ast::chain`] has
    /// them: a candidate that rewrites its names is none (`kinds.rs`), or
    /// keeps them (`paths.rs::qualified_variant`).
    listed: Vec<(usize, ExprId)>,
    /// The order of the names of a flow body (`flow_order.rs`).
    order: flow_order::Order,
}

impl<'a> Walker<'a> {
    fn new(
        a: &'a Analysis,
        def: DefId,
        ast: &'a Ast,
        text: &'a str,
        (generics, self_ty, root): (&'a [GenericDef], Option<TyId>, ExprId),
    ) -> Walker<'a> {
        Walker {
            a,
            def,
            m: a.def(def).module,
            ast,
            text,
            generics,
            self_ty,
            flow: false,
            out: BodyNames::default(),
            scopes: scope::Scopes::default(),
            choices: Vec::new(),
            failure: None,
            type_sites: Vec::new(),
            prescan: None,
            flow_stop: None,
            flow_types: VecDeque::new(),
            in_const: false,
            const_held: false,
            root,
            heading: HashMap::default(),
            outer: HashMap::default(),
            listed: Vec::new(),
            order: flow_order::Order::default(),
        }
    }

    /// Stop the walk at a name, for `why`.
    fn fail(&mut self, why: Fail) -> Stop {
        self.failure = Some(why);
        Stop
    }

    /// Stop the walk at a name of a pattern, for `why`. In a `let` of a flow
    /// body declared ahead of it, the stop waits for that `let` instead,
    /// after the statements in front of it (§18.1: in the order of the text,
    /// R-289), and the walk goes on declaring the names of the `let`s (the
    /// types stage declares them all before the statements, S-692).
    fn fail_at_let(&mut self, why: Fail) -> W {
        match self.prescan {
            Some(s) => {
                self.flow_stop.get_or_insert((s, why));
                Ok(())
            }
            None => Err(self.fail(why)),
        }
    }

    fn src(&self, span: onsa_diag::Span) -> String {
        span.text_in(self.text).to_string()
    }

    /// A body with the parameters of its heading.
    fn walk_fn(&mut self, params: &[Param], has_self: bool, body: ExprId) -> W {
        self.open_scope();
        let mut index = 0;
        for p in params {
            match &p.name {
                ParamName::SelfParam(span) if has_self => {
                    let name = Ident { name: crate::names::SELF_VALUE.into(), span: *span };
                    self.declare(&name, BindingKind::SelfParam(p.mode), Origin::SelfParam, None)?;
                }
                ParamName::SelfParam(_) => {}
                ParamName::Ident(name) => {
                    self.declare(name, BindingKind::Param(p.mode), Origin::Param(index), None)?;
                    index += 1;
                }
                ParamName::Wild(_) => index += 1,
            }
        }
        self.expr(body)?;
        self.close_scope();
        Ok(())
    }

    /// A flow body (§11.2), in the order the types stage declares: the
    /// inputs, the names of every `let` of the body, then the body. An error
    /// of the pattern of a `let` stops the walk at it, after the errors of
    /// the statements before it ([`Self::fail_at_let`]), and its type is read
    /// there; a type sees every `let` of the body (S-740). A value reads the
    /// `let`s above it (`flow_order.rs`). A form the body cannot contain is
    /// its E0806 (`flow_forms.rs`).
    fn walk_flow(&mut self, inputs: &[FlowInput], body: ExprId) -> W {
        self.flow = true;
        self.open_scope();
        for (k, input) in inputs.iter().enumerate() {
            let name = Ident { name: input.name.clone(), span: input.name_span };
            self.declare(&name, BindingKind::FlowInput, Origin::FlowInput(k as u32), None)?;
        }
        for (_, d) in self.a.def(self.def).input_defaults(self.ast) {
            // SPEC-GAP(S-1645): statements here have no enclosing binding or output.
            let mut todo = vec![d.value];
            while let Some(e) = todo.pop() {
                if matches!(&self.ast.expr(e).kind, ExprKind::Block(b) if !b.stmts.is_empty()) {
                    let diag =
                        onsa_diag::unsupported::Feature::EventDefault.diagnostic(onsa_diag::Stage::Names, d.mark, &[]);
                    return Err(self.fail(Fail::Report(diag)));
                }
                todo.extend(self.ast.work_exprs(e));
            }
            self.expr(d.value)?;
        }
        let ExprKind::Block(b) = &self.ast.expr(body).kind else { return self.expr(body) };
        self.flow_block(body, b)
    }

    fn flow_block(&mut self, body: ExprId, b: &onsa_syntax::ast::Block) -> W {
        let ast = self.ast;
        let (mut typed, mut declared) = (Vec::new(), Ok(()));

        for &s in &b.stmts {
            if let StmtKind::Let { pat, ty, .. } = ast.stmt(s).kind {
                self.prescan = Some(s);
                typed.extend(ty.map(|t| (s, t)));
                declared = self.pattern(pat, BindingKind::FlowLet, Origin::Let(s));
                if declared.is_err() {
                    break;
                }
            }
        }
        // The types see every `let`: the order of §11.2 is of the values.
        for (s, t) in typed.into_iter().rev() {
            let site = self.site(Typed::Type(t, Pos::Bind));
            self.flow_types.push_front((s, site));
        }
        declared?;
        self.prescan = None;
        // Keep the stop local to this block while walking nested blocks.
        let mut stop = self.flow_stop.take();
        self.open_scope();
        for &s in &b.stmts {
            if let Some((_, why)) = stop.take_if(|(at, _)| *at == s) {
                return Err(self.fail(why));
            }
            match &ast.stmt(s).kind {
                StmtKind::Let { pat, default, init, .. } => {
                    if self.flow_types.front().is_some_and(|&(at, _)| at == s) {
                        self.type_sites.extend(self.flow_types.pop_front().map(|(_, t)| t));
                    }
                    if let Some(d) = default {
                        if !matches!(ast.pat(*pat).kind, onsa_syntax::ast::PatKind::Bind(_)) {
                            let note = "bind one name first, as in `let t: (U32, U32) default (0, 0) = …`, then take it apart with `let (x, y) = t`";
                            return Err(self.fail(Fail::Report(misplaced_default(d.mark, note))));
                        }
                        self.expr(d.value)?;
                    }
                    self.expr(*init)?;
                    self.mark_past(s, *init);
                    self.order.defined.insert(s);
                }
                _ if ast.error_stmt(s) => {}
                _ => return Err(self.flow_stmt(s, body, b.tail.is_some())),
            }
        }
        match b.tail {
            Some(t) => self.expr(t)?,
            None if self.a.failed.contains_key(&self.def) => {}
            None => return Err(self.no_output(body)),
        }
        self.close_scope();
        self.close_scope();
        Ok(())
    }
}
