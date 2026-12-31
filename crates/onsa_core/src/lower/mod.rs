//! Lowering (T3-3) and monomorphization (T3-4): from the typed AST of
//! `onsa_sema` to Core. Entry: [`lower`].
//!
//! Roots are every non-generic function, method, `test` and `const` of the
//! user package. Generic functions are instantiated on demand from the
//! `Instance` tables of the bodies that call them, deduplicated by
//! `(def, generic args)` and named `name__F32` / `sum__F32__4`. Types are
//! instantiated the same way (`Ring__F32__4`); `Option[T]` / `Result[T, E]`
//! become ordinary enums (`Option__F32`).
//!
//! Flows are lowered by [`flow`] (T3-5): every flow of the user package is a
//! root, and a flow is also lowered on demand when a body refers to one of
//! its functions (`voice.init`). Its State needs only the plan.
//!
//! Unsupported features (E0200, S-67): lowering reports every one, not only
//! the first of an item. The innermost expression (or `match` arm pattern)
//! that uses one becomes a placeholder, and the item is lowered again
//! ([`Lowerer::lower_item`]). A type lowering does not lower (§18.1) is no
//! placeholder: it stops its unit (a function's instance, a `test`, a
//! constant, a flow) with one E0200 for each unsupported part, at the first
//! binding of it ([`Lowerer::bind_tys`]) or at the first expression of it,
//! and no other E0200 of the unit; a unit that relies on a stopped constant
//! or flow by an expression goes on with that expression a placeholder and
//! no report, and a flow that makes an instance of a stopped flow stops with
//! none. The limits (W8-01 takes them over):
//! - A feature outside an expression and an arm pattern (a `let` pattern) stops its item: the rest of that item
//!   is not reported.
//! - A generic function lowered for several types reports an expression
//!   once: the later instances find it a placeholder already, so another
//!   unsupported feature at the same expression of a later instance is not
//!   reported.

mod body;
mod build;
mod derived;
mod drop;
mod drops;
mod eq;
mod fixed_str;
pub mod flow;
pub mod fold;
mod homes;
mod limits;
pub mod moves;
mod old_reads;
mod ord;
pub(crate) mod result;
mod roots;
pub use roots::{Fragment, RootOutcome, lower_roots};
mod storage;
mod types;
pub use types::type_layouts;
mod wrap;

use std::collections::{HashMap, HashSet};

use onsa_diag::unsupported::Feature;
use onsa_diag::{Diagnostic, Span};
use onsa_sema::def::{DefKind, DerivedFn};
use onsa_sema::ty::{BuiltinTy, ConstArg, Measure, Ty as STy, TyId};
use onsa_sema::{Analysis, DefId, FlowId, ModId, Package};
use onsa_syntax::ast::{ExprId, PatId};

use crate::ir::*;
use crate::names::GEN;
use crate::prim::Prim;
use crate::verify::Form;

/// A generic argument after monomorphization.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum GenericArg {
    Ty(CTy),
    Const(u32),
}

/// Why lowering of an item stopped.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FailKind {
    /// The program uses a feature this version does not lower (E0200, Q-09).
    Unsupported,
    /// A type of a feature this version does not lower (E0200), with its
    /// report ([`types::BadTy::fail`]): no placeholder, it stops the unit.
    UnsupportedType(types::BadTy),
    /// The unit relies on one a type stopped, which reported it ([`stopped`]).
    Stopped,
    /// Lowering reached a state it cannot be in: an internal error (S-67),
    /// never a diagnostic.
    Internal,
    /// An instance over a limit (§4.4 E0422, §4.5 E0423): lowering stops, and
    /// this is the one diagnostic (§18.1).
    Limit,
    /// A field of a type met an instance not made yet (`types`): inside the
    /// maker of the types only, and an internal error out of it.
    Pending,
    /// An initializer needs a constant on top of the stack of `const_id`.
    ConstPending,
    /// A literal needs an enclosing function even without any locals.
    InitFn,
}

/// Where an unsupported feature was found: an expression, or the pattern
/// of a `match` arm.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Hole {
    Expr(ModId, ExprId),
    Pat(ModId, PatId),
}

pub(crate) struct Fail {
    pub kind: FailKind,
    pub span: Span,
    pub msg: String,
    /// The innermost expression whose lowering failed (unsupported features
    /// only): the next attempt lowers it as a placeholder and goes on.
    pub hole: Option<Hole>,
    /// The E0200 of an unsupported feature, made by the list of what this
    /// version does not support (`onsa_diag::unsupported`, S-224).
    pub report: Option<Box<Diagnostic>>,
}

pub(crate) type R<T> = Result<T, Fail>;

/// The unsupported feature of the E0200 `d`.
pub(crate) fn gated(d: Diagnostic) -> Fail {
    Fail { kind: FailKind::Unsupported, span: d.span, msg: d.message.clone(), hole: None, report: Some(Box::new(d)) }
}

/// The unit at `span` relies on a stopped unit. Only the original failure carries a report.
pub(crate) fn stopped(span: Span) -> Fail {
    Fail { kind: FailKind::Stopped, ..internal(span, "a unit stopped by a type, out of lowering") }
}

/// Why [`lower`] produced no Core.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LowerFailure {
    /// The diagnostics of lowering, in the order found: every unsupported
    /// feature the program uses (E0200), and every recursion of the `rt`
    /// functions that the instances close (E0903, `rt_cycles`); or the one
    /// limit passed (`limits`), alone. The driver removes the duplicates
    /// and orders them (S-67).
    Diagnostics(Vec<Diagnostic>),
    /// An internal error (S-67): the command stops. `span` is the source
    /// lowering was at.
    Internal { span: Span, message: String },
    /// An internal error of the normalization of the order (W8-03 C3,
    /// `order::Halt`), of an origin of its own.
    Order { span: Span, message: String },
    /// The verifier rejected the Core lowering made (R-82): an internal
    /// error, with the item's Core (`dump_item`) for the bug report.
    Verify { error: crate::VerifyError, item_core: String },
}

/// Whether `outer` holds `inner` (the same file).
fn contains(outer: Span, inner: Span) -> bool {
    outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
}

/// Attach the hole `h` to an unsupported feature, or a use of a stopped
/// constant or flow, that has none yet (the innermost expression or pattern
/// whose lowering failed).
pub(crate) fn at_hole(mut f: Fail, h: Hole) -> Fail {
    if matches!(f.kind, FailKind::Unsupported | FailKind::Stopped) && f.hole.is_none() {
        f.hole = Some(h);
    }
    f
}

/// A constant (of `const_ids`) or a flow (of `flow_fns`) a type stopped.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Stop {
    Const(DefId, Vec<GenericArg>),
    Flow(DefId),
}

/// A constant waiting for its dependencies, with the caller at the read
/// (for instance diagnostics) and its own initializer.
struct ConstFill {
    def: DefId,
    args: Vec<GenericArg>,
    span: Span,
    caller: Option<FnId>,
    init: Option<FnId>,
}

pub(crate) struct Lowerer<'a> {
    const_fills: Vec<ConstFill>,
    /// Definitions on the stack.
    active_consts: HashSet<DefId>,
    pub pkg: &'a Package,
    pub a: &'a Analysis,
    entry: Option<DefId>,
    held: Option<&'a onsa_sema::Held>,
    blocked: Vec<DefId>,
    pub m: Module,
    fn_ids: HashMap<(DefId, Vec<GenericArg>), FnId>,
    /// The function of each anonymous function, by the function it is in
    /// and its literal (decided 1): one of each instance.
    closures: HashMap<(FnId, ExprId), FnId>,
    /// The anonymous functions the attempt of the item being lowered has
    /// reached, to lower after its body ([`Self::lower_closures`]).
    closure_work: Vec<(body::Literal, FnId)>,
    worklist: Vec<(DefId, Vec<GenericArg>, FnId)>,
    type_ids: HashMap<(DefId, Vec<GenericArg>), TypeId>,
    /// The reverse of `type_ids`, including the declared State of a flow.
    type_defs: HashMap<TypeId, (DefId, Vec<GenericArg>)>,
    const_ids: HashMap<(DefId, Vec<GenericArg>), ConstId>,
    /// The measure (§4.4) of each instance of a type with arguments.
    type_measures: HashMap<TypeId, Measure>,
    /// The measure of each type of `m.tys`, by id, filled up to the one read
    /// ([`Lowerer::measure`]).
    measures: Vec<Measure>,
    /// The instances §4.5 counts so far, and [`LowerOptions::instance_limit`].
    instances: u32,
    instance_limit: Option<u32>,
    /// Of each function of `fn_ids`, the call that made it and the function
    /// that call is in: the path of an E0422.
    made_by: HashMap<FnId, (Span, Option<FnId>)>,
    /// The function of the worklist being lowered.
    lowering: Option<FnId>,
    /// First type not yet checked for an opaque flow State.
    states_checked_to: usize,
    /// The instances of types being filled, the innermost last (`types`).
    fills: Vec<types::Fill>,
    /// The instances of types lowering does not lower (`types`).
    bad_types: HashMap<TypeId, types::BadTy>,
    /// The constants and flows a type stopped, reported once (S-67).
    stopped: HashSet<Stop>,
    /// The functions that compare the values of a type (`eq`, `ord`).
    cmp_fns: eq::CmpFns,
    /// The functions that wrap a function value of another Core signature.
    wrappers: HashMap<wrap::Wrapped, FnId>,
    messages: HashMap<String, MsgId>,
    /// Completed clock entries and projections of lets and arm bindings,
    /// shared by every phase and retained across S-67 retries.
    /// Index zero is the expression, i > 0 the path past the first i arms
    /// of a match, or 1 the constant (k, f) of a variable delay.
    clock_consts: HashMap<(DefId, ExprId, usize), ConstId>,
    clock_locals: HashMap<(DefId, u32), Expr>,
    /// Initializer function ids, including an unfinished attempt.
    clock_inits: HashMap<(DefId, ExprId, usize), FnId>,
    /// The constant of each fold of whether a branch is never taken
    /// (`FlowInfo::folds`, §11.5), by its root.
    never_consts: HashMap<(DefId, u32), ConstId>,
    /// A leaf may also be the root of a fold, whose unknown result becomes false.
    never_leaves: HashMap<(DefId, u32), ConstId>,
    special_states: HashMap<FlowId, TypeId>,
    /// Fields of each State until its flow takes them into FlowMeta.
    flow_states: HashMap<FlowId, flow::States>,
    probe_flows: HashSet<FlowId>,
    probes: HashMap<TypeId, flow::Probes>,
    pub(crate) flow_fns: HashMap<FlowId, flow::FlowFns>,
    pub(crate) flows_in_progress: HashSet<FlowId>,
    /// Of the flows being lowered, the innermost last ([`flow::HoistUses`]).
    pub(crate) hoist_uses: Vec<flow::HoistUses>,
    /// Expressions and arm patterns that use an unsupported feature:
    /// lowered as placeholders, so that lowering goes on to the next one (S-67).
    pub(crate) holes: HashSet<Hole>,
    /// The E0200s of the forms the attempts of the item being lowered found:
    /// reported when it ends, unless a type stops the unit they are in.
    attempts: Vec<Diagnostic>,
    /// The attempts of one item: one more than the holes there can be (every
    /// expression and pattern of every module), so it is never reached while
    /// each attempt finds a new hole.
    max_attempts: usize,
    /// E0200 for every unsupported feature found (S-67).
    unsupported: Vec<Diagnostic>,
}

/// Bind only the transcendental primitives the interpreter can reach.
#[derive(Debug, Clone, Copy)]
pub enum SoftFor {
    None,
    InterpRoots(crate::InterpRoots),
}

/// Options of a lowering.
#[derive(Debug, Clone)]
pub struct LowerOptions {
    /// The instances a package may have: [`limits::INSTANCE_LIMIT`]. No key
    /// of the manifest sets it: the tests of Core count with a small one.
    pub instance_limit: u32,
    /// Export this one flow in place of the package's declared exports.
    pub entry: Option<DefId>,
    /// Retain the named signals of the selected flows and their parts for audition (D-18).
    pub probes: bool,
    /// Bind the transcendental primitives used by this package (§13.4).
    pub soft: SoftFor,
    /// Leave out the stage [`crate::order`]: the Core the test of the
    /// normalization runs to compare with the normal one (W8-03), verified
    /// as lowered. No command sets it.
    #[doc(hidden)]
    pub skip_normalize: bool,
}

fn entries<'a>(a: &'a Analysis, entry: &'a Option<DefId>) -> &'a [DefId] {
    if entry.is_some() { entry.as_slice() } else { &a.exports }
}

// Use plan identities, including specializations and instances inside par.
fn probe_flows(a: &Analysis, roots: &[DefId]) -> HashSet<FlowId> {
    let mut todo: Vec<_> = roots.iter().copied().map(FlowId::decl).collect();
    let mut seen = HashSet::new();
    while let Some(id) = todo.pop() {
        if seen.insert(id)
            && let Some(plan) = a.plan(id)
        {
            for n in &plan.nodes {
                if let onsa_sema::PlanKind::Instance { callee, .. } = n.kind {
                    todo.push(callee);
                }
            }
        }
    }
    seen
}

impl Default for LowerOptions {
    fn default() -> Self {
        let instance_limit = limits::INSTANCE_LIMIT;
        LowerOptions { instance_limit, entry: None, probes: false, soft: SoftFor::None, skip_normalize: false }
    }
}

/// Lower the user package (and what it reaches in `std`) to Core.
pub fn lower(pkg: &Package, a: &Analysis) -> Result<Module, LowerFailure> {
    lower_with(pkg, a, &LowerOptions::default())
}

/// [`lower`] with options.
///
/// Lowering does not stop at the first unsupported feature of an item
/// (S-67): the innermost expression that uses it becomes a placeholder and
/// the item is lowered again (see the module's documentation). The Core is
/// then dropped, so no placeholder leaves this function. The first internal
/// failure stops lowering, and so does a Core too deep (V-22), before the
/// passes that recurse. A Core that comes out is verified ([`verified`]).
pub fn lower_with(pkg: &Package, a: &Analysis, opts: &LowerOptions) -> Result<Module, LowerFailure> {
    lower_selected(pkg, a, opts, None, None)
}

/// Lower the roots independent of failed units (§18.1). Only for compile-time
/// evaluation, the driver can collect lowering diagnostics in `saved` and
/// use the verified remainder to diagnose independent constants. A module
/// with diagnostics must never go to a backend.
pub fn lower_selected(
    pkg: &Package,
    a: &Analysis,
    opts: &LowerOptions,
    held: Option<&onsa_sema::Held>,
    saved: Option<&mut Vec<Diagnostic>>,
) -> Result<Module, LowerFailure> {
    let flat = onsa_sema::flatten(pkg);
    // Counted with the AST, so that no AST of std is read back for it.
    let places = flat.iter().flat_map(|p| &p.modules).map(|m| m.parsed.places()).sum();
    // Non-generic items of the user package, in definition order.
    let mut ready = Vec::new();
    for (id, def) in a.own_defs() {
        if held.is_some_and(|h| h.defs.contains(&id)) {
            continue;
        }
        let root = match &def.kind {
            DefKind::Fn(f) if f.body.is_some() && def.generics().is_empty() => Root::Function,
            DefKind::Test { .. } => Root::Function,
            DefKind::Flow(_) => Root::Flow,
            DefKind::Const(c)
                if c.value.is_some()
                    && (c.of_attr.is_none() || c.is_attr_number())
                    && def.owner.is_none_or(|o| a.def(o).generics().is_empty()) =>
            {
                Root::Constant
            }
            _ => continue,
        };
        ready.push((id, root));
    }
    let (mut lw, _) = roots::isolate(&mut ready, |batch| {
        Ok(Lowerer::new(pkg, a, opts, places).lower_batch(batch, held)?.map(|lw| {
            let independent = lw.independent();
            (lw, independent)
        }))
    })?;
    // A literal shares its enclosing declaration. Only the instance table
    // identifies the exported function itself.
    let entries = entries(a, &opts.entry);
    if !entries.is_empty() {
        let flows: HashMap<_, _> = lw.m.flows.iter().enumerate().map(|(i, fl)| (fl.fns.flow, i)).collect();
        for &d in entries {
            let at = a.def(d).name_span;
            if let Some(&i) = flows.get(&FlowId::decl(d)) {
                lw.m.exports.flows.push((d, i));
            } else if let Some(&f) = lw.fn_ids.get(&(d, Vec::new())) {
                lw.m.exports.fns.push((d, f, at));
            } else if held.is_none() && lw.unsupported.is_empty() {
                onsa_diag::internal::bug(Some(at), "export missing from lowered module");
            }
        }
    }
    // With only one root, a failure leaves nothing independent to evaluate.
    let recover = saved.filter(|_| ready.len() > 1 && !lw.m.consts.is_empty());
    let mut m = match (complete(lw, opts, &flat), recover) {
        (Err(LowerFailure::Diagnostics(ds)), Some(saved)) => {
            let m = roots::for_evaluation(pkg, a, opts, &flat, places, held, ready)?;
            if m.consts.is_empty() {
                return Err(LowerFailure::Diagnostics(ds));
            }
            *saved = ds;
            Ok(m)
        }
        (result, _) => result,
    }?;
    crate::params::prepare(&mut m, a, opts.entry);
    Ok(m)
}

#[derive(Clone, Copy)]
enum Root {
    Function,
    Flow,
    Constant,
}

/// The common path of a fragment and the whole package.
fn complete(lw: Lowerer, opts: &LowerOptions, flat: &[&Package]) -> Result<Module, LowerFailure> {
    finish(diagnose(lw, opts, flat)?, opts)
}

/// Stop before the passes of `finish` when probing a single root.
fn diagnose(mut lw: Lowerer, opts: &LowerOptions, flat: &[&Package]) -> Result<Module, LowerFailure> {
    let a = lw.a;
    // V-22 before any recursive walk, including reachability.
    let mut deep = crate::verify::depth::module(&lw.m);
    if deep.is_ok() {
        lw.m.graph = crate::ItemGraph::of(&lw.m);
    }
    if let SoftFor::InterpRoots(entries) = opts.soft
        && deep.is_ok()
    {
        let mut roots = Vec::new();
        for &(ref prim, span) in entries.uses(&lw.m) {
            if let Prim::Math(f, k) = *prim
                && !f.is_exact()
                && !roots.iter().any(|&(g, t, _)| (g, t) == (f, k))
            {
                roots.push((f, k, span));
            }
        }
        // Append only after all user instances: their ids and the count of
        // §4.5 are independent of the interpreter's implementation.
        lw.instance_limit = None;
        for (f, k, span) in roots {
            lw.lower_item(span, |lw| {
                let Some(def) = f.soft_def(a, k) else {
                    return Err(internal(span, format!("no soft implementation of {f:?} for {k:?}")));
                };
                let id = lw.fn_id(def, Vec::new(), a.def(def).span)?;
                lw.m.soft.insert((f, k), id);
                Ok(())
            })?;
        }
        if !lw.m.soft.is_empty() {
            lw.lower_worklist()?;
            deep = crate::verify::depth::module(&lw.m);
            if deep.is_ok() {
                let mut graph = std::mem::take(&mut lw.m.graph);
                graph.extend(&lw.m);
                lw.m.graph = graph;
            }
        }
    }
    let mut diagnostics = std::mem::take(&mut lw.unsupported);
    // V-22 before the walks, which recurse: of a Core too deep, the E0200s
    // if any (a Core with placeholders is dropped anyway).
    if deep.is_ok() {
        // A placeholder is no call: what an E0200 hides is no edge of a cycle (S-911).
        diagnostics.extend(crate::rt_cycles::rt_cycles(&lw.m, a, flat));
    }
    if !diagnostics.is_empty() {
        return Err(LowerFailure::Diagnostics(diagnostics));
    }
    deep.map_err(|e| verify_failure(&lw.m, e))?;
    // A field default or associated constant of a generic owner has a
    // value per instance, never a single value for the interface (S-920).
    lw.m.const_ids =
        lw.const_ids.into_iter().filter_map(|((d, args), id)| args.is_empty().then_some((d, id))).collect();
    for (id, (d, args)) in lw.type_defs {
        lw.m.type_decls.insert(id, d);
        if !args.is_empty() {
            lw.m.type_args.insert(id, args);
        }
    }
    Ok(lw.m)
}

/// The passes after the items are lowered, in their one order, and the
/// verifier last: it reads what they make (`hoisted`, V-18; `moves`, V-20).
pub(crate) fn finish(mut module: Module, opts: &LowerOptions) -> Result<Module, LowerFailure> {
    // No type is made after lowering: what reads the module reads the facts.
    module.fill_all_facts();
    // The comparisons the types decide and the assignments of a place to
    // itself (S-288), before the copies are counted.
    fold::fold_module(&mut module);
    // The values an `sret` function returns made the local of its result
    // (M11-02 U3c), before the stages that read its writes.
    if !opts.skip_normalize {
        result::close(&mut module);
    }
    // The indexes proved in range, on the Core folded (§9.2); its own phase.
    let mut fixed = {
        let _bounds = onsa_diag::timing::phase(onsa_diag::timing::Phase::Bounds);
        crate::bounds::module(&mut module)
    };
    // The normal form of the order, before `hoisted` sees the locals it adds.
    if !opts.skip_normalize {
        let _normalize = onsa_diag::timing::phase(onsa_diag::timing::Phase::Normalize);
        module.writes = crate::writes::module(&module);
        for i in 0..module.fns.len() {
            let alias = crate::alias::table(&module.fns[i], &module.tys);
            if let Some(mut body) = module.fns[i].body.take() {
                let fixed = std::mem::take(&mut fixed[i]);
                let locals = crate::order::normalize(&module, &module.fns[i], (alias, fixed), &mut body)
                    .map_err(|h| LowerFailure::Order { span: h.at, message: h.to_string() })?;
                module.fns[i].body = Some(body);
                module.fns[i].locals.extend(locals);
            }
        }
        // What the normalization makes of a block folds too (R-540).
        fold::fold_normal(&mut module);
        module.form = Form::Normal;
        // Again on the normal form, which knows the facts of the conditions
        // (`bounds::Tables`; W8-20): the locals it fixed are not read again.
        mark_bounds(&mut module);
    }
    // After the fold, which may drop a loop that never runs with its `let`s;
    // the local of the result is stored by the caller, none of `hoisted`.
    result::place(&mut module);
    let init = module.init_fns();
    after_bounds(module, &init)
}

fn mark_bounds(module: &mut Module) {
    let _bounds = onsa_diag::timing::phase(onsa_diag::timing::Phase::Bounds);
    crate::bounds::module(module);
}

/// Evaluated aggregates may be deeper than their initializers (V-22).
/// Resolve conditional clock reads before comparing intervals. Either
/// change can affect storage and moves. Result placement is already decided.
pub fn after_evaluation(
    mut module: Module,
    before: &[Option<crate::bounds::Val>],
    init: &HashSet<FnId>,
) -> Result<Module, LowerFailure> {
    crate::verify::depth::module(&module).map_err(|e| verify_failure(&module, e))?;
    if flow::constants::resolve(&mut module) || before != crate::bounds::const_intervals(&module) {
        mark_bounds(&mut module);
    } else if !module.pending_save {
        // Even with unchanged bounds, constants now supply callees and loop counts.
        (module.moves, module.move_calls) = moves::collect_except(&module, init);
        return Ok(module);
    }
    after_bounds(module, init)
}

fn after_bounds(mut module: Module, init: &HashSet<FnId>) -> Result<Module, LowerFailure> {
    storage_and_moves(&mut module, init);
    verified(module)
}

pub(crate) fn storage_and_moves(module: &mut Module, init: &HashSet<FnId>) {
    let (mut tables, mut pending_save) = (None, false);
    module.copy_why.clear();
    if module.form == Form::Normal {
        for f in &mut module.fns {
            f.homes.clear();
            f.reuse = None;
        }
        // Callees first: one being walked has no `reuse` yet (V-40).
        let calls = |f: &FnDef| {
            let mut out = vec![];
            if let Some(b) = &f.body {
                crate::walk::walk_block(b, &mut |e| {
                    if let ExprKind::Call { callee: Callee::Fn(g), .. } = &e.kind {
                        out.push(g.0 as usize);
                    }
                });
            }
            out
        };
        for i in crate::writes::order_by(module, calls) {
            // Prefer a dead copy to a conditional one, before callers
            // choose their homes. Prove again with the final homes below.
            // A trial of its own old reads first, kept where it then takes `reuse`.
            let g = old_reads::callee(module, i, &mut tables);
            let f = g.as_ref().unwrap_or(&module.fns[i]);
            let (mut why, span) = (None, f.span);
            if let Some(b) = homes::reuse(module, f, &mut why)
                && !crate::bounds::collect_no_fill(module, f, &mut tables).contains(&f.result_local().unwrap())
            {
                if let Some(g) = g {
                    module.fns[i] = g;
                }
                module.fns[i].reuse = Some(b);
            } else if let Some((b, why)) = why {
                // Of `reuse` refused, by the span of the function (`lower::moves`).
                module.copy_why.insert((FnId(i as u32), span, b), why);
            }
        }
        pending_save = old_reads::module(module, &mut tables);
    }
    for i in 0..module.fns.len() {
        module.fns[i].hoisted = storage::hoisted(module, &module.fns[i]);
        if module.form == Form::Normal {
            let (homes, why) = homes::collect(module, &module.fns[i]);
            module.fns[i].homes = homes;
            for (span, l, why) in why {
                module.copy_why.entry((FnId(i as u32), span, l)).or_insert(why);
            }
            module.fns[i].no_fill = crate::bounds::collect_no_fill(module, &module.fns[i], &mut tables);
        }
    }
    module.pending_save = pending_save;
    (module.moves, module.move_calls) = moves::collect_except(module, init);
}

/// The stage verifies its own output in its form (`Module::form`, R-82), so
/// no caller of [`lower`] gets a Core the verifier has not seen, in release
/// builds too. Its own phase, not counted in the lowering's.
pub(crate) fn verified(module: Module) -> Result<Module, LowerFailure> {
    let _verify = onsa_diag::timing::phase(onsa_diag::timing::Phase::Verify);
    let verified = crate::verify::with_item(&module);
    verified.map(|()| module).map_err(|(error, item_core)| LowerFailure::Verify { error, item_core })
}

/// The failure `e` of the verifier on `m`, with the Core of its item (R-82).
fn verify_failure(m: &Module, e: crate::VerifyError) -> LowerFailure {
    let (error, item_core) = crate::verify::failure(m, e);
    LowerFailure::Verify { error, item_core }
}

impl<'a> Lowerer<'a> {
    /// A lowering of `pkg` of the analysis `a` with nothing lowered yet, of
    /// `places` expressions and patterns in all its modules ([`lower_with`]).
    fn new(pkg: &'a Package, a: &'a Analysis, opts: &LowerOptions, places: usize) -> Lowerer<'a> {
        Lowerer {
            pkg,
            a,
            m: Module::default(),
            held: None,
            blocked: Vec::new(),
            fn_ids: HashMap::new(),
            closures: HashMap::new(),
            closure_work: Vec::new(),
            worklist: Vec::new(),
            type_ids: HashMap::new(),
            type_defs: HashMap::new(),
            const_ids: HashMap::new(),
            const_fills: Vec::new(),
            active_consts: HashSet::new(),
            type_measures: HashMap::new(),
            measures: Vec::new(),
            instances: a.flows.instance_count(),
            instance_limit: Some(opts.instance_limit),
            entry: opts.entry,
            probe_flows: if opts.probes { probe_flows(a, entries(a, &opts.entry)) } else { HashSet::new() },
            probes: HashMap::new(),
            made_by: HashMap::new(),
            lowering: None,
            states_checked_to: 0,
            fills: Vec::new(),
            bad_types: HashMap::new(),
            stopped: HashSet::new(),
            cmp_fns: eq::CmpFns::default(),
            wrappers: HashMap::new(),
            messages: HashMap::new(),
            clock_consts: HashMap::new(),
            clock_locals: HashMap::new(),
            clock_inits: HashMap::new(),
            never_consts: HashMap::new(),
            never_leaves: HashMap::new(),
            special_states: HashMap::new(),
            flow_states: HashMap::new(),
            flow_fns: HashMap::new(),
            flows_in_progress: HashSet::new(),
            hoist_uses: Vec::new(),
            holes: HashSet::new(),
            attempts: Vec::new(),
            max_attempts: places + 1,
            unsupported: Vec::new(),
        }
    }

    fn lower_worklist(&mut self) -> Result<(), LowerFailure> {
        while let Some((def, args, fid)) = self.worklist.pop() {
            let span = self.a.def(def).span;
            self.lowering = Some(fid);
            self.lower_item(span, |lw| lw.lower_fn(def, &args, fid))?;
        }
        self.lowering = None;
        Ok(())
    }

    /// Lower one item (a function, a flow, a `const`) by `attempt`, again
    /// after each unsupported feature found in an expression or an arm
    /// pattern (S-67). `Err` is an internal error, which stops lowering.
    ///
    /// A unit that a type stops reports that E0200 alone (§18.1): the E0200s
    /// its attempts found in it are dropped ([`Self::stop`]). An internal
    /// failure is an internal error, whatever placeholders the attempt has.
    fn lower_item(&mut self, span: Span, mut attempt: impl FnMut(&mut Self) -> R<()>) -> Result<(), LowerFailure> {
        // A panic names this item (S-67).
        let _scope = onsa_diag::internal::item_scope(span);
        for left in (0..self.max_attempts).rev() {
            let Err(fail) = attempt(self) else { break };
            match fail.kind {
                FailKind::Internal | FailKind::Pending | FailKind::ConstPending | FailKind::InitFn => {
                    return Err(LowerFailure::Internal { span: fail.span, message: fail.msg });
                }
                FailKind::Limit => {
                    let Some(d) = fail.report else {
                        return Err(LowerFailure::Internal { span: fail.span, message: fail.msg });
                    };
                    return Err(LowerFailure::Diagnostics(vec![*d]));
                }
                // No hole: it stopped itself, or by a constant or flow it relied
                // on not in an expression.
                FailKind::UnsupportedType(_) | FailKind::Stopped if fail.hole.is_none() => {
                    self.stop(fail, span);
                    break;
                }
                FailKind::Unsupported | FailKind::UnsupportedType(_) | FailKind::Stopped => {
                    match fail.report {
                        Some(d) => self.attempts.push(*d),
                        None if fail.kind == FailKind::Stopped => {}
                        None => {
                            return Err(LowerFailure::Internal {
                                span: fail.span,
                                message: format!("an unsupported feature without its diagnostic: {}", fail.msg),
                            });
                        }
                    }
                    match fail.hole {
                        Some(h) if self.holes.insert(h) => {}
                        _ => break,
                    }
                }
            }
            // A safety bound, not reached while every attempt finds a new hole.
            if left == 0
                && let Some(last) = self.attempts.last_mut()
            {
                let note = "this item may use more unsupported features that were not reported";
                last.notes.push(onsa_diag::Note::at(last.span, note));
            }
        }
        self.unsupported.append(&mut self.attempts);
        Ok(())
    }

    /// A unit declared at `within` that a type stops (S-67): the E0200s its
    /// attempts found in it are dropped (of a constant or a flow, from the
    /// attempts of the item that lowers it), then the E0200 of that type, if
    /// `f` is one (a unit it relied on reported its own), and the
    /// [`FailKind::Stopped`]. Its placeholders stay: no unit lowers it again
    /// (`fn_ids`, `stopped`), and its other instances stop at the same type,
    /// as a type that differs among them stops the unit that makes them.
    fn stop(&mut self, f: Fail, within: Span) -> Fail {
        self.attempts.retain(|d| !contains(within, d.span));
        if let Some(d) = f.report {
            self.unsupported.push(*d);
        }
        stopped(f.span)
    }

    /// `f` of the unit `key` declared at `within`: a type that stops it
    /// ([`Self::stop`]) is recorded, so that a later use finds it stopped and
    /// reports nothing.
    fn stop_unit(&mut self, key: Stop, within: Span, f: Fail) -> Fail {
        if f.hole.is_some() || !matches!(f.kind, FailKind::UnsupportedType(_) | FailKind::Stopped) {
            return f;
        }
        self.stopped.insert(key);
        self.stop(f, within)
    }

    pub(crate) fn msg(&mut self, text: &str) -> MsgId {
        if let Some(&id) = self.messages.get(text) {
            return id;
        }
        let id = MsgId(self.m.messages.len() as u32);
        self.m.messages.push(text.to_string());
        self.messages.insert(text.to_string(), id);
        id
    }

    /// The def is of a dependency, not of the user's package: its qualified
    /// name starts with its package's name. A place; the privileges of std
    /// read the role (`Modules::is_std`).
    fn is_dep_def(&self, id: DefId) -> bool {
        !self.a.modules.is_own(self.a.def(id).module)
    }

    fn is_field_default(&self, id: DefId) -> bool {
        let def = self.a.def(id);
        matches!(&def.kind, DefKind::Const(c) if c.of_attr.is_none())
            && def.owner.is_some_and(|o| matches!(self.a.def(o).kind, DefKind::Struct(_)))
    }

    /// `dsp.voice.wrap01`, `std.math.exp`, `methods.Point.new`, `voice.voice.init`.
    pub(crate) fn qual_name(&self, id: DefId) -> String {
        let def = self.a.def(id);
        let mut parts = Vec::new();
        let info = self.a.modules.get(def.module);
        if self.is_dep_def(id) {
            parts.push(self.a.modules.names[info.pkg].clone());
        }
        if !info.path.is_empty() {
            parts.push(info.path.clone());
        }
        parts.extend(def.owner.map(|o| self.a.owner_name(o)));
        match &def.kind {
            // `test dsp.voice "decays"`: the full name text (§11.8) after
            // `test `, so that the tests of two modules, and a test and a
            // function `test.decays`, never share a name (W2-10/b). The name
            // decides nothing: `onsa test` runs the functions with a mark.
            DefKind::Test { name, .. } => {
                let module = info.path.clone();
                format!("test {}", TestMark { module, name: name.clone() }.full_name())
            }
            _ => {
                parts.push(def.name.clone());
                // A default has the name of its field, which a member of the
                // type may have too (`Voice.count`, `fn count(self)`).
                if self.is_field_default(id) {
                    parts.push(DerivedFn::Default.name().to_string());
                }
                parts.join(".")
            }
        }
    }

    /// The code of `t` in a name ([`crate::mangle`]).
    pub(crate) fn mangle(&self, t: CTy) -> String {
        crate::mangle(&self.m, t)
    }

    /// The name of the instance of `d` at `args`: its name, then each
    /// argument after [`crate::names::GEN`] (`std.core.Option__U8`).
    pub(crate) fn instance_name(&self, d: DefId, args: &[GenericArg]) -> String {
        let mut name = self.qual_name(d);
        for a in args {
            let code = match a {
                GenericArg::Ty(t) => self.mangle(*t),
                GenericArg::Const(n) => n.to_string(),
            };
            name.push_str(&format!("{GEN}{code}"));
        }
        name
    }

    // ------------------------------------------------------------ types

    /// Convert a sema type under the generic arguments of the enclosing instance.
    pub(crate) fn core_ty(&mut self, t: TyId, args: &[GenericArg], span: Span) -> R<CTy> {
        self.measured_ty(t, args, span).map(|(ty, _)| ty)
    }

    /// [`Self::core_ty`] and the measure of the type, judged at each part
    /// of a form (`limits`), so that a wide form stops at the limit.
    fn measured_ty(&mut self, t: TyId, args: &[GenericArg], span: Span) -> R<(CTy, Measure)> {
        let a = self.a;
        // A form is made with its parts `()`, then each converted in its
        // place. A scalar is a leaf, at its fixed id.
        let fn_parts: Vec<TyId>;
        let (mut ty, parts): (TyKind, &[TyId]) = match a.types.get(t) {
            STy::Int(k) => return Ok((Types::int(*k), Measure::LEAF)),
            STy::Float(k) => return Ok((Types::float(*k), Measure::LEAF)),
            STy::Bool => return Ok((Types::BOOL, Measure::LEAF)),
            STy::Char => return Ok((Types::CHAR, Measure::LEAF)),
            STy::Unit => (TyKind::Unit, &[]),
            STy::Array(e, len) => {
                let n = self.const_value(*len, args, span)?;
                (TyKind::Array(Types::UNIT, n), std::slice::from_ref(e))
            }
            STy::Tuple(ts) => (TyKind::Tuple(vec![Types::UNIT; ts.len()].into()), ts),
            STy::Named(d, targs) => {
                let def = a.def(*d);
                let is_struct = match &def.kind {
                    DefKind::Alias(inner) => return self.measured_ty(*inner, args, span),
                    DefKind::Struct(_) => true,
                    DefKind::Enum(_) => false,
                    _ => return Err(internal(span, "type refers to a non-type def")),
                };
                let gargs = self.generic_args(targs, args, span)?;
                let id = self.named_ty(*d, gargs, span)?;
                let ty = self.ty(if is_struct { TyKind::Struct(id) } else { TyKind::Enum(id) });
                return Ok((ty, self.type_measure(id)));
            }
            STy::Builtin(b, targs) => match b {
                BuiltinTy::Span => (TyKind::Span(Types::UNIT), &targs[..1]),
                BuiltinTy::Buf => (TyKind::Buf(Types::UNIT), &targs[..1]),
                BuiltinTy::Ptr => return Err(self.bad_type(span, Feature::Ptr, None)),
                BuiltinTy::Str | BuiltinTy::Bytes | BuiltinTy::Array | BuiltinTy::Map | BuiltinTy::Set => {
                    return Err(self.bad_type(span, Feature::SharedTypes, Some(b.name())));
                }
            },
            // A `fn!` (one that may capture) is a closure, a `fn` a pointer
            // (§5.3): the one place of the two (decided 1).
            STy::Fn(f) => {
                fn_parts = f.params.iter().map(|&(_, t)| t).chain([f.ret]).collect();
                let params = f.params.iter().map(|(mode, _)| (core_mode(*mode), Types::UNIT)).collect();
                let sig = Box::new(FnSig { params, ret: Types::UNIT });
                (if f.may_capture { TyKind::Closure(sig) } else { TyKind::FnPtr(sig) }, &fn_parts)
            }
            STy::Param(i) => match args.get(*i as usize) {
                Some(&GenericArg::Ty(t)) => return Ok((t, self.measure(t))),
                _ => return Err(internal(span, "unbound type parameter")),
            },
            STy::Poly(_) | STy::Over(_) | STy::ConstVal(_) => {
                return Err(internal(span, "const argument in type position"));
            }
            STy::Var(_) | STy::Error => return Err(internal(span, "unresolved type")),
        };
        let mut m = limits::shape(&ty).map_or(Measure::LEAF, limits::form);
        if parts.is_empty() {
            return Ok((self.ty(ty), m));
        }
        for (i, &t) in parts.iter().enumerate() {
            let (part, own) = self.measured_ty(t, args, span)?;
            m = self.within(m.with(own), span)?;
            *limits::part_mut(&mut ty, i).ok_or_else(|| internal(span, "a part of no form"))? = part;
        }
        Ok((self.ty(ty), m))
    }

    /// The id of the type `k` (the one intern of lowering).
    pub(crate) fn ty(&mut self, k: TyKind) -> CTy {
        self.m.tys.intern(k)
    }

    pub(crate) fn generic_args(&mut self, targs: &[TyId], args: &[GenericArg], span: Span) -> R<Vec<GenericArg>> {
        let mut out = Vec::new();
        for &t in targs {
            match self.a.types.const_arg(t) {
                Some(ConstArg::Param(i)) if matches!(args.get(i as usize), Some(GenericArg::Ty(_))) => {
                    out.push(args[i as usize].clone())
                }
                Some(ConstArg::Value(_) | ConstArg::Param(_) | ConstArg::Poly(_) | ConstArg::Over(_)) => {
                    out.push(GenericArg::Const(self.const_value(t, args, span)?))
                }
                Some(ConstArg::Var(_) | ConstArg::Error) | None => {
                    out.push(GenericArg::Ty(self.core_ty(t, args, span)?))
                }
            }
        }
        Ok(out)
    }

    /// Borrowed: a payload is reached with no copy of the other variants.
    pub(crate) fn enum_variants(&self, id: TypeId) -> &[(String, Vec<CTy>)] {
        match &self.m.ty(id).kind {
            TypeDefKind::Enum { variants } => variants,
            _ => &[],
        }
    }

    pub(crate) fn struct_fields(&self, id: TypeId) -> &[(String, CTy)] {
        match &self.m.ty(id).kind {
            TypeDefKind::Struct { fields } => fields,
            _ => &[],
        }
    }

    // ------------------------------------------------------------ functions

    /// The Core function for a def instance; queues it for lowering on first
    /// use, by the call at `call`.
    pub(crate) fn fn_id(&mut self, d: DefId, args: Vec<GenericArg>, call: Span) -> R<FnId> {
        self.available(d, call)?;
        if let Some(&id) = self.fn_ids.get(&(d, args.clone())) {
            return Ok(id);
        }
        self.count_instance(d, call)?;
        let name = self.instance_name(d, &args);
        let span = self.a.def(d).span;
        let fp_relaxed = matches!(&self.a.def(d).kind, DefKind::Fn(f) if f.fp_relaxed);
        let id = self.empty_fn(name, (span, Some(d)), fp_relaxed, (call, self.lowering));
        self.fn_ids.insert((d, args.clone()), id);
        self.worklist.push((d, args, id));
        Ok(id)
    }

    /// A function at `span` with no parts yet
    /// ([`Self::fill_fn`] fills it), made by the call `call` in a function.
    fn empty_fn(
        &mut self,
        name: String,
        (span, decl): (Span, Option<DefId>),
        fp_relaxed: bool,
        call: (Span, Option<FnId>),
    ) -> FnId {
        let id = FnId(self.m.fns.len() as u32);
        self.m.fns.push(FnDef {
            name,
            params: Vec::new(),
            ret: Types::UNIT,
            sret: false,
            rt: false,
            locals: Vec::new(),
            body: None,
            span,
            fp_relaxed,
            test: None,
            decl,
            hoisted: Vec::new(),
            env: 0,
            wrapper: false,
            ret_local: None,
            reuse: None,
            homes: Vec::new(),
            no_fill: Vec::new(),
        });
        self.made_by.insert(id, call);
        id
    }

    /// The function of the anonymous function `lit` of no capture (decided
    /// 1): made on its first use (of the attempts of its item too, S-67),
    /// named `<the function it is in>.__fn_<k>`, `k` the literals of its
    /// declaration that start before it; its body lowered after that
    /// function's, in the same unit (§18.1, [`Self::lower_closures`]).
    pub(crate) fn closure_fn(&mut self, lit: body::Literal, k: impl FnOnce() -> usize) -> FnId {
        if let Some(&g) = self.closures.get(&(lit.outer, lit.expr)) {
            self.closure_work.push((lit, g));
            return g;
        }
        let name = format!("{}.{GEN}fn_{}", self.m.fn_(lit.outer).name, k());
        let (outer, expr) = (lit.outer, lit.expr);
        // Of no `@fp(relaxed)`: it may be called outside the call of the
        // function it is in (§15.5), and not relaxing is allowed.
        let g = self.empty_fn(name, (lit.span, Some(lit.decl)), false, (lit.span, Some(lit.outer)));
        self.closures.insert((outer, expr), g);
        self.closure_work.push((lit, g));
        g
    }

    /// Lower the anonymous functions the body of the item just lowered has
    /// reached, and those theirs reach, one after another (no recursion):
    /// of the unit of that item (§18.1), whose attempt a hole or a type in
    /// them stops (S-67).
    fn lower_closures(&mut self) -> R<()> {
        while let Some((lit, g)) = self.closure_work.pop() {
            body::lower_closure(self, &lit, g)?;
        }
        Ok(())
    }

    /// Fill the function `fid` that [`Self::fn_id`] put empty: the one place
    /// of its parts, with `sret` of its result (§12.7).
    pub(crate) fn fill_fn(
        &mut self,
        fid: FnId,
        mut params: Vec<Param>,
        ret: CTy,
        rt: bool,
        mut locals: Vec<Local>,
        mut body: Option<Block>,
    ) -> &mut FnDef {
        let span = self.m.fns[fid.0 as usize].span;
        self.pass_params((fid, span), &mut params, &mut locals, body.as_mut());
        let sret = self.m.tys.sret(ret);
        let fd = &mut self.m.fns[fid.0 as usize];
        fd.params = params;
        fd.sret = sret;
        fd.ret = ret;
        fd.rt = rt;
        fd.locals = locals;
        fd.body = body;
        fd
    }

    /// [`Module::passes`] in lowering, the facts of `ty` filled first.
    pub(crate) fn passes(&mut self, mode: Mode, ty: CTy) -> Mode {
        if mode == Mode::Move {
            self.m.fill_facts(ty);
        }
        self.m.passes(mode, ty)
    }

    /// The parameters of the function `fid` at `span` as Core passes them ([`Self::passes`]):
    /// of a body, one written `move` and borrowed so is a new local, which its head copies to
    /// the local of its name at its name (`let h = h0`; a `move _` has none), as `move`
    /// gives the callee a value of its own (§5.2, R-664).
    pub(crate) fn pass_params(
        &mut self,
        (fid, span): (FnId, Span),
        params: &mut [Param],
        locals: &mut Vec<Local>,
        body: Option<&mut Block>,
    ) {
        let mut heads = Vec::new();
        for (i, p) in params.iter_mut().enumerate() {
            let mode = self.passes(p.mode, p.ty);
            let name = locals[p.local.0 as usize].name.clone();
            if mode == p.mode || body.is_none() || name == "_" {
                p.mode = mode;
                continue;
            }
            let at = self.m.written.get(&fid).and_then(|w| w.names.get(i)).copied().unwrap_or(span);
            let h0 = LocalId(locals.len() as u32);
            locals.push(Local::value(format!("{name}0"), p.ty));
            heads.push(build::stmt(at, StmtKind::Let(p.local, Expr::new(p.ty, at, ExprKind::Local(h0)))));
            *p = Param { local: h0, mode, ty: p.ty };
        }
        if let Some(b) = body {
            b.stmts.splice(0..0, heads);
        }
    }

    /// The Core constant of the constant `d` at the arguments of its `impl`,
    /// or of the struct of a default (one for each instance, §6.6, S-304,
    /// S-918). The stack follows reads by name and by `...` in a struct
    /// literal. These form an acyclic graph even by definition (E0312).
    /// Number each constant after its dependencies, as at a recursive read.
    ///
    /// A constant a type stops is reported once (S-67), and each use is
    /// [`FailKind::Stopped`]: the expression that reads it is a placeholder.
    pub(crate) fn const_id(&mut self, d: DefId, gargs: Vec<GenericArg>, span: Span) -> R<ConstId> {
        self.available(d, span)?;
        if let Some(&id) = self.const_ids.get(&(d, gargs.clone())) {
            return Ok(id);
        }
        if self.stopped.contains(&Stop::Const(d, gargs.clone())) {
            return Err(stopped(span));
        }
        if !self.active_consts.insert(d) {
            return Err(internal(span, "cycle in constant initializers"));
        }
        self.const_fills.push(ConstFill { def: d, args: gargs, span, caller: self.lowering, init: None });
        if self.const_fills.len() > 1 {
            return Err(Fail { kind: FailKind::ConstPending, ..internal(span, "pending constant outside const_id") });
        }
        let caller = self.lowering;
        let result = self.fill_consts();
        self.lowering = caller;
        for fill in self.const_fills.drain(..) {
            self.active_consts.remove(&fill.def);
        }
        result
    }

    /// A pending read pushes one new dependency. Finish it first and
    /// retry the reader, including when a type stopped the dependency:
    /// the read then attaches its own expression or pattern hole (S-67).
    fn fill_consts(&mut self) -> R<ConstId> {
        loop {
            let top = self.const_fills.last().unwrap();
            let (d, args, span) = (top.def, top.args.clone(), top.span);
            self.lowering = top.caller;
            match self.lower_const(d, args.clone(), span) {
                Err(f) if f.kind == FailKind::ConstPending => {}
                result => {
                    self.const_fills.pop();
                    self.active_consts.remove(&d);
                    let result = result.map_err(|f| self.stop_unit(Stop::Const(d, args), self.a.def(d).span, f));
                    if self.const_fills.is_empty() {
                        return result;
                    }
                    match result {
                        Ok(_) | Err(Fail { kind: FailKind::Stopped, hole: None, .. }) => {}
                        Err(f) => return Err(f),
                    }
                }
            }
        }
    }

    fn lower_const(&mut self, d: DefId, gargs: Vec<GenericArg>, span: Span) -> R<ConstId> {
        let def = self.a.def(d).clone();
        let DefKind::Const(c) = &def.kind else { return Err(internal(def.span, "not a const")) };
        let at = body::Binding { ty: c.ty, at: def.span, decl: c.ty_span.unwrap_or(def.span) };
        let ty = body::bind_tys(self, [at], &gargs, def.span)?[0];
        let name = self.instance_name(d, &gargs);
        let Some(v) = c.value else { return Err(internal(def.span, "const without initializer")) };
        let (init, at) = self.initializer(d, &gargs, &name, ty, v)?;
        self.count_instance(d, span)?;
        let id = ConstId(self.m.consts.len() as u32);
        if let Some(values) = self.a.given.get(&d) {
            for (args, v) in values {
                if self.generic_args(args, &[], span)? == gargs {
                    self.m.given.insert(id, *v);
                    break;
                }
            }
        }
        let mut entry = ConstDef::new(name, ty, at, d, init);
        entry.hot = c.hot;
        if c.is_attr_number() {
            entry.kind = match c.of_attr.expect("numeric attribute") {
                onsa_sema::def::AttrValue::Latency => ConstKind::Latency,
                _ => ConstKind::Param,
            };
        } else if self.is_field_default(d) {
            entry.kind = ConstKind::FieldDefault;
        }
        self.m.consts.push(entry);
        self.const_ids.insert((d, gargs), id);
        Ok(id)
    }

    /// Keep a local-free expression visible to the interval and folding passes.
    /// Locals bound by sema already require a function. Otherwise try the
    /// expression first: a temporary or a literal requires a fresh context.
    /// Uses reached by the trial are interned by instance. A literal stops
    /// before queuing work, and any other failure goes straight to the item.
    fn initializer(&mut self, d: DefId, args: &[GenericArg], name: &str, ty: CTy, v: ExprId) -> R<(ConstInit, Span)> {
        let Some(info) = self.a.bodies.get(&d) else {
            return Err(internal(self.a.def(d).span, "a `const` whose initializer was not checked"));
        };
        let context = |lw: &mut Self| body::FnCx::new(lw, d, args.to_vec(), info, body::Ret::Made(ty));
        if info.locals.is_empty() {
            let mut cx = context(self)?;
            if let Some(e) = self.try_initializer(&mut cx, v)? {
                let span = e.span;
                return Ok((ConstInit::Expr(e), span));
            }
        }
        let span = self
            .a
            .ast(self.pkg, self.a.def(d).module)
            .ok_or_else(|| internal(self.a.def(d).span, "module source not found"))?
            .parsed
            .ast
            .expr(v)
            .span;
        // Keep the id over a pending read. Each attempt has a fresh queue:
        // closure_fn queues even an already interned literal under this id.
        let g = match self.const_fills.last().unwrap().init {
            Some(g) => g,
            None => {
                let g = self.empty_init(name, span);
                self.const_fills.last_mut().unwrap().init = Some(g);
                g
            }
        };
        self.init_body(g, ty, &[], context, |lw, cx| body::lower_fn_body(lw, cx, v))?;
        Ok((ConstInit::Fn(g), span))
    }

    fn try_initializer(&mut self, cx: &mut body::FnCx, v: ExprId) -> R<Option<Expr>> {
        cx.constant = true;
        match body::lower_expr(self, cx, v) {
            Ok(e) if cx.locals.is_empty() || cx.placeholder => Ok(Some(e)),
            Ok(_) | Err(Fail { kind: FailKind::InitFn, .. }) => Ok(None),
            Err(f) => Err(f),
        }
    }

    /// The function of the initializer at `span` of the constant `name`,
    /// with no body yet ([`Self::init_body`]).
    fn empty_init(&mut self, name: &str, span: Span) -> FnId {
        self.empty_fn(format!("{name}.{GEN}init"), (span, None), false, (span, self.lowering))
    }

    fn init_body(
        &mut self,
        g: FnId,
        ty: CTy,
        replicas: &[Replica],
        context: impl FnOnce(&mut Self) -> R<body::FnCx<'a>>,
        build: impl FnOnce(&mut Self, &mut body::FnCx<'a>) -> R<Block>,
    ) -> R<()> {
        // A constant can be read while lowering another item. Drain only
        // its own literals, and restore the caller's queue even on a stop.
        let outer = std::mem::take(&mut self.closure_work);
        let caller = self.lowering.replace(g);
        let result = context(self).and_then(|mut cx| {
            cx.fid = Some(g);
            let mut params = Vec::new();
            for r in replicas {
                let local = cx.temp(&r.name, Types::U32);
                cx.clock_bindings.as_mut().expect("clock initializer").insert(r.var.0, local);
                params.push(Param { local, mode: Mode::Borrow, ty: Types::U32 });
            }
            let block = build(self, &mut cx)?;
            self.lower_closures()?;
            self.fill_fn(g, params, ty, false, cx.locals, Some(block));
            Ok(())
        });
        self.lowering = caller;
        self.closure_work = outer;
        result
    }

    fn lower_fn(&mut self, d: DefId, args: &[GenericArg], fid: FnId) -> R<()> {
        let def = self.a.def(d).clone();
        match &def.kind {
            DefKind::Fn(f) => {
                if f.flow_fn.is_some() {
                    // Lowering a flow fills every member it generates (§11.6). Using `process` at the outer
                    // boundary of a flow with a derived clock port is E0810 (§11.9).
                    let owner = def.owner.ok_or_else(|| internal(def.span, "flow member without an owner"))?;
                    self.ensure_flow(FlowId::decl(owner))?;
                    if self.m.fn_(fid).body.is_none() {
                        return Err(internal(def.span, format!("`{}` of a flow that makes none", def.name)));
                    }
                    return Ok(());
                }
                if let Some(made) = f.derived {
                    return self.lower_derived(d, f, made, args, fid);
                }
                // Of the result, where its type is converted (§4.4) and written.
                let ret = body::Binding { ty: f.ret, at: def.span, decl: f.ret_span.unwrap_or(def.span) };
                if f.body.is_none() {
                    // `target`: declaration only.
                    if let Some(m) = f.self_mode {
                        return Err(internal(def.span, format!("bodyless method with self mode {m:?}")));
                    }
                    let binds = f.params.iter().map(|p| body::Binding { ty: p.ty, at: p.span, decl: p.name_span });
                    let tys = body::bind_tys(self, std::iter::once(ret).chain(binds), args, def.span)?;
                    let mut params = Vec::new();
                    let mut locals = Vec::new();
                    for (p, &ty) in f.params.iter().zip(&tys[1..]) {
                        let local = LocalId(locals.len() as u32);
                        locals.push(Local::value(p.name.clone(), ty));
                        params.push(Param { local, mode: core_mode(p.mode), ty });
                    }
                    self.fill_fn(fid, params, tys[0], f.rt, locals, None);
                    return Ok(());
                }
                let Some(info) = self.a.bodies.get(&d) else {
                    return Err(internal(def.span, "function body was not checked"));
                };
                if !info.complete {
                    return Err(internal(def.span, "function body has errors"));
                }
                let mut cx = body::FnCx::new(self, d, args.to_vec(), info, body::Ret::Of(ret))?;
                cx.fid = Some(fid);
                self.closure_work.clear();
                let params = body::bind_params(self, &mut cx, d, f)?;
                let block = body::lower_fn_body(self, &mut cx, f.body.unwrap())?;
                self.lower_closures()?;
                self.fill_fn(fid, params, cx.ret, f.rt, cx.locals, Some(block));
                Ok(())
            }
            DefKind::Test { name, body } => {
                let Some(info) = self.a.bodies.get(&d) else {
                    return Err(internal(def.span, "test body was not checked"));
                };
                if !info.complete {
                    return Err(internal(def.span, "test body has errors"));
                }
                let mut cx = body::FnCx::new(self, d, Vec::new(), info, body::Ret::Made(Types::UNIT))?;
                cx.fid = Some(fid);
                self.closure_work.clear();
                let block = body::lower_fn_body(self, &mut cx, *body)?;
                self.lower_closures()?;
                // The mark that identifies the test (§11.8, S-55).
                let module = self.a.modules.get(def.module).path.clone();
                self.fill_fn(fid, Vec::new(), Types::UNIT, false, cx.locals, Some(block)).test =
                    Some(TestMark { module, name: name.clone() });
                Ok(())
            }
            _ => Err(internal(def.span, "not a function")),
        }
    }
}

pub(crate) fn core_mode(m: onsa_syntax::ast::Mode) -> Mode {
    match m {
        onsa_syntax::ast::Mode::Borrow => Mode::Borrow,
        onsa_syntax::ast::Mode::Inout => Mode::Inout,
        onsa_syntax::ast::Mode::Move => Mode::Move,
    }
}

/// A state lowering cannot be in: an internal error (S-67), not E0200.
pub(crate) fn internal(span: Span, msg: impl Into<String>) -> Fail {
    Fail {
        kind: FailKind::Internal,
        span,
        msg: format!("internal lowering error: {}", msg.into()),
        hole: None,
        report: None,
    }
}
