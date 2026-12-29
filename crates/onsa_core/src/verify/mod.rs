//! Verifier (T3-2): type and structure invariants of a Core module. It runs
//! at every stage boundary (R-82): lowering verifies its own output
//! (`lower::verified`), the driver the output of its stages
//! (`onsa_driver::verify_core`).

use std::fmt;

use onsa_diag::Span;

use crate::bounds::Env;
use crate::ir::*;

mod aliased;
mod build;
pub(crate) mod depth;
mod flow;
mod homes;
mod ids;
mod init;
mod normal;
mod owned;
mod pick;
mod prims;
mod result;
mod scope;
mod types;
mod values;

/// A rule of the verifier: its number in the list of `design/04-core.md`,
/// shown as `V-04`: the numbers that list has a row of (a work adds a
/// number with its row; V-19 is no more, a part of V-25).
#[rustfmt::skip]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rule {
    V01 = 1, V02, V03, V04, V05, V06, V07, V08, V09, V10,
    V11, V12, V13, V14, V15, V16, V17, V18,
    V20 = 20, V21, V22, V23, V24, V25, V26, V27, V28, V29, V30, V31, V32, V33, V34, V35, V36, V37, V38, V39, V40,
    V41,
}

impl fmt::Display for Rule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "V-{:02}", *self as u8)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyError {
    pub rule: Rule,
    /// The `const` or the function the rule is broken in (for a table of
    /// the module, the part of it).
    pub fn_name: String,
    /// The node that breaks the rule, else its item; `None` for a table.
    pub span: Option<Span>,
    pub message: String,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "core verify: {}: in `{}`: {}", self.rule, self.fn_name, self.message)
    }
}

impl std::error::Error for VerifyError {}

/// [`verify_form`] in the form of `m` (`Module::form`), and on a failure the
/// Core of its item ([`failure`]): what a stage that verifies its output
/// reports (R-82).
pub fn with_item(m: &Module) -> Result<(), (VerifyError, String)> {
    verify_form(m, m.form).map_err(|e| failure(m, e))
}

/// A split changes bodies too, so verify every rule again.
pub fn target(m: &Module) -> Result<(), (VerifyError, String)> {
    if !m.facts.bulk.is_empty() {
        with_item(m)?;
    }
    crate::target::verify_layouts(m)
        .and_then(|()| m.flows.iter().try_for_each(|fl| flow::metadata(m, fl)))
        .map_err(|e| failure(m, e))
}

/// The failure `e` of `m` with the Core of its item (`dump_item`), but of
/// a Core too deep to dump (V-22) none.
pub(crate) fn failure(m: &Module, e: VerifyError) -> (VerifyError, String) {
    let item_core = if e.rule == Rule::V22 { String::new() } else { crate::dump_item(m, &e.fn_name) };
    (e, item_core)
}

/// The forms of Core the verifier checks: as lowered, or in the normal form
/// of the order too (V-09, V-10, V-30, V-31 and V-13 of the literal of an
/// assignment, W8-03; of the functions, `normal.rs`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Form {
    #[default]
    Lowered,
    Normal,
}

/// The rules of the Core of `m` as lowered ([`verify_form`]).
pub fn verify(m: &Module) -> Result<(), VerifyError> {
    verify_form(m, Form::Lowered)
}

/// The rules of the Core of `m` in `form`: V-22 first, as the other rules recurse on the Core.
pub fn verify_form(m: &Module, form: Form) -> Result<(), VerifyError> {
    items(m, form, None)
}

/// An error of [`normal_errors`]: the tree it is in, and whether it is in a
/// right operand of a `Logic`.
#[doc(hidden)]
#[derive(Debug, Clone)]
pub struct Broken {
    pub error: VerifyError,
    pub unit: &'static str,
    pub rhs: bool,
}

/// Of a Core in the normal form, every error of the normal form, for the
/// tests that count them (W8-03); an error of another rule ends the walk,
/// after those of its function found before it (of no tree), as one of a
/// Core lowered and verified is none.
#[doc(hidden)]
pub fn normal_errors(m: &Module) -> Vec<Broken> {
    let mut found = Vec::new();
    if let Err(error) = items(m, Form::Normal, Some(&mut found)) {
        found.push(Broken { error, unit: "", rhs: false });
    }
    found
}

/// [`verify_form`], the errors of the normal form put in `found` when it is given.
fn items(m: &Module, form: Form, mut found: Option<&mut Vec<Broken>>) -> R<()> {
    depth::module(m)?;
    ids::table(m)?;
    ids::names(m)?;
    values::table(m)?;
    // V-25 reads the tables of the intervals the stage reads.
    let tables = crate::bounds::tables(m);
    let leaves = owned::leaves(m);
    let none = crate::alias::Table::default();
    for c in &m.consts {
        let mut v = V {
            m,
            f: None,
            env: Env::new(Parts { tys: &m.tys, types: &m.types }, &tables, None, None),
            visible: Vec::new(),
            aliases: &none,
            aliased: aliased::Aliased::default(),
            homes: homes::Homes::default(),
            owned: owned::Owned::default(),
            normal: normal::Normal::default(),
            undo: Vec::new(),
            lets: Vec::new(),
            opens: 0,
            ends: Vec::new(),
            named: Vec::new(),
            reach: scope::Reach::default(),
            built: build::Built::default(),
            picked: Vec::new(),
            end: false,
            init: false,
            made: false,
            process: None,
            known: None,
            name: c.name.clone(),
            at: Some(c.span),
        };
        let mut elem = c.ty;
        for r in &c.replicas {
            let TyKind::Array(t, n) = *m.tys.kind(elem) else {
                return Err(v.err(Rule::V01, "missing replica dimension"));
            };
            if n != r.count {
                return Err(v.err(Rule::V01, "wrong replica count"));
            }
            elem = t;
        }
        let ty = match c.init() {
            Some(ConstInit::Expr(e)) => {
                v.expr(e)?;
                e.ty
            }
            Some(ConstInit::Fn(g)) => {
                let f = v.callee(*g)?;
                if f.params.len() != c.replicas.len() || f.params.iter().any(|p| p.ty != Types::U32) {
                    return Err(v.err(Rule::V01, "wrong const initializer parameters"));
                }
                v.same(f.ret, elem, "const element")?;
                c.ty
            }
            Some(ConstInit::All(k, axes)) => {
                let fold = v.const_(*k)?;
                if !matches!(fold.init(), Some(ConstInit::Fold(_)))
                    || axes.len() != fold.replicas.len()
                    || axes.iter().flatten().copied().ne(0..c.replicas.len())
                {
                    return Err(v.err(Rule::V01, "invalid fold projection"));
                }
                v.same(Types::BOOL, elem, "guard element")?;
                c.ty
            }
            Some(ConstInit::Fold(nodes)) => {
                let fits = |i: usize, n: &FoldNode| match *n {
                    FoldNode::Leaf(k) => (k.0 as usize) < m.consts.len(),
                    FoldNode::Not(a) => (a as usize) < i,
                    FoldNode::And(a, b) | FoldNode::Or(a, b) => (a.max(b) as usize) < i,
                    FoldNode::Unknown => true,
                };
                if !nodes.iter().enumerate().all(|(i, n)| fits(i, n)) {
                    return Err(v.err(Rule::V01, "a node of a fold of no node before it"));
                }
                v.same(Types::BOOL, elem, "fold element")?;
                c.ty
            }
            None => match *c.outcome().unwrap() {
                Outcome::Value(root) => m.values.ty(root),
                Outcome::Failed => return Err(v.err(Rule::V01, "failed constant")),
                Outcome::Skipped | Outcome::Deferred(_) => continue,
            },
        };
        v.same(ty, c.ty, "const initializer")?;
    }
    // The generated `process` of each flow, marked once (V-25).
    let mut process = vec![None; m.fns.len()];
    // The flow of each `init`, by function (V-17); the functions a flow generates (V-27).
    let (mut inits, mut made) = (vec![None; m.fns.len()], vec![false; m.fns.len()]);
    for fl in &m.flows {
        ranges(m, fl)?;
        fl.fns.generated().for_each(|f| made.get_mut(f.0 as usize).into_iter().for_each(|x| *x = true));
        for f in fl.fns.processes() {
            if let Some(p) = process.get_mut(f.0 as usize) {
                // Only the bodies run slow stages for an event output.
                // out_per_frame is present exactly for FlowInfo::emit.
                *p = Some(if Some(f) != fl.fns.process && fl.out_per_frame.is_some() && !fl.fns.stages.is_empty() {
                    SampleLoop::While
                } else {
                    SampleLoop::ForRange
                });
            }
        }
        if let Some(i) = inits.get_mut(fl.fns.init.0 as usize) {
            *i = Some(fl);
        }
    }
    for (i, (f, &process)) in m.fns.iter().zip(&process).enumerate() {
        // V-12: Core borrows a Copy aggregate of no view a parameter takes by `move` (`Module::passes`).
        if let Some(p) = f.params.iter().find(|p| m.passes(p.mode, p.ty) != p.mode) {
            let message = format!("a `move` parameter of `{}`, which Core borrows", crate::dump::type_name(m, p.ty));
            return Err(VerifyError { rule: Rule::V12, fn_name: f.name.clone(), span: Some(f.span), message });
        }
        if let Some(b) = f.reuse {
            homes::check_reuse(m, form, f, b)?;
        }
        if !f.no_fill.is_empty() && (form != Form::Normal || f.body.is_none()) {
            return Err(VerifyError {
                rule: Rule::V39,
                fn_name: f.name.clone(),
                span: Some(f.span),
                message: "no_fill requires a normalized body".into(),
            });
        }
        let Some(body) = &f.body else { continue };
        let aliases = crate::alias::with_views(f, &m.tys, &|t| m.facts(t).views);
        let aliased = aliased::Aliased::of(f, &aliases);
        let owned = owned::Owned::of(f, m, &leaves);
        let mut v = V {
            m,
            f: Some(f),
            env: Env::new(Parts { tys: &m.tys, types: &m.types }, &tables, Some((FnId(i as u32), f)), Some(&aliases)),
            visible: vec![false; f.locals.len()],
            aliases: &aliases,
            aliased,
            homes: homes::Homes::default(),
            owned,
            normal: normal::Normal::new(form == Form::Normal, found.is_some(), f, m),
            undo: Vec::new(),
            lets: vec![None; f.locals.len()],
            opens: 0,
            ends: vec![0; f.locals.len()],
            named: vec![false; f.locals.len()],
            reach: scope::Reach::default(),
            built: build::Built::new(f.locals.len()),
            picked: Vec::new(),
            end: false,
            init: false,
            made: f.decl.is_none() || made[i],
            process,
            known: None,
            name: f.name.clone(),
            at: Some(f.span),
        };
        for p in &f.params {
            v.same(v.local_ty(p.local)?, p.ty, "parameter")?;
            v.define(p.local, false)?;
        }
        // V-04: the local of the result made field by field is at the entry.
        if let Some(ResultLocal { local, by: ResultBy::Fields }) = f.ret_local {
            v.define(local, false)?;
        }
        v.owned_start()?;
        v.result(f, body)?;
        v.home_start(f, body)?;
        // `onsa test` calls a test with nothing and keeps no value (§11.8).
        if f.test.is_some() && (!f.params.is_empty() || f.ret != Types::UNIT) {
            return Err(v.err(Rule::V01, "a test function with parameters or a value"));
        }
        // The errors of the normal form are all found when the walk ends.
        let walked = v.block(body, true);
        found.as_deref_mut().into_iter().for_each(|all| all.append(v.normal.found.as_mut().expect("collected")));
        walked?;
        v.owned_exit()?;
        v.home_exit()?;
        if !f.no_fill.is_empty() {
            // A subsequence: omissions are safe. This also checks order,
            // uniqueness and range without indexing by an unchecked id.
            let mut proved = crate::bounds::no_fill(m, f, body, &tables).into_iter();
            for &l in &f.no_fill {
                if !proved.any(|p| p == l) {
                    return Err(v.err(Rule::V39, format!("invalid or out-of-order no_fill local {}", l.0)));
                }
            }
        }
        if let Some(fl) = inits[i] {
            v.init_sets(fl, f, body)?;
        }
        crate::writes::check(m, FnId(i as u32), v.aliases).map_err(|msg| v.err(Rule::V29, msg))?;
        // V-18 (R-481): stored at the function's level, a local with a `let` below the top of the body.
        for &h in &f.hoisted {
            let top = body.stmts.iter().any(|s| matches!(s.kind, StmtKind::Let(l, _) if l == h));
            if top || v.lets.get(h.0 as usize).is_none_or(|b| b.is_none()) {
                return Err(v.err(Rule::V18, format!("hoisted local {} has no `let` below the top of the body", h.0)));
            }
        }
        if !body.diverges() {
            match &body.value {
                Some(t) => v.same(t.ty, f.ret, "body value")?,
                None => v.same(Types::UNIT, f.ret, "body without a value")?,
            }
        }
    }
    Ok(())
}

/// V-37: a record of the values a parameter is given (`FlowFns::ranges`) is
/// of a function of a stage of an event of the flow, which no host calls
/// (not among `FlowFns::entries`), and of a parameter of a value of `U32`.
fn ranges(m: &Module, fl: &crate::lower::flow::FlowMeta) -> R<()> {
    for &crate::lower::flow::Given { fn_: f, param: l, .. } in &fl.fns.ranges {
        let event = fl.fns.events.iter().any(|e| e.1 == f) && !fl.fns.entries().any(|e| e == f);
        let params = m.fns.get(f.0 as usize).filter(|_| event).map_or(&[][..], |d| &d.params[..]);
        if !params.iter().any(|p| p.local == l && p.mode == Mode::Borrow && p.ty == Types::U32) {
            let message = format!(
                "a record of the values of the local {} of fn {}, of no parameter of a value of `U32` of the stage of an event",
                l.0, f.0
            );
            // At the function of the record, where there is one.
            let span = m.fns.get(f.0 as usize).map(|d| d.span);
            return Err(VerifyError { rule: Rule::V37, fn_name: fl.name.clone(), span, message });
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum SampleLoop {
    ForRange,
    While,
}

struct V<'a> {
    m: &'a Module,
    f: Option<&'a FnDef>,
    /// What is known of the locals where a node is (V-25, V-28).
    env: Env<'a>,
    /// The locals seen where a node is (V-04), and the ones that became so,
    /// in order, to undo when a scope of names closes.
    visible: Vec<bool>,
    /// The places the aliases name (V-05, V-21).
    aliases: &'a crate::alias::Table,
    /// Whether the aliases may be used where a node is (V-21).
    aliased: aliased::Aliased,
    homes: homes::Homes,
    /// The states the owned locals may be in where a node is (V-11).
    owned: owned::Owned,
    /// The trees of the normal form and what is written in them (`normal.rs`).
    normal: normal::Normal,
    undo: Vec<LocalId>,
    /// The locals a `let` defines, each the depth of the scopes around its
    /// last `let` walked (V-32).
    lets: Vec<Option<u32>>,
    /// The scopes a backend opens around the node (`walk::Scope::Opens`).
    opens: u32,
    /// By local: the `for`s around the node, in the normal form, it is an end of (V-24).
    ends: Vec<u32>,
    /// The aliases an `Alias` defines, each by one (V-21).
    named: Vec<bool>,
    /// Whether a path reaches the node, and the loops around it (V-07, V-11, V-21).
    reach: scope::Reach,
    /// The locals defined, and the `Build`s around the node (V-36).
    built: build::Built,
    /// By local: whether a `Pick` walked reads it as its choice (V-35);
    /// empty before the first.
    picked: Vec<bool>,
    /// The statement walked (in [`V::block`], the block) is at the end of an
    /// arm of an `Exits`: its last statement, or one of a block of an `If`
    /// that is, of a block of no value (V-07).
    end: bool,
    /// The node walked is the initializer of a `Let` (V-27).
    init: bool,
    /// The function is one lowering makes: of no declaration, or one a
    /// flow generates the body of (`FlowFns::generated`, V-27).
    made: bool,
    /// A generated `process` or its body, marked by the loop V-25 allows.
    process: Option<SampleLoop>,
    /// V-25 (S-196): any index `Bounds::Known` may be here, in the sample loop of a `process`.
    known: Option<SampleLoop>,
    name: String,
    /// The node being checked, the position of an error.
    at: Option<Span>,
}

type R<T> = Result<T, VerifyError>;

impl<'a> V<'a> {
    fn err(&self, rule: Rule, msg: impl Into<String>) -> VerifyError {
        VerifyError { rule, fn_name: self.name.clone(), span: self.at, message: msg.into() }
    }
}
