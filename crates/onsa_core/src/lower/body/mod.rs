//! Lowering of function bodies: expressions, statements, patterns (T3-3).
//!
//! This module holds the context of a body ([`FnCx`]), the function bodies
//! and the statements; [`pat`] the patterns and `match`, [`expr`] the
//! expressions, [`call`] the calls.

use onsa_diag::Span;
use onsa_sema::body::{BodyInfo, InstId, Outcome, Target, TryArms, Unbound};
use onsa_sema::def::{DefKind, FnDef as SFnDef};
use onsa_sema::ty::TyId;
use onsa_sema::{DefId, ModId};
use onsa_syntax::ast::{
    self, Ast, BinOp as ABinOp, ExprId, ExprKind as AK, Lit as ALit, OpGroup, PatId, PatKind, RangeEnd, StmtId,
    StmtKind as AS, UnOp as AUnOp,
};

use super::build::{
    after, balanced, bool_lit, field, field_by_name, float_text, index, inside, lit, local_expr, materialize,
    materialize_kept, name_value, payload, stmt, tag_of, u32_lit, wrapping_binary,
};
use super::drops::{Owner, Slot, Waiting};
use super::{FailKind, GenericArg, Hole, Lowerer, R, at_hole, core_mode, internal, stopped};
use crate::effects::{pure, repeatable, takes, writes_none};
use crate::ir::*;
use crate::prim::{MathFn, Prim, PrimRow, Scalar, row_self};

mod call;
mod closure;
mod expr;
mod pat;

use super::{derived, eq, flow, ord};
use call::fit_value;
use call::lower_call;
pub(super) use call::{of_type, span_of};
pub(super) use closure::{Literal, lower_closure};
pub(super) use expr::lower_expr;
use pat::lower_match;
pub(super) use pat::{arm_test, bind_clock, bind_irrefutable, lower_match_with, pat_bind};

pub(crate) struct FnCx<'b> {
    pub args: Vec<GenericArg>,
    pub info: &'b BodyInfo,
    pub ast: &'b Ast,
    pub text: &'b str,
    pub module: ModId,
    pub locals: Vec<Local>,
    /// Only the pattern bindings of this flow initializer, numbered here.
    pub clock_bindings: Option<std::collections::HashMap<u32, LocalId>>,
    pub ret: CTy,
    /// The declaration that owns this body, also for a generated initializer.
    pub def: DefId,
    /// The function this body is of, if any.
    pub fid: Option<FnId>,
    /// Of each parameter but `self`, in order, the Core type of a `_` (no
    /// local), from the binding stage: [`bind_params`] reads it.
    pub wild: Vec<Option<CTy>>,
    /// Depth of the anonymous functions `array.from_fn` expands, whose body
    /// has no `return` nor `?` (N1, S-192).
    pub inline_depth: u32,
    /// Set while lowering a flow body (T3-5): overrides for state-resident
    /// locals and for the stateful node expressions.
    pub flow: Option<super::flow::FlowLowerCx<'b>>,
    /// Trying a constant as an expression without a local table.
    pub constant: bool,
    /// Whether this body lowered a placeholder (S-67), whatever the unit
    /// that lowers it.
    pub placeholder: bool,
    /// In the guard of an arm of a `match`, its owned bindings of a type not
    /// Copy, bound once it passes (`pat::lower_arm`, §7), by their keys.
    pub guarded: std::collections::HashMap<u32, Guarded>,
    /// The drop points of the body Core places (W8-04 U4).
    pub drops: super::drops::Drops,
    /// What the scopes open own, those open last last: the bindings of
    /// sema bound (the parameters, `let`, `var`, the bindings of an arm and
    /// of a `for`) and the parts bound to no name (`parts`):
    /// [`super::drops::close`] takes those of the scope it closes.
    pub bound: Vec<Owner>,
    /// The parts the patterns and the `move _` parameters bind to no name
    /// (W8-04 U5-3, `drops::discard`).
    pub parts: super::drops::Parts,
    /// The temporaries named and not dropped yet, in the order named
    /// (`drops::name`, W8-04 U4-2).
    pub held: Vec<super::drops::Held>,
    /// The scopes a backend opens that are open where the lowering is, by
    /// their numbers ([`FnCx::scoped`]), and the next number.
    pub scopes: Vec<u32>,
    pub next_scope: u32,
    /// Of each loop around, where its body's temporaries begin in `held`:
    /// a `break` or a `continue` drops those after.
    pub loops: Vec<usize>,
    /// The `for`s over a sequence around, innermost last: an exit drops the
    /// rest of an owned one (`drops::exit`, W8-04 U5-2).
    pub fors: Vec<super::drops::Iterated>,
    /// The root of the statement lowered, a `let`'s or a `var`'s value or
    /// an expression statement, whose temporaries its end drops.
    pub root: Option<ExprId>,
}

/// An owned binding of a type not Copy of an arm with a guard, in the
/// guard ([`FnCx::guarded`]): the place it is bound to, which an exit in
/// the guard drops ([`super::drops::exit`]), and the alias of it each read
/// of it in the guard is of, if the guard reads it.
pub(crate) struct Guarded {
    pub place: Place,
    pub read: Option<Expr>,
}

/// A binding of a unit: its type, where it is converted (the limits of
/// §4.4 are judged there) and where it is declared (its E0200, §18.1).
#[derive(Debug, Clone, Copy)]
pub(crate) struct Binding {
    pub ty: TyId,
    pub at: Span,
    pub decl: Span,
}

/// The result of a body: a binding of the unit, or made by its caller.
pub(crate) enum Ret {
    Of(Binding),
    Made(CTy),
    Clock(CTy),
}

/// The binding stage of a unit (§18.1, S-67): the Core types of `binds`,
/// in order. A type lowering does not lower stops the unit, as Stopped: one
/// E0200 for each unsupported part (`BadTy`: its feature, its detail and the
/// field it is written in), at the binding of it declared first, so that
/// the body is not lowered. O(the bindings).
pub(crate) fn bind_tys(
    lw: &mut Lowerer,
    binds: impl IntoIterator<Item = Binding>,
    args: &[GenericArg],
    span: Span,
) -> R<Vec<CTy>> {
    // In the order found, each at its binding declared first.
    let (mut tys, mut first, mut index) = (Vec::new(), Vec::<(_, Span)>::new(), std::collections::HashMap::new());
    // A local can be the first use of a length in the instance, before
    // lowering its initializer (including the count of a `par`).
    let instance = lw.instance_at(args);
    for b in binds {
        match lw.core_ty(b.ty, args, instance.unwrap_or(b.at)) {
            Ok(t) => tys.push(t),
            Err(f) => {
                let FailKind::UnsupportedType(bad) = f.kind else { return Err(f) };
                let i = *index.entry(bad).or_insert_with(|| {
                    first.push((bad, b.decl));
                    first.len() - 1
                });
                first[i].1 = std::cmp::min_by_key(first[i].1, b.decl, |s: &Span| s.start);
            }
        }
    }
    if first.is_empty() {
        return Ok(tys);
    }
    for (bad, at) in first {
        if let Some(d) = bad.fail(lw, at).report {
            lw.unsupported.push(*d);
        }
    }
    Err(stopped(span))
}

impl<'b> FnCx<'b> {
    /// The body of `def` at `args`, after the binding stage ([`bind_tys`]):
    /// the result, the parameters `_` (no locals), then every local.
    pub(crate) fn new(
        lw: &mut Lowerer<'b>,
        def: DefId,
        args: Vec<GenericArg>,
        info: &'b BodyInfo,
        ret: Ret,
    ) -> R<FnCx<'b>> {
        let params = lw.a.def(def).as_fn().map(|f| &f.params[..]).unwrap_or_default();
        // Sema names a parameter `_` only when it is one, and declares no local of it.
        let wild =
            params.iter().map(|p| (p.name == "_").then_some(Binding { ty: p.ty, at: p.span, decl: p.name_span }));
        FnCx::of(lw, (def, args), info, ret, wild.collect())
    }

    /// [`FnCx::new`] of the parameters `_` `wild` (of each parameter but
    /// `self`, in order): of a declaration, or of an anonymous function.
    pub(crate) fn of(
        lw: &mut Lowerer<'b>,
        (def, args): (DefId, Vec<GenericArg>),
        info: &'b BodyInfo,
        ret: Ret,
        wild: Vec<Option<Binding>>,
    ) -> R<FnCx<'b>> {
        let d = lw.a.def(def);
        let (module, span) = (d.module, d.span);
        let Some(m) = lw.a.ast(lw.pkg, module) else { return Err(internal(span, "module source not found")) };
        let clock = matches!(ret, Ret::Clock(_));
        let (head, made) = match ret {
            Ret::Of(b) => (Some(b), None),
            Ret::Made(t) | Ret::Clock(t) => (None, Some(t)),
        };
        let is_wild: Vec<bool> = wild.iter().map(Option::is_some).collect();
        // bind_flow already checked all local types. A clock initializer
        // only allocates the bindings its own patterns introduce.
        let locals = if clock { &[][..] } else { &info.locals[..] };
        let named = locals.iter().map(|l| Binding { ty: l.ty, at: l.span, decl: l.span });
        let head: Vec<_> = head.into_iter().chain(wild.into_iter().flatten()).collect();
        let n = head.len();
        let mut tys = bind_tys(lw, head.into_iter().chain(named), &args, span)?;
        let locals = tys.split_off(n).into_iter().zip(locals);
        let locals = locals.map(|(ty, l)| Local { written: true, ..Local::value(l.name.clone(), ty) }).collect();
        let mut head = tys.into_iter();
        let ret = match made {
            Some(t) => t,
            None => head.next().ok_or_else(|| internal(span, "a body of no result"))?,
        };
        let wild = is_wild.into_iter().map(|w| if w { head.next() } else { None }).collect();
        let (ast, text) = (&m.parsed.ast, &m.text[..]);
        Ok(FnCx {
            def,
            args,
            info,
            ast,
            text,
            module,
            locals,
            clock_bindings: clock.then(Default::default),
            ret,
            fid: None,
            wild,
            inline_depth: 0,
            flow: None,
            constant: false,
            placeholder: false,
            guarded: std::collections::HashMap::new(),
            drops: super::drops::Drops::new(info),
            bound: Vec::new(),
            parts: Default::default(),
            held: Vec::new(),
            scopes: Vec::new(),
            next_scope: 1,
            loops: Vec::new(),
            fors: Vec::new(),
            root: None,
        })
    }

    /// The binding `l` of sema bound in the scope open (`FnCx::bound`).
    pub(crate) fn bind(&mut self, l: LocalId) {
        self.bound.push(Owner::Local(l));
    }

    pub(crate) fn temp(&mut self, name: &str, ty: CTy) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(Local::value(name, ty));
        id
    }

    /// `f` in a scope a backend opens (an arm, the body of a loop, the right
    /// operand of `&&` and `||`, the condition of a `while`): a temporary
    /// named in it is dropped surely in it alone (decision 1, 5).
    pub(crate) fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.scopes.push(self.next_scope);
        self.next_scope += 1;
        let r = f(self);
        self.scopes.pop();
        r
    }

    /// A local that names a place (`StmtKind::Alias`), written through it when `write`.
    pub(crate) fn alias(&mut self, name: &str, ty: CTy, write: bool) -> LocalId {
        let id = self.temp(name, ty);
        self.locals[id.0 as usize].kind = LocalKind::Alias { write };
        id
    }

    fn src(&self, span: Span) -> String {
        self.text[span.start as usize..span.end as usize].to_string()
    }

    fn expr(&self, e: ExprId) -> &'b ast::Expr {
        self.ast.expr(e)
    }

    fn sema_ty(&self, e: ExprId) -> R<TyId> {
        self.info.expr_types.get(&e).copied().ok_or_else(|| internal(self.expr(e).span, "untyped expression"))
    }

    /// The type of the value of `e`: of a node above the tails at a view,
    /// the view's (its tails are converted to it, [`onsa_sema::body::View`]).
    pub(super) fn value_ty(&self, e: ExprId) -> R<TyId> {
        match self.info.views.get(&e) {
            Some(v) if !v.tail => Ok(v.to),
            _ => self.sema_ty(e),
        }
    }

    /// Sema local declared with this name span (`var`, closure parameters).
    fn local_by_span(&self, span: Span) -> R<LocalId> {
        self.info
            .locals
            .iter()
            .position(|l| l.span == span)
            .map(|i| LocalId(i as u32))
            .ok_or_else(|| internal(span, "binding without a local"))
    }

    fn pat_local(&self, p: PatId) -> R<LocalId> {
        self.info
            .pat_locals
            .get(&p)
            .map(|l| LocalId(l.0))
            .ok_or_else(|| internal(self.ast.pat(p).span, "pattern without a local"))
    }
}

impl Lowerer<'_> {
    /// The declaration a use of `def` is of, and its type arguments in the
    /// body of `cx`: of a member of the type parameter `of`, the member of the
    /// same name of the type it is instantiated at, from where the use reads
    /// as one of that type ([`Target::Method`]).
    fn instance_target(
        &mut self,
        def: DefId,
        of: Option<TyId>,
        inst: Option<InstId>,
        cx: &FnCx,
        span: Span,
    ) -> R<(DefId, Vec<GenericArg>)> {
        let args = match inst {
            Some(i) => self.generic_args(&cx.info.instances[i.0 as usize].args, &cx.args, span)?,
            None => Vec::new(),
        };
        let Some(of) = of else { return Ok((def, args)) };
        let ty = self.core_ty(of, &cx.args, span)?;
        // The arguments of its `impl`, then its own.
        let (member, mut gargs) = self.member_of(ty, &self.a.def(def).name, span)?;
        gargs.extend(args);
        Ok((member, gargs))
    }
}

// ---------------------------------------------------------------- functions

pub(crate) fn bind_params(lw: &mut Lowerer, cx: &mut FnCx, d: DefId, f: &SFnDef) -> R<Vec<Param>> {
    let def = lw.a.def(d);
    let span = def.span;
    let ast_params: Vec<ast::Param> = match def.item.map(|i| &cx.ast.item(i).kind) {
        Some(ast::ItemKind::Fn(fd)) => fd.params.clone(),
        Some(ast::ItemKind::Target(inner)) => match inner.as_ref() {
            ast::ItemKind::Fn(fd) => fd.params.clone(),
            _ => Vec::new(),
        },
        _ => Vec::new(),
    };
    let mut params = Vec::new();
    if !lw.a.modules.is_std(def.module) {
        let id = cx.fid.expect("binding a function");
        let params = ast_params.iter().map(|p| p.ty.map_or(p.span, |t| cx.ast.ty(t).span)).collect();
        let names = ast_params.iter().map(|p| p.name.span()).collect();
        let instance = (!cx.args.is_empty()).then(|| (lw.made_by[&id].0, cx.args.clone()));
        lw.m.written.insert(id, WrittenFn { params, names, ret: f.ret_span, instance });
    }
    // Sema declares parameter locals first, in order, skipping `_`.
    let mut next_local = 0usize;
    let wild = cx.wild.clone();
    let mut sig = (0..).zip(f.params.iter().zip(wild));
    for p in &ast_params {
        match &p.name {
            ast::ParamName::SelfParam(_) => {
                let l = LocalId(next_local as u32);
                next_local += 1;
                cx.bind(l);
                let Some(local) = cx.locals.get(l.0 as usize) else { return Err(internal(span, "missing self local")) };
                let mode = core_mode(f.self_mode.unwrap_or(ast::Mode::Borrow));
                params.push(Param { local: l, mode, ty: local.ty });
            }
            ast::ParamName::Ident(_) | ast::ParamName::Wild(_) => {
                let Some((index, (ps, wild))) = sig.next() else { return Err(internal(span, "parameter count")) };
                let l = match wild {
                    // A `move _` owns its value with no name (§5.4): the body's end and its exits drop it.
                    Some(ty) => {
                        let l = cx.temp("_", ty);
                        pat::discard(cx, Unbound::Param { closure: None, index }, (Place::Local(l), ty))?;
                        l
                    }
                    None => {
                        let l = LocalId(next_local as u32);
                        next_local += 1;
                        cx.bind(l);
                        l
                    }
                };
                let Some(local) = cx.locals.get(l.0 as usize) else {
                    return Err(internal(span, "missing param local"));
                };
                params.push(Param { local: l, mode: core_mode(ps.mode), ty: local.ty });
            }
        }
    }
    Ok(params)
}

pub(crate) fn lower_fn_body(lw: &mut Lowerer, cx: &mut FnCx, body: ExprId) -> R<Block> {
    let block = match &cx.expr(body).kind {
        AK::Block(b) => lower_block(lw, cx, b, cx.ret)?,
        // A generated initializer can be a single expression.
        _ => scope_block(lw, cx, body)?,
    };
    // The parameters (`bind_params`), after the block's own, and the
    // temporaries left.
    let block = super::drops::close(lw, cx, 0, block)?;
    let rest = super::drops::rest(lw, cx, 0)?;
    Ok(super::drops::settle(lw, cx, block, rest))
}

/// Lower a block of the type `want`; a type other than `()` keeps the tail
/// expression as the block value. A block that wants one and ends in a
/// diverging statement that Core does not see as one ([`Block::diverges`]: a
/// `while` of §7) has a value no path reaches, so that Core has one form.
fn lower_block(lw: &mut Lowerer, cx: &mut FnCx, b: &ast::Block, want: CTy) -> R<Block> {
    let (want_value, mark) = (want != Types::UNIT, cx.bound.len());
    let mut stmts = Vec::new();
    // Of each statement, the temporaries left are dropped at its end (U4-2).
    for &s in &b.stmts {
        let (held, root) = (cx.held.len(), std::mem::replace(&mut cx.root, root_of(cx.ast, s)));
        lower_stmt(lw, cx, s, &mut stmts)?;
        cx.root = root;
        super::drops::stmt_end(lw, cx, held, cx.info.diverging.stmt(cx.ast, s), &mut stmts)?;
    }
    let value = match b.tail {
        Some(t) if want_value => Some(Box::new(lower_expr(lw, cx, t)?)),
        Some(t) => {
            let (held, root) = (cx.held.len(), cx.root.replace(t));
            lower_expr_stmt(lw, cx, t, &mut stmts)?;
            cx.root = root;
            super::drops::stmt_end(lw, cx, held, cx.info.diverging.expr(t), &mut stmts)?;
            None
        }
        None => None,
    };
    let block = call::fit_value(Block { stmts, value }, want, &lw.m.tys)?;
    let last = b.stmts.last().filter(|&&s| want_value && cx.info.diverging.stmt(cx.ast, s));
    match last {
        Some(&s) if b.tail.is_none() && !block.diverges() => {
            let msg = lw.msg("unreachable");
            let panic = ExprKind::Panic { msg, origin: PanicOrigin::Panic, shown: Vec::new() };
            let value = Some(Box::new(Expr::new(want, cx.ast.stmt(s).span, panic)));
            super::drops::close(lw, cx, mark, Block { value, ..block })
        }
        _ => super::drops::close(lw, cx, mark, block),
    }
}

/// A block expression in value position: its sema type decides whether it
/// has a value. A backend opens it ([`FnCx::scoped`]).
pub(super) fn lower_block_expr(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId) -> R<Block> {
    cx.scoped(|cx| scope_block(lw, cx, e))
}

fn scope_block(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId) -> R<Block> {
    let ty = lw.core_ty(cx.value_ty(e)?, &cx.args, cx.expr(e).span)?;
    match &cx.expr(e).kind {
        AK::Block(b) => lower_block(lw, cx, b, ty),
        _ => {
            let v = lower_expr(lw, cx, e)?;
            if ty == Types::UNIT {
                let mut stmts = Vec::new();
                push_expr_stmt(v, &mut stmts);
                Ok(Block { stmts, value: None })
            } else {
                Ok(Block { stmts: Vec::new(), value: Some(Box::new(v)) })
            }
        }
    }
}

pub(crate) fn push_expr_stmt(e: Expr, stmts: &mut Vec<Stmt>) {
    match e.kind {
        ExprKind::Block(b) => {
            stmts.extend(b.stmts);
            if let Some(v) = b.value {
                push_expr_stmt(*v, stmts);
            }
        }
        ExprKind::Lit(_) | ExprKind::Local(_) => {}
        _ => stmts.push(stmt(e.span, StmtKind::Expr(e))),
    }
}

// ---------------------------------------------------------------- statements

pub(super) fn bind_let(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    (pat, init): (PatId, ExprId),
    (mut v, how): (Expr, Option<Outcome>),
    out: &mut Vec<Stmt>,
) -> R<()> {
    if let Some(dst) = flow::made_in(lw, cx, (pat, init), &mut v)? {
        return super::build::assign(out, &dst, v);
    }
    bind_irrefutable(lw, cx, pat, (v, how), out)
}

pub(super) fn lower_stmt(lw: &mut Lowerer, cx: &mut FnCx, s: StmtId, out: &mut Vec<Stmt>) -> R<()> {
    let st = cx.ast.stmt(s);
    let span = st.span;
    match &st.kind {
        AS::Let { pat, init, .. } => {
            // Flow clock initializers evaluate the value alone (§11.3).
            if cx.clock_bindings.is_some() {
                return Ok(());
            }
            if let Some(f) = &cx.flow
                && f.info.clocks.stage(*init) == Some(onsa_sema::Clock::Const)
            {
                let stage = f.info.inner_stage(*init);
                if !lw.probes.is_empty() && f.info.guarded_constant(*init) && stage.is_none_or(|s| s == f.now.stage) {
                    let k = f.info.innermost_let(*init).expect("inner constant");
                    f.store_let(lw, cx, f.info.let_at(k), span, out)?;
                }
                if stage == Some(f.now.stage) {
                    push_expr_stmt(lower_expr(lw, cx, *init)?, out);
                } else {
                    flow::walk_work(lw, cx, *init, out)?;
                }
                return Ok(());
            }
            if let Some(f) = &cx.flow
                && f.info.inner_alias(*init)
            {
                return Ok(());
            }
            if let Some(f) = &cx.flow
                && f.info.inner_stage(*init).is_some_and(|s| s != f.now.stage)
            {
                return flow::walk_work(lw, cx, *init, out);
            }
            // One binding takes the value; another pattern is of a head.
            let v = match cx.ast.pat(*pat).kind {
                PatKind::Bind(_) => (lower_expr(lw, cx, *init)?, None),
                _ => expr::lower_head(lw, cx, *init)?,
            };
            let mark = cx.bound.len();
            bind_let(lw, cx, (*pat, *init), v, out)?;
            if let Some(f) = &cx.flow
                && let Some(k) = f.info.innermost_let(*init)
            {
                let l = f.info.let_at(k);
                f.store_let(lw, cx, l, span, out)?;
                flow::save_inner(lw, cx, l, out)?;
            }
            super::drops::let_end(lw, cx, mark, out)
        }
        AS::Var { name, init, .. } => {
            let v = lower_expr(lw, cx, *init)?;
            let l = cx.local_by_span(name.span)?;
            cx.bind(l);
            out.push(stmt(span, StmtKind::Let(l, v)));
            Ok(())
        }
        AS::Assign { target, value } => lower_assign(lw, cx, (*target, *value), out),
        AS::For { pat, moved, iter, body } => lower_for(lw, cx, *pat, (*iter, moved.is_some()), *body, span, out),
        AS::While { cond, body } => {
            let c = cx.scoped(|cx| lower_expr(lw, cx, *cond))?;
            let b = in_loop(cx, |cx| lower_block_expr(lw, cx, *body))?;
            out.push(stmt(span, StmtKind::While(c, b)));
            Ok(())
        }
        AS::Break | AS::Continue => {
            super::drops::exit(lw, cx, (span, true), None, out)?;
            out.push(stmt(span, if matches!(st.kind, AS::Break) { StmtKind::Break(0) } else { StmtKind::Continue(0) }));
            Ok(())
        }
        AS::Return(v) => {
            let e = match v {
                Some(v) => Some(lower_expr(lw, cx, *v)?),
                None => None,
            };
            // `return` leaves the innermost function (S-192): not one that
            // `from_fn` expands in place (N1, `BodyInfo::exits`).
            if cx.inline_depth > 0 {
                return Err(internal(span, "a `return` in an anonymous function `array.from_fn` expands"));
            }
            // `return e` with `e: ()` evaluates `e`, then leaves (R-07):
            // the value is nothing, the effects are not.
            let e = match e {
                Some(e) if e.ty == Types::UNIT => {
                    push_expr_stmt(e, out);
                    None
                }
                e => e,
            };
            let e = super::drops::exit(lw, cx, (span, false), e, out)?;
            out.push(stmt(span, StmtKind::Return(e)));
            Ok(())
        }
        AS::Assert(e) => {
            let shown = cx.info.shown_asserts.get(e).filter(|&&c| !lw.holes.contains(&Hole::Expr(cx.module, c)));
            let (c, shown) = match shown {
                Some(&cmp) => assert_comparison(lw, cx, cmp, out)?,
                None => (lower_expr(lw, cx, *e)?, Vec::new()),
            };
            // The message of a failed `assert` (§11.8, §18.1): `assert <source
            // of the expression>`, made here only (R-183); the interpreter,
            // `onsa test` and C's `panic_messages` all show it as it is. The
            // source of an expression on several lines is as written, its
            // line breaks made LF (a CR LF is one line break, §2.5, as `onsa
            // fmt` makes it; S-284). A lone CR is E0001 (§2.5).
            let src = cx.src(cx.ast.expr(*e).span).replace("\r\n", "\n");
            let msg = lw.msg(&format!("assert {src}"));
            let not = Expr::new(Types::BOOL, span, ExprKind::Unary(UnOp::Not, Box::new(c)));
            let then = Block {
                stmts: vec![stmt(
                    span,
                    StmtKind::Expr(Expr::new(
                        Types::UNIT,
                        span,
                        ExprKind::Panic { msg, origin: PanicOrigin::Assert, shown },
                    )),
                )],
                value: None,
            };
            out.push(stmt(span, StmtKind::If(not, then, Block::default())));
            Ok(())
        }
        AS::Expr(e) => lower_expr_stmt(lw, cx, *e, out),
    }
}

/// Lower the target before the value (§3.5), including when the old
/// value needs dropping ([`super::drops::overwrite`]).
fn lower_assign(lw: &mut Lowerer, cx: &mut FnCx, (target, value): (ExprId, ExprId), out: &mut Vec<Stmt>) -> R<()> {
    if super::drops::overwrite(lw, cx, (target, value), out)? {
        return Ok(());
    }
    let t = lower_expr(lw, cx, target)?;
    let at = cx.expr(target).span;
    let Some(place) = t.as_place() else { return Err(internal(at, "assignment target is not a place")) };
    let v = lower_expr(lw, cx, value)?;
    // The position of an assignment is its target (`xs[i]` of `xs[i] =
    // v`): where its write panics, an index out of range (§18.1,
    // R-185). The value's panics have the value's own positions.
    out.push(stmt(at, StmtKind::Assign(place, v)));
    Ok(())
}

/// The comparison `cmp` of an `assert` that shows its values (§18.1,
/// S-1261), and the two values: each operand lowered and evaluated once, in
/// order (§3.5). An operand not [`repeatable`] (of an effect) is put in a
/// temporary, and so is the left before a right of one when the left may
/// panic, or the right may write what the left reads (a node that writes,
/// [`writes_none`]; a call writes its `inout` arguments only) or take it
/// ([`takes`]); an operand not put in one is read again when the `assert`
/// fails, to the same value, as the comparison passed it without a panic.
fn assert_comparison(lw: &mut Lowerer, cx: &mut FnCx, cmp: ExprId, out: &mut Vec<Stmt>) -> R<(Expr, Vec<Expr>)> {
    let &AK::Binary { op, op_span, lhs, rhs } = &cx.expr(cmp).kind else {
        return Err(internal(cx.expr(cmp).span, "a shown `assert` of no comparison"));
    };
    let mut l = lower_expr(lw, cx, lhs)?;
    let mut r = lower_expr(lw, cx, rhs)?;
    let effect = (!repeatable(&l, &lw.m.tys), !repeatable(&r, &lw.m.tys));
    // Named as `materialize` names (W8-04), of a position that borrows; the
    // left a right that writes may change is copied (an alias would read the
    // write), a local too.
    let mut bind = |cx: &mut FnCx, m: &mut Module, x: Expr, written: bool| {
        if written && x.place_root().is_some() {
            super::build::name_once(cx, (x, None), out, ("__shown", m))
        } else {
            materialize(cx, x, out, "__shown", m)
        }
    };
    let tys = &lw.m.tys;
    // A right that takes a place (`take(move b)`) may take what the left
    // reads: the roots are not compared.
    let written = effect.1 && (!writes_none(&r, tys) || takes(&r));
    if effect.0 || written || effect.1 && !pure(&l, tys) {
        l = bind(cx, &mut lw.m, l, written);
    }
    if effect.1 {
        r = bind(cx, &mut lw.m, r, false);
    }
    let shown = vec![l.clone(), r.clone()];
    let sp = cx.expr(cmp).span;
    let c = expr::comparison(lw, (op, op_span), l, r, sp).map_err(|f| at_hole(f, Hole::Expr(cx.module, cmp)))?;
    Ok((c, shown))
}

/// An expression in statement position: `if` / blocks become statements.
fn lower_expr_stmt(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId, out: &mut Vec<Stmt>) -> R<()> {
    let span = cx.expr(e).span;
    match &cx.expr(e).kind {
        AK::If { cond, then, else_, .. } => {
            let c = lower_expr(lw, cx, *cond)?;
            let t = lower_block_expr(lw, cx, *then)?;
            let el = match else_ {
                Some(el) => lower_block_expr(lw, cx, *el)?,
                None => Block::default(),
            };
            out.push(stmt(span, StmtKind::If(c, drop_value(t), drop_value(el))));
            Ok(())
        }
        AK::Block(b) => {
            let blk = lower_block(lw, cx, b, Types::UNIT)?;
            out.extend(blk.stmts);
            Ok(())
        }
        _ => {
            let v = lower_expr(lw, cx, e)?;
            push_expr_stmt(v, out);
            Ok(())
        }
    }
}

/// The root of the statement `s` (`FnCx::root`): the value of a `let` or a
/// `var`, the expression of an expression statement, without its parentheses.
fn root_of(ast: &Ast, s: StmtId) -> Option<ExprId> {
    match &ast.stmt(s).kind {
        AS::Let { init: e, .. } | AS::Var { init: e, .. } | AS::Expr(e) => Some(*e),
        _ => None,
    }
}

/// `f`, the body of a loop: a `break` or a `continue` in it drops the
/// temporaries named after its start (`FnCx::loops`).
fn in_loop<T>(cx: &mut FnCx, f: impl FnOnce(&mut FnCx) -> T) -> T {
    cx.loops.push(cx.held.len());
    let r = f(cx);
    cx.loops.pop();
    r
}

pub(super) fn drop_value(mut b: Block) -> Block {
    if let Some(v) = b.value.take() {
        push_expr_stmt(*v, &mut b.stmts);
    }
    b
}

fn lower_for(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    pat: PatId,
    (iter, moved): (ExprId, bool),
    body: ExprId,
    span: Span,
    out: &mut Vec<Stmt>,
) -> R<()> {
    if let AK::Range(r) = &cx.expr(iter).kind {
        let r = *r;
        let lo = lower_expr(lw, cx, r.lo)?;
        let hi = lower_expr(lw, cx, r.hi)?;
        let mark = cx.bound.len();
        let var = match &cx.ast.pat(pat).kind {
            PatKind::Bind(_) => {
                let l = cx.pat_local(pat)?;
                cx.bind(l);
                l
            }
            PatKind::Wild => cx.temp("_", lo.ty),
            _ => return Err(internal(span, "range loop pattern")),
        };
        let b = in_loop(cx, |cx| lower_block_expr(lw, cx, body))?;
        let body = super::drops::close(lw, cx, mark, drop_value(b))?;
        let inclusive = r.end == RangeEnd::Included;
        out.push(stmt(span, StmtKind::ForRange { local: var, lo, hi, body, inclusive }));
        return Ok(());
    }
    // Sequence: index loop over a place named once (or a temporary holding
    // the value); of a `move`, the place kept ([`materialize_kept`]), or
    // taken first where the body writes it (R-548).
    let head = expr::lower_head(lw, cx, iter)?;
    let (seq, how) = expr::kept_head(lw, cx, iter, head, out, "__seq");
    let seq = match moved {
        true => materialize_kept(cx, seq, out, "__seq", &mut lw.m),
        false => materialize(cx, seq, out, "__seq", &mut lw.m),
    };
    let len = match *lw.m.tys.kind(seq.ty) {
        // No iteration reads an element of an empty array: a place kept, or
        // one at a literal index, is evaluated here, once, for the checks of
        // its indexes, if it may panic (§3.5, §9.2, R-533). A name checked
        // them already.
        TyKind::Array(_, 0) => {
            if !pure(&seq, &lw.m.tys) {
                out.push(stmt(span, StmtKind::Expr(seq.clone())));
            }
            u32_lit(span, 0)
        }
        TyKind::Array(_, n) => u32_lit(span, n),
        TyKind::Span(_) | TyKind::Buf(_) => Expr::new(
            Types::U32,
            span,
            ExprKind::Prim { prim: Prim::Len, args: vec![Arg { mode: Mode::Borrow, expr: seq.clone() }] },
        ),
        // The checks stop the others (E0200 `Iteration`), and a type lowering
        // does not lower stops the unit first.
        _ => return Err(internal(span, "iteration over a type of no array")),
    };
    let i = cx.temp("__i", Types::U32);
    let (mut stmts, mark) = (Vec::new(), cx.bound.len());
    let mut elem = index(seq.clone(), local_expr(cx, i, span), &lw.m.tys)?;
    // R-612: with neither a binding that takes a part nor a drop point
    // (even at an exit), take the element as a whole. V-11 sees the array
    // consumed even on the edge past the loop. No path leaves the body
    // owing a drop of this temporary (§9.2).
    if cx.info.diverging.expr(body)
        && cx.drops.rests.contains(&iter)
        && lw.m.to_drop(elem.ty)
        && !pat::moves(lw, cx, pat)?
    {
        let t = cx.temp("__discard", elem.ty);
        let place = elem.as_place();
        stmts.push(stmt(span, StmtKind::Let(t, expr::take(&mut lw.m, elem, place, how))));
        elem = local_expr(cx, t, span);
    }
    bind_irrefutable(lw, cx, pat, (elem, how), &mut stmts)?;
    let f = super::drops::Iterated { iter, seq, i };
    cx.fors.push(f.clone());
    let b = in_loop(cx, |cx| lower_block_expr(lw, cx, body));
    cx.fors.pop();
    stmts.extend(drop_value(b?).stmts);
    // The bindings of the pattern, at the end of each iteration.
    let body = super::drops::close(lw, cx, mark, Block { stmts, value: None })?;
    out.push(stmt(span, StmtKind::for_excluded(i, u32_lit(span, 0), len, body)));
    out.extend(super::drops::after_loop(lw, cx, &f, cx.expr(iter).span)?);
    Ok(())
}
