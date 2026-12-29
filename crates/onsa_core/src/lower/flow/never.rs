//! Whether a branch is never taken (§11.5, S-1555, `FlowInfo::folds`): a
//! constant of each fold ([`ConstInit::Fold`]) that a part or a constant in
//! its arguments reads, and the work of the `init` and the `param` of a part
//! and its `reset` under it ([`wrap`]). The stages of the ticks and the
//! events need none: a branch never taken is never chosen.

use onsa_sema::flow::Never;

use super::super::body::arm_test;
use super::super::build::{bool_lit, name_once};
use super::constants::{clock_init, context};
use super::*;

/// The constant of the fold `root` of the flow `flow`, made once, with those
/// of the folds it reads first: of a leaf the constant the flow reads for it,
/// else one of its value ([`leaf`]). Linear in the nodes of the folds made.
pub(super) fn constant<'a>(
    lw: &mut Lowerer<'a>,
    cx: &mut FnCx<'a>,
    (flow, info, base): (DefId, &'a FlowInfo, &str),
    root: u32,
    span: Span,
) -> R<ConstId> {
    let nodes = &info.folds.nodes;
    let mut todo = vec![(root, false)];
    while let Some((r, ready)) = todo.pop() {
        if lw.never_consts.contains_key(&(flow, r)) {
            continue;
        }
        // Its own nodes, to those of another fold: each before those that read it.
        // Nested arm bodies may read the same folded object more than once.
        let mut seen = HashSet::new();
        let mut own = vec![r];
        let mut i = 0;
        while let Some(&x) = own.get(i) {
            i += 1;
            if !seen.insert(x) {
                continue;
            }
            match nodes[x as usize] {
                Never::Not(a) => own.push(a),
                Never::And(a, b) | Never::Or(a, b) => own.extend([a, b]),
                Never::Leaf(_) | Never::Arm(..) | Never::Fold(_) | Never::Unknown => {}
            }
        }
        own.sort_unstable();
        own.dedup();
        if !ready {
            todo.push((r, true));
            todo.extend(own.iter().filter_map(|&x| match nodes[x as usize] {
                Never::Fold(t) => Some((t, false)),
                _ => None,
            }));
            continue;
        }
        let at = |x: u32| own.binary_search(&x).map_or(0, |i| i as u32);
        let mut fold = Vec::with_capacity(own.len());
        for &x in &own {
            if let Some(&id) = lw.never_leaves.get(&(flow, x)) {
                fold.push(FoldNode::Leaf(id));
                continue;
            }
            let node = match nodes[x as usize] {
                Never::Leaf(e) => FoldNode::Leaf(leaf(lw, cx, (flow, info, base), x, e)?),
                Never::Arm(h, j, e) => FoldNode::Leaf(arm(lw, cx.ast, (flow, info, base), (x, h, j as usize), e)?),
                Never::Fold(t) => FoldNode::Leaf(lw.never_consts[&(flow, t)]),
                Never::Not(a) => FoldNode::Not(at(a)),
                Never::And(a, b) => FoldNode::And(at(a), at(b)),
                Never::Or(a, b) => FoldNode::Or(at(a), at(b)),
                Never::Unknown => FoldNode::Unknown,
            };
            if let FoldNode::Leaf(id) = node
                && !matches!(nodes[x as usize], Never::Fold(_))
            {
                lw.never_leaves.insert((flow, x), id);
            }
            fold.push(node);
        }
        let name = generated_name(base, &format!("never{r}"));
        // A leaf may read just part of the surrounding indices. Keep their union.
        let mut dims = Vec::new();
        for n in &fold {
            if let FoldNode::Leaf(id) = n {
                dims.extend_from_slice(&lw.m.const_(*id).replicas);
            }
        }
        dims.sort_unstable_by_key(|r| r.var.0);
        dims.dedup_by_key(|r| r.var);
        let mut c = ConstDef::new(name, Types::BOOL, span, flow, ConstInit::Fold(fold));
        replicas::table(lw, &mut c, dims);
        let id = push(lw, c, false);
        lw.never_consts.insert((flow, r), id);
    }
    Ok(lw.never_consts[&(flow, root)])
}

fn clock(lw: &Lowerer, flow: DefId, e: ExprId, span: Span) -> R<ConstId> {
    lw.clock_consts.get(&(flow, e, 0)).copied().ok_or_else(|| internal(span, "a fold before its clock constant"))
}

/// Indices of a synthetic leaf (a bare index or part of a returned condition).
fn indices(info: &FlowInfo, ast: &onsa_syntax::ast::Ast, e: ExprId) -> R<Vec<Replica>> {
    let pars: Vec<_> =
        info.nodes.iter().filter(|n| matches!(n.kind, PlanKind::Par { .. })).map(|n| info.node_of[&n.expr]).collect();
    let used = info.replicas(ast, &pars, std::iter::once(e));
    replicas::dimensions(info, &used, ast.expr(e).span)
}

/// The constant of the leaf `e`, the node `x` (S-1569 (1)): the one the flow
/// reads for it, or a value needing at most replica indices. A skipped or deferred
/// constant is unknown to the fold (S-1564).
fn leaf<'a>(
    lw: &mut Lowerer<'a>,
    cx: &mut FnCx<'a>,
    (flow, info, base): (DefId, &'a FlowInfo, &str),
    x: u32,
    (e, k): (ExprId, Option<usize>),
) -> R<ConstId> {
    let span = cx.ast.expr(e).span;
    if k.is_some() {
        return clock(lw, flow, e, span);
    }
    let name = generated_name(base, &format!("leaf{x}"));
    (cx.ret, cx.placeholder) = (Types::BOOL, false);
    let dims = indices(info, cx.ast, e)?;
    let trial = if dims.is_empty() { lw.try_initializer(cx, e)? } else { None };
    let init = match trial {
        Some(Expr { kind: ExprKind::Const(id) | ExprKind::ConstOnPath(id), .. }) => return Ok(id),
        Some(v @ Expr { kind: ExprKind::Lit(_) | ExprKind::Field { .. }, .. }) => ConstInit::Expr(v),
        _ => {
            let g = clock_init(lw, (flow, e, usize::MAX), &name, span);
            lw.init_body(
                g,
                Types::BOOL,
                &dims,
                |lw| context(lw, flow, info, Types::BOOL),
                |lw, cx| super::super::body::lower_fn_body(lw, cx, e),
            )?;
            ConstInit::Fn(g)
        }
    };
    if !cx.locals.is_empty() {
        *cx = context(lw, flow, info, Types::UNIT)?;
    }
    let mut c = ConstDef::new(name, Types::BOOL, span, flow, init);
    replicas::table(lw, &mut c, dims);
    Ok(push(lw, c, true))
}

/// The constant that the pattern of the arm `j` of the `match` `h` matches
/// its constant object, the node `x`; a panic of the object is deferred.
fn arm<'a>(
    lw: &mut Lowerer<'a>,
    ast: &'a onsa_syntax::ast::Ast,
    (flow, info, base): (DefId, &'a FlowInfo, &str),
    (x, h, j): (u32, ExprId, usize),
    (e, k): (ExprId, Option<usize>),
) -> R<ConstId> {
    let span = ast.expr(h).span;
    let onsa_syntax::ast::ExprKind::Match { arms, .. } = &ast.expr(h).kind else {
        return Err(internal(span, "an arm of no match"));
    };
    let name = generated_name(base, &format!("leaf{x}"));
    let g = clock_init(lw, (flow, h, usize::MAX - 1 - j), &name, span);
    let dims = match k {
        Some(i) => replicas::dimensions(info, &info.konsts[i].pars, span)?,
        None => indices(info, ast, e)?,
    };
    let body = |lw: &mut Lowerer<'a>, cx: &mut FnCx<'a>| {
        let mut stmts = if let Some(i) = k {
            clock(lw, flow, e, ast.expr(e).span)?;
            super::constants::path(lw, cx, info, &info.konsts[i], None)?.stmts
        } else {
            Vec::new()
        };
        let value = lower_expr(lw, cx, e)?;
        let place = name_once(cx, (value, None), &mut stmts, ("__match", &mut lw.m));
        let test = arm_test(lw, cx, arms[j].pat, &place)?.0.unwrap_or_else(|| bool_lit(span, true));
        Ok(Block { stmts, value: Some(Box::new(test)) })
    };
    lw.init_body(g, Types::BOOL, &dims, |lw| context(lw, flow, info, Types::BOOL), body)?;
    let mut c = ConstDef::new(name, Types::BOOL, span, flow, ConstInit::Fn(g));
    replicas::table(lw, &mut c, dims);
    Ok(push(lw, c, true))
}

fn push(lw: &mut Lowerer, mut c: ConstDef, on_path: bool) -> ConstId {
    (c.kind, c.on_path) = (ConstKind::Clock, on_path);
    lw.m.consts.push(c);
    ConstId(lw.m.consts.len() as u32 - 1)
}

/// The read of the fold of the part or the constant `e`, none of one in no
/// branch a leaf folds.
pub(super) fn read(lw: &mut Lowerer, cx: &FnCx, info: &FlowInfo, e: ExprId, span: Span) -> R<Option<Expr>> {
    let Some(r) = info.never_of(e) else { return Ok(None) };
    let &id = lw.never_consts.get(&(cx.def, r)).ok_or_else(|| internal(span, "a fold of a branch with no constant"))?;
    // A constant can lack indices of the fold. Skip its shared value
    // only where every replica along those indices is known never taken.
    let mut guard = id;
    if let Some(bindings) = &cx.clock_bindings {
        let fold = lw.m.const_(id);
        let mut dims = Vec::new();
        let mut axes = Vec::new();
        for d in &fold.replicas {
            axes.push(bindings.contains_key(&d.var.0).then(|| {
                dims.push(d.clone());
                dims.len() - 1
            }));
        }
        if dims.len() < axes.len() {
            let name = generated_name(&fold.name, &format!("all{}", lw.m.consts.len()));
            let mut c = ConstDef::new(name, Types::BOOL, span, cx.def, ConstInit::All(id, axes));
            replicas::table(lw, &mut c, dims);
            guard = push(lw, c, false);
        }
    }
    replicas::read_id(&lw.m, cx, guard, span).map(Some)
}

/// `stmts`, the work of the part `e`, into `out`: where its fold is `true`,
/// none of it (`if never {} else { stmts }`).
pub(super) fn wrap(lw: &mut Lowerer, cx: &FnCx, e: ExprId, mut stmts: Vec<Stmt>, out: &mut Vec<Stmt>) -> R<()> {
    let span = cx.ast.expr(e).span;
    let info = cx.flow.as_ref().ok_or_else(|| internal(span, "a part outside a flow"))?.info;
    match read(lw, cx, info, e, span)? {
        Some(never) if !stmts.is_empty() => {
            out.push(stmt(span, StmtKind::If(never, Block::default(), Block { stmts, value: None })))
        }
        _ => out.append(&mut stmts),
    }
    Ok(())
}
