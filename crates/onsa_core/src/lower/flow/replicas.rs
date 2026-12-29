//! Clock constants indexed by the replicas of enclosing pars (§11.3).
use super::super::build::balanced;
use super::*;

pub(super) fn dimensions(info: &FlowInfo, pars: &[NodeId], span: Span) -> R<Vec<Replica>> {
    pars.iter()
        .map(|&p| {
            let (var, from, count) = generated::range(info, p, span)?;
            let name = info.body.locals[var.0 as usize].name.clone();
            Ok(Replica { var, name, from, count })
        })
        .collect()
}

pub(super) fn table(lw: &mut Lowerer, entry: &mut ConstDef, replicas: Vec<Replica>) {
    for r in replicas.iter().rev() {
        entry.ty = lw.ty(TyKind::Array(entry.ty, r.count));
    }
    entry.replicas = replicas;
}

pub(super) fn needs_resolution(c: &ConstDef) -> bool {
    c.on_path || !c.replicas.is_empty()
}

pub(super) fn read_id(m: &Module, cx: &FnCx, id: ConstId, span: Span) -> R<Expr> {
    let c = m.const_(id);
    let kind = if needs_resolution(c) { ExprKind::ConstOnPath(id) } else { ExprKind::Const(id) };
    let mut value = Expr::new(c.ty, span, kind);
    for r in &c.replicas {
        value = index(value, generated::var_index(cx, r.var, r.from, span), &m.tys)?;
    }
    Ok(value)
}

/// Resolve exactly the table dimensions. A further index reads an array
/// element of the result, and stays outside the guards.
pub(super) fn resolve(e: &mut Expr, defs: &[ConstDef], holes: &ReplicaHoles, unreachable: MsgId) -> bool {
    let Some(id) = e.replica(defs) else { return false };
    let c = &defs[id.0 as usize];
    let mut indices = Vec::new();
    let mut root = &mut *e;
    for _ in &c.replicas {
        let ExprKind::Index { base, index, .. } = &mut root.kind else { unreachable!() };
        indices.push((**index).clone());
        root = base;
    }
    root.kind = ExprKind::Const(id);
    let panic = |msg, origin| ExprKind::Panic { msg, origin, shown: Vec::new() };
    if c.skipped() {
        e.kind = panic(unreachable, PanicOrigin::Panic);
    }
    let Some(holes) = holes.get(&id) else { return true };
    let mut guards = holes.iter().filter_map(|(at, hole)| {
        let d = hole.as_ref()?;
        let tests = indices.iter().rev().zip(at).map(|(x, &i)| cmp(CmpOp::Eq, x.clone(), u32_lit(e.span, i))).collect();
        let cond = balanced(LogicOp::And, tests, e.span).expect("nonempty replica indices");
        Some((cond, d))
    });
    // The read already stands at a root (order::tree). Use a normal
    // IfExpr there and keep any further guards flat in its else arm.
    let Some((cond, first)) = guards.next() else { return true };
    let fail = Expr::new(e.ty, first.at, panic(first.msg, first.origin));
    let then = Block { stmts: Vec::new(), value: Some(Box::new(fail)) };
    let mut stmts = Vec::new();
    for (cond, d) in guards {
        let fail = Expr::new(Types::UNIT, d.at, panic(d.msg, d.origin));
        let then = Block { stmts: vec![stmt(d.at, StmtKind::Expr(fail))], value: None };
        stmts.push(stmt(d.at, StmtKind::If(cond, then, Block::default())));
    }
    let else_ = Block { stmts, value: Some(Box::new(e.clone())) };
    e.kind = ExprKind::IfExpr { cond: Box::new(cond), then, else_ };
    true
}
