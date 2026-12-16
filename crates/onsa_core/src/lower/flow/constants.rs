//! Constants of one flow (§11.3). The plan gives their names' order.
//! A delayed read may precede the let it reads, so make all the lets
//! first. Each let itself reads earlier lets only.

use super::*;
use onsa_sema::flow::Cond;

pub(in crate::lower) fn read(lw: &Lowerer, flow: DefId, e: ExprId, span: Span) -> Option<Expr> {
    let &id = lw.clock_consts.get(&(flow, e))?;
    Some(Expr::new(lw.m.const_(id).ty, span, ExprKind::Const(id)))
}

pub(super) fn lower<'a>(lw: &mut Lowerer<'a>, flow: DefId, info: &'a FlowInfo, base: &str) -> R<()> {
    let entries = info.konsts.iter().enumerate().filter(|(_, k)| k.cond == Cond::None);
    if entries.clone().next().is_none() {
        return Ok(());
    }
    let context = |lw: &mut Lowerer<'a>, ty| FnCx::new(lw, flow, Vec::new(), &info.body, Ret::Clock(ty));
    let mut cx = context(lw, Types::UNIT)?;
    let lets = entries.clone().filter(|(_, k)| k.binding.is_some());
    for (n, k) in lets.chain(entries.filter(|(_, k)| k.binding.is_none())) {
        let e = k.expr;
        let key = (flow, k.choice.as_ref().map_or(e, |c| c.0));
        // S-67: an item retried with a hole keeps all completed entries.
        let done = match &k.choice {
            Some((_, _, reads)) => reads.first().is_some_and(|b| lw.clock_locals.contains_key(&(flow, b.0))),
            None => lw.clock_consts.contains_key(&key),
        };
        if done {
            continue;
        }
        let span = cx.ast.expr(e).span;
        let ty = if let Some((_, _, reads)) = &k.choice {
            let mut parts = Vec::with_capacity(reads.len());
            for b in reads {
                parts.push(lw.core_ty(info.body.locals[b.0 as usize].ty, &[], span)?);
            }
            if let [t] = parts.as_slice() { *t } else { lw.ty(TyKind::Tuple(parts.into())) }
        } else {
            lw.core_ty(cx.value_ty(e)?, &[], span)?
        };
        let name = generated_name(base, &format!("k{n}"));
        cx.ret = ty;
        cx.placeholder = false;
        let trial = if k.choice.is_none() { lw.try_initializer(&mut cx, e)? } else { None };
        let init = match trial {
            Some(v) => ConstInit::Expr(v),
            None => {
                let g = match lw.clock_inits.get(&key) {
                    Some(&g) => g,
                    None => {
                        let g = lw.empty_init(&name, span);
                        lw.clock_inits.insert(key, g);
                        g
                    }
                };
                lw.init_body(
                    g,
                    ty,
                    |lw| context(lw, ty),
                    |lw, cx| {
                        let Some((m, upto, ref reads)) = k.choice else {
                            return super::super::body::lower_fn_body(lw, cx, e);
                        };
                        let mut stmts = Vec::new();
                        let pick = branches::Pick { upto, eval: upto, write: false };
                        branches::choose(lw, cx, m, pick, branches::At::Clock(reads), &mut stmts)?;
                        let slots = cx.clock_bindings.as_ref().unwrap();
                        let mut parts = Vec::with_capacity(reads.len());
                        for b in reads {
                            let slot = slots.get(&b.0).ok_or_else(|| internal(span, "missing clock binding"))?;
                            parts.push(local_expr(cx, *slot, span));
                        }
                        let value = if parts.len() == 1 {
                            parts.remove(0)
                        } else {
                            Expr::new(ty, span, ExprKind::Tuple(parts))
                        };
                        Ok(Block { stmts, value: Some(Box::new(value)) })
                    },
                )?;
                ConstInit::Fn(g)
            }
        };
        if !cx.locals.is_empty() {
            cx = context(lw, Types::UNIT)?;
        }
        let id = ConstId(lw.m.consts.len() as u32);
        let mut entry = ConstDef::new(name, ty, span, flow, init);
        entry.kind = ConstKind::Clock;
        lw.m.consts.push(entry);
        let value = Expr::new(ty, span, ExprKind::Const(id));
        if let Some((_, _, reads)) = &k.choice {
            // The choice supplies bindings, never the value of the match itself.
            for (i, b) in reads.iter().enumerate() {
                let part = if reads.len() == 1 { value.clone() } else { field(lw, value.clone(), i as u32)? };
                lw.clock_locals.insert((flow, b.0), part);
            }
            continue;
        }
        if let Some(i) = k.binding {
            super::super::body::bind_clock(lw, &mut cx, info.lets[i].pat, value)?;
        }
        lw.clock_consts.insert(key, id);
    }
    Ok(())
}
