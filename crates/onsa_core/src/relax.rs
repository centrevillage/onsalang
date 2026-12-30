//! Spread the permission of `@fp(relaxed)` to callees for C (§15.5, S-1545).
//! Strict calls keep their original targets.

use crate::ir::*;
use crate::lower::flow::generated_name;
use crate::walk::*;
use std::borrow::Cow;

fn visit(c: ChildMut<'_>, f: &mut dyn FnMut(&mut Expr)) {
    match c {
        ChildMut::Expr(e, ..) => {
            f(e);
            expr_children_mut(e, &mut |c| visit(c, f));
        }
        ChildMut::Block(b, ..) => block_children_mut(b, Role::Read, &mut |p| match p {
            PartMut::Stmt(s) => stmt_children_mut(s, &mut |c| visit(c, f)),
            PartMut::Value(e, r) => visit(ChildMut::Expr(e, Eval::Always, r), f),
        }),
        ChildMut::Place(p, role) => place_children_mut(p, role, &mut |c| visit(c, f)),
    }
}

// A capturing closure can only run within the call (§5.3). A FnRef can escape.
fn callee(e: &mut Expr) -> Option<&mut FnId> {
    match &mut e.kind {
        ExprKind::Call { callee: Callee::Fn(g), .. } | ExprKind::Closure { fn_: g, .. } => Some(g),
        _ => None,
    }
}

// Mark callers backwards from floating-point arithmetic, including cycles.
fn arithmetic(m: &mut Module) -> Vec<bool> {
    let mut marked = vec![false; m.fns.len()];
    let mut callers = vec![Vec::new(); m.fns.len()];
    for (i, def) in m.fns.iter_mut().enumerate() {
        let Some(b) = &mut def.body else { continue };
        visit(ChildMut::Block(b, Scope::Opens, Eval::Always), &mut |e| {
            if let Some(g) = callee(e) {
                callers[g.0 as usize].push(i);
            } else if matches!(e.kind, ExprKind::Binary { op: BinOp::Add | BinOp::Sub | BinOp::Mul, .. })
                && m.tys.is_float(e.ty)
            {
                marked[i] = true;
            }
        });
    }
    let mut work: Vec<_> = (0..marked.len()).filter(|&i| marked[i]).collect();
    while let Some(g) = work.pop() {
        for &f in &callers[g] {
            if !std::mem::replace(&mut marked[f], true) {
                work.push(f);
            }
        }
    }
    marked
}

/// From the annotated functions, redirect calls to one relaxed copy per
/// strict callee that reaches arithmetic. The original IDs stay valid.
pub fn spread(m: &Module) -> Cow<'_, Module> {
    let mut work: Vec<_> = (0..m.fns.len()).filter(|&i| m.fns[i].fp_relaxed).collect();
    if work.is_empty() {
        return Cow::Borrowed(m);
    }
    let mut out = m.clone();
    let marked = arithmetic(&mut out);
    let mut copies = vec![None; m.fns.len()];
    while let Some(i) = work.pop() {
        let Some(mut b) = out.fns[i].body.take() else { continue };
        visit(ChildMut::Block(&mut b, Scope::Opens, Eval::Always), &mut |e| {
            let Some(g) = callee(e) else { return };
            let k = g.0 as usize;
            if marked[k] && !m.fns[k].fp_relaxed {
                *g = *copies[k].get_or_insert_with(|| {
                    let id = FnId(out.fns.len() as u32);
                    let mut copy = m.fns[k].clone();
                    copy.name = generated_name(&copy.name, "relaxed");
                    copy.fp_relaxed = true;
                    work.push(out.fns.len());
                    out.fns.push(copy);
                    id
                });
            }
        });
        out.fns[i].body = Some(b);
    }
    Cow::Owned(out)
}

#[cfg(test)]
mod tests {
    use crate::{tests::core, *};

    fn targets<'a>(m: &'a Module, name: &str) -> Vec<&'a str> {
        let f = m.fns.iter().find(|f| f.name == name).unwrap();
        let mut names = Vec::new();
        walk::walk_block(f.body.as_ref().unwrap(), &mut |e| match e.kind {
            ExprKind::Call { callee: Callee::Fn(g), .. } | ExprKind::Closure { fn_: g, .. } | ExprKind::FnRef(g) => {
                names.push(m.fn_(g).name.as_str());
            }
            _ => {}
        });
        names
    }

    #[test]
    fn relaxed_callers_share_the_recursive_copy() {
        let m = core(
            r#"
fn square(x: F32) -> F32 { x * x }
fn again(x: F32) -> F32 { if x > 1.0 { again(x / 2.0) } else { square(x) } }
fn half(x: F32) -> F32 { x / 2.0 }
pub fn strict(x: F32) -> F32 { again(x) }
@fp(relaxed)
pub fn first(x: F32) -> F32 { again(half(x)) }
@fp(relaxed)
pub fn second(x: F32) -> F32 { again(x) }
"#,
        );
        let c = super::spread(&m);
        assert_eq!(c.fns.len(), m.fns.len() + 2);
        assert!(c.fns[m.fns.len()..].iter().all(|f| f.fp_relaxed));
        assert_eq!(targets(&c, "t.strict"), ["t.again"]);
        assert_eq!(targets(&c, "t.again"), ["t.again", "t.square"]);
        assert_eq!(targets(&c, "t.first"), ["t.half", "t.again.__relaxed"]);
        assert_eq!(targets(&c, "t.second"), ["t.again.__relaxed"]);
        assert_eq!(targets(&c, "t.again.__relaxed"), ["t.again.__relaxed", "t.square.__relaxed"]);
    }

    #[test]
    fn only_capturing_closures_follow_the_relaxed_caller() {
        let m = core(
            r#"
fn square(x: F64) -> F64 { x * x }
fn apply(f: fn!(F64) -> F64, x: F64) -> F64 { f.(x) }
@fp(relaxed)
pub fn run(x: F64) -> F64 {
  let y = apply(square, x)
  apply(fn(v) { v - y }, x)
}
"#,
        );
        let c = super::spread(&m);
        assert_eq!(c.fns.len(), m.fns.len() + 1);
        assert_eq!(targets(&c, "t.run"), ["t.apply", "t.square", "t.apply", "t.run.__fn_0.__relaxed"]);
    }
}
