//! Generated structural equality (`==` on aggregates): one `__eq.<type>`
//! function per type, so backends only compare scalars; and the list the
//! functions lowering makes of a type are made by ([`cmp_fn`]), of `__ord`
//! and `__drop` too.

use std::collections::{HashMap, VecDeque};

use onsa_diag::Span;

use super::body::push_expr_stmt;
use super::build::balanced;
use super::{Lowerer, R, internal};
use crate::ir::*;

/// A function lowering makes of a type: to compare two values of it,
/// borrowed, `__eq.<T>` (`==`, a `Bool`) or `__ord.<T>` (their order, a
/// `U8`, [`super::ord`]); to drop one, taken, `__drop.<T>` ([`super::drop`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Made {
    Eq,
    Ord,
    Drop,
}

/// The functions of [`Made`] of each type, and those whose bodies are still
/// to make.
#[derive(Default)]
pub(crate) struct CmpFns {
    eq: HashMap<CTy, FnId>,
    ord: HashMap<CTy, FnId>,
    drop: HashMap<CTy, FnId>,
    /// While the bodies are made ([`cmp_fn`]): the functions whose bodies are
    /// not made yet, in the order they were asked for.
    todo: Option<VecDeque<(Made, FnId, CTy, Span)>>,
}

/// The function of `made` on `ty`, asked for at `span`: of its table, or made
/// here. Its body asks for the functions of the parts of `ty`, which are put
/// on the list of the bodies to make, not made within it, so that a chain of
/// declarations takes no stack of Rust (R-319): the functions are in the
/// order they are first asked for, and each body is made once. O(the parts
/// of the types compared).
pub(crate) fn cmp_fn(lw: &mut Lowerer, made: Made, ty: CTy, span: Span) -> R<FnId> {
    let table = match made {
        Made::Eq => &mut lw.cmp_fns.eq,
        Made::Ord => &mut lw.cmp_fns.ord,
        Made::Drop => &mut lw.cmp_fns.drop,
    };
    if let Some(&id) = table.get(&ty) {
        return Ok(id);
    }
    let id = FnId(lw.m.fns.len() as u32);
    table.insert(ty, id);
    let (prefix, ret) = match made {
        Made::Eq => ("eq", Types::BOOL),
        Made::Ord => ("ord", Types::int(IntKind::U8)),
        Made::Drop => ("drop", Types::UNIT),
    };
    // Two values borrowed to compare, one taken to drop.
    let (names, mode): (&[&str], _) = match made {
        Made::Eq | Made::Ord => (&["a", "b"], Mode::Borrow),
        Made::Drop => (&["x"], Mode::Move),
    };
    let params = (0..names.len()).map(|i| Param { local: LocalId(i as u32), mode, ty }).collect();
    let locals = names.iter().map(|&n| Local::value(n, ty)).collect();
    lw.m.fns.push(FnDef {
        name: format!("{}{prefix}.{}", crate::names::GEN, lw.mangle(ty)),
        params,
        ret,
        sret: false,
        // A drop frees what it drops, so it is no rt function (V-06).
        rt: !matches!(made, Made::Drop),
        locals,
        body: None,
        span,
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        env: 0,
        wrapper: false,
        ret_local: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    if let Some(todo) = &mut lw.cmp_fns.todo {
        todo.push_back((made, id, ty, span));
        return Ok(id);
    }
    lw.cmp_fns.todo = Some(VecDeque::from([(made, id, ty, span)]));
    let r = make_bodies(lw);
    lw.cmp_fns.todo = None;
    r.map(|()| id)
}

/// Make the bodies of the list of [`CmpFns`], the first asked for first,
/// until none is left.
fn make_bodies(lw: &mut Lowerer) -> R<()> {
    while let Some((made, id, ty, span)) = lw.cmp_fns.todo.as_mut().and_then(VecDeque::pop_front) {
        let mut locals = std::mem::take(&mut lw.m.fns[id.0 as usize].locals);
        let a = Expr::new(ty, span, ExprKind::Local(LocalId(0)));
        let b = Expr::new(ty, span, ExprKind::Local(LocalId(1)));
        let body = match made {
            Made::Eq => eq_body(lw, &mut locals, ty, a, b, span)?,
            Made::Ord => super::ord::ord_body(lw, &mut locals, ty, a, b, span)?,
            Made::Drop => super::drop::drop_body(lw, &mut locals, ty, span)?,
        };
        let f = &mut lw.m.fns[id.0 as usize];
        f.locals = locals;
        f.body = Some(body);
    }
    Ok(())
}

/// Whether [`compare`] takes values of `ty`: the scalars and `()`; an
/// aggregate is compared by its eq fn.
pub(crate) fn compared_directly(ty: CTy, tys: &Types) -> bool {
    tys.is_scalar(ty) || ty == Types::UNIT
}

/// `l op r` of values that [`compared_directly`] takes. The one value of
/// `()` equals itself: its operands are evaluated, the left one first, and
/// the result is a constant, so the backends compare scalars only (§6.4,
/// §3.5, R-415).
pub(crate) fn compare(op: CmpOp, l: Expr, r: Expr, span: Span) -> R<Expr> {
    if l.ty != Types::UNIT {
        return Ok(Expr::new(Types::BOOL, span, ExprKind::Cmp { op, lhs: Box::new(l), rhs: Box::new(r) }));
    }
    let equal = match op {
        CmpOp::Eq => true,
        CmpOp::Ne => false,
        _ => return Err(internal(span, "ordering on ()")),
    };
    let mut stmts = Vec::new();
    push_expr_stmt(l, &mut stmts);
    push_expr_stmt(r, &mut stmts);
    let value = Expr::new(Types::BOOL, span, ExprKind::Lit(Lit::Bool(equal)));
    Ok(Expr::new(Types::BOOL, span, ExprKind::Block(Block { stmts, value: Some(Box::new(value)) })))
}

/// `a == b` as an expression (scalars compare, aggregates call their eq fn),
/// at `span`; `at`: where the eq fn of the type is asked for (the operator).
pub(super) fn eq_expr(lw: &mut Lowerer, a: Expr, b: Expr, span: Span, at: Span) -> R<Expr> {
    if compared_directly(a.ty, &lw.m.tys) {
        return compare(CmpOp::Eq, a, b, span);
    }
    let f = cmp_fn(lw, Made::Eq, a.ty, at)?;
    Ok(Expr::new(
        Types::BOOL,
        span,
        ExprKind::Call {
            callee: Callee::Fn(f),
            args: vec![Arg { mode: Mode::Borrow, expr: a }, Arg { mode: Mode::Borrow, expr: b }],
        },
    ))
}

fn and_all(xs: Vec<Expr>, span: Span) -> Expr {
    balanced(LogicOp::And, xs, span).unwrap_or_else(|| Expr::new(Types::BOOL, span, ExprKind::Lit(Lit::Bool(true))))
}

fn eq_body(lw: &mut Lowerer, locals: &mut Vec<Local>, ty: CTy, a: Expr, b: Expr, span: Span) -> R<Block> {
    let field =
        |base: &Expr, i: u32, t: CTy| Expr::new(t, span, ExprKind::Field { base: Box::new(base.clone()), index: i });
    match lw.m.tys.kind(ty).clone() {
        TyKind::Struct(id) => {
            let mut parts = Vec::new();
            for i in 0..lw.struct_fields(id).len() {
                let t = lw.struct_fields(id)[i].1;
                parts.push(eq_expr(lw, field(&a, i as u32, t), field(&b, i as u32, t), span, span)?);
            }
            Ok(Block { stmts: Vec::new(), value: Some(Box::new(and_all(parts, span))) })
        }
        TyKind::Tuple(ts) => {
            let mut parts = Vec::new();
            for (i, &t) in ts.iter().enumerate() {
                parts.push(eq_expr(lw, field(&a, i as u32, t), field(&b, i as u32, t), span, span)?);
            }
            Ok(Block { stmts: Vec::new(), value: Some(Box::new(and_all(parts, span))) })
        }
        TyKind::Array(elem, n) => {
            let i = LocalId(locals.len() as u32);
            locals.push(Local::value("i", Types::U32));
            let li = Expr::new(Types::U32, span, ExprKind::Local(i));
            let ea = Expr::new(
                elem,
                span,
                ExprKind::Index { base: Box::new(a), index: Box::new(li.clone()), bounds: Bounds::Checked },
            );
            let eb = Expr::new(
                elem,
                span,
                ExprKind::Index { base: Box::new(b), index: Box::new(li), bounds: Bounds::Checked },
            );
            let test = eq_expr(lw, ea, eb, span, span)?;
            let not = Expr::new(Types::BOOL, span, ExprKind::Unary(UnOp::Not, Box::new(test)));
            let ret_false = Block {
                stmts: vec![Stmt {
                    span,
                    kind: StmtKind::Return(Some(Expr::new(Types::BOOL, span, ExprKind::Lit(Lit::Bool(false))))),
                }],
                value: None,
            };
            let body =
                Block { stmts: vec![Stmt { span, kind: StmtKind::If(not, ret_false, Block::default()) }], value: None };
            let lo = Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(0)));
            let hi = Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(n as i128)));
            Ok(Block {
                stmts: vec![Stmt { span, kind: StmtKind::for_excluded(i, lo, hi, body) }],
                value: Some(Box::new(Expr::new(Types::BOOL, span, ExprKind::Lit(Lit::Bool(true))))),
            })
        }
        TyKind::Enum(id) => {
            let variants = lw.enum_variants(id);
            let tag_ty = Types::int(crate::layout::tag_kind(variants.len()));
            let ta = Expr::new(tag_ty, span, ExprKind::Tag(Box::new(a.clone())));
            let tb = Expr::new(tag_ty, span, ExprKind::Tag(Box::new(b.clone())));
            let tags_differ =
                Expr::new(Types::BOOL, span, ExprKind::Cmp { op: CmpOp::Ne, lhs: Box::new(ta), rhs: Box::new(tb) });
            let ret_false = Block {
                stmts: vec![Stmt {
                    span,
                    kind: StmtKind::Return(Some(Expr::new(Types::BOOL, span, ExprKind::Lit(Lit::Bool(false))))),
                }],
                value: None,
            };
            let mut arms = Vec::new();
            for (tag, (_, fields)) in variants.iter().enumerate() {
                let mut parts = Vec::new();
                for (i, &t) in fields.iter().enumerate() {
                    let pa = Expr::new(
                        t,
                        span,
                        ExprKind::Payload { base: Box::new(a.clone()), tag: tag as u32, index: i as u32 },
                    );
                    let pb = Expr::new(
                        t,
                        span,
                        ExprKind::Payload { base: Box::new(b.clone()), tag: tag as u32, index: i as u32 },
                    );
                    parts.push(eq_expr(lw, pa, pb, span, span)?);
                }
                arms.push((tag as u32, Block { stmts: Vec::new(), value: Some(Box::new(and_all(parts, span))) }));
            }
            let sw = Expr::new(Types::BOOL, span, ExprKind::Switch { scrutinee: Box::new(a), arms, default: None });
            Ok(Block {
                stmts: vec![Stmt { span, kind: StmtKind::If(tags_differ, ret_false, Block::default()) }],
                value: Some(Box::new(sw)),
            })
        }
        // `Span`, `Buf` and a function type are not `PartialEq` (E0401, E0416).
        _ => Err(internal(span, "equality on a type of no `PartialEq`")),
    }
}
