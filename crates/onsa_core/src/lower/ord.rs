//! Generated order (`<` `<=` `>` `>=` on aggregates, §6.3, §6.4): one
//! `__ord.<type>` function per type (made by [`cmp_fn`]), whose `U8` is the
//! order of its two values, so backends only compare scalars. One function
//! serves the four operators, so that the order of a type is decided in one
//! place (D-15).
//!
//! A tuple, an array and a struct are compared from the first part (of a
//! struct, the first field declared), an enum by its variants in the order
//! they are declared and, of the same variant, by its fields: the first pair
//! of parts that is not equal decides, and when it is unordered (a NaN of a
//! float) so are the values, and the four operators are false (§6.3).
//!
//! The body is a list of statements, one early `Return` for each part, not a
//! nest of `if`s: its depth does not grow with the number of parts (V-22).

use onsa_diag::Span;

use super::eq::{Made, cmp_fn, compared_directly};
use super::{Lowerer, R, internal};
use crate::ir::*;

/// The orders of two values, the values of a `__ord` function.
pub(super) const LESS: u8 = 0;
pub(super) const EQUAL: u8 = 1;
pub(super) const GREATER: u8 = 2;
/// Neither less, equal nor greater: of a NaN of a float.
pub(super) const UNORDERED: u8 = 3;

fn u8_ty() -> CTy {
    Types::int(IntKind::U8)
}

fn order(n: u8, span: Span) -> Expr {
    Expr::new(u8_ty(), span, ExprKind::Lit(Lit::Int(n as i128)))
}

fn cmp(op: CmpOp, l: Expr, r: Expr, span: Span) -> Expr {
    Expr::new(Types::BOOL, span, ExprKind::Cmp { op, lhs: Box::new(l), rhs: Box::new(r) })
}

fn value(e: Expr) -> Block {
    Block { stmts: Vec::new(), value: Some(Box::new(e)) }
}

/// `op` (`<` `<=` `>` `>=`) of two values whose order is `o`, a `U8` of
/// [`ord_expr`], read once: `<` is [`LESS`], `<=` [`LESS`] or [`EQUAL`], `>`
/// [`GREATER`], `>=` [`EQUAL`] or [`GREATER`]; [`UNORDERED`] is none.
pub(super) fn ordering(op: CmpOp, o: Expr, span: Span) -> R<Expr> {
    Ok(match op {
        CmpOp::Lt => cmp(CmpOp::Eq, o, order(LESS, span), span),
        CmpOp::Le => cmp(CmpOp::Le, o, order(EQUAL, span), span),
        CmpOp::Gt => cmp(CmpOp::Eq, o, order(GREATER, span), span),
        // `o -% 1` is 0 or 1 of EQUAL and GREATER alone (LESS wraps to 255).
        CmpOp::Ge => {
            let one = order(1, span);
            let shifted = Expr::new(
                u8_ty(),
                span,
                ExprKind::Binary { op: BinOp::Sub, overflow: Overflow::Wrap, lhs: Box::new(o), rhs: Box::new(one) },
            );
            cmp(CmpOp::Le, shifted, order(1, span), span)
        }
        CmpOp::Eq | CmpOp::Ne => return Err(internal(span, "an equality as an order")),
    })
}

/// The order of `a` and `b` (a `U8`, [`LESS`] to [`UNORDERED`]), at `span`;
/// `at`: where the `__ord` of their type is asked for. Scalars are compared
/// by `Cmp`, an aggregate by its `__ord`.
pub(super) fn ord_expr(lw: &mut Lowerer, a: Expr, b: Expr, span: Span, at: Span) -> R<Expr> {
    if compared_directly(a.ty, &lw.m.tys) {
        // `Bool` and `()` are not `PartialOrd` (§6.3, E0401).
        if a.ty == Types::UNIT || a.ty == Types::BOOL {
            return Err(internal(span, "an order on a type of no `PartialOrd`"));
        }
        // Less, else greater, else equal, else unordered: of a constant depth.
        let pick = |op: CmpOp, n: u8, else_: Expr| {
            let cond = cmp(op, a.clone(), b.clone(), span);
            Expr::new(
                u8_ty(),
                span,
                ExprKind::IfExpr { cond: Box::new(cond), then: value(order(n, span)), else_: value(else_) },
            )
        };
        let equal = pick(CmpOp::Eq, EQUAL, order(UNORDERED, span));
        return Ok(pick(CmpOp::Lt, LESS, pick(CmpOp::Gt, GREATER, equal)));
    }
    let f = cmp_fn(lw, Made::Ord, a.ty, at)?;
    Ok(Expr::new(
        u8_ty(),
        span,
        ExprKind::Call {
            callee: Callee::Fn(f),
            args: vec![Arg { mode: Mode::Borrow, expr: a }, Arg { mode: Mode::Borrow, expr: b }],
        },
    ))
}

/// `let o = <the order of x and y>; if o != EQUAL { return o }`: a part that
/// is not equal decides.
fn step(lw: &mut Lowerer, locals: &mut Vec<Local>, (x, y): (Expr, Expr), span: Span) -> R<[Stmt; 2]> {
    let o = LocalId(locals.len() as u32);
    locals.push(Local::value("o", u8_ty()));
    let v = ord_expr(lw, x, y, span, span)?;
    let lo = Expr::new(u8_ty(), span, ExprKind::Local(o));
    let ret = Block { stmts: vec![Stmt { span, kind: StmtKind::Return(Some(lo.clone())) }], value: None };
    let differs = cmp(CmpOp::Ne, lo, order(EQUAL, span), span);
    Ok([Stmt { span, kind: StmtKind::Let(o, v) }, Stmt { span, kind: StmtKind::If(differs, ret, Block::default()) }])
}

/// The parts `pairs`, the first first: a [`step`] each, then [`EQUAL`].
fn lexicographic(lw: &mut Lowerer, locals: &mut Vec<Local>, pairs: Vec<(Expr, Expr)>, span: Span) -> R<Block> {
    let mut stmts = Vec::with_capacity(2 * pairs.len());
    for pair in pairs {
        stmts.extend(step(lw, locals, pair, span)?);
    }
    Ok(Block { stmts, value: Some(Box::new(order(EQUAL, span))) })
}

/// The body of `__ord` on `ty`, of its parameters `a` and `b`.
pub(super) fn ord_body(lw: &mut Lowerer, locals: &mut Vec<Local>, ty: CTy, a: Expr, b: Expr, span: Span) -> R<Block> {
    let field =
        |base: &Expr, i: u32, t: CTy| Expr::new(t, span, ExprKind::Field { base: Box::new(base.clone()), index: i });
    let fields = |ts: &[CTy]| -> Vec<(Expr, Expr)> {
        ts.iter().enumerate().map(|(i, &t)| (field(&a, i as u32, t), field(&b, i as u32, t))).collect()
    };
    match lw.m.tys.kind(ty).clone() {
        TyKind::Struct(id) => {
            let ts: Vec<CTy> = lw.struct_fields(id).iter().map(|&(_, t)| t).collect();
            lexicographic(lw, locals, fields(&ts), span)
        }
        TyKind::Tuple(ts) => lexicographic(lw, locals, fields(&ts), span),
        TyKind::Array(elem, n) => {
            let i = LocalId(locals.len() as u32);
            locals.push(Local::value("i", Types::U32));
            let li = Expr::new(Types::U32, span, ExprKind::Local(i));
            let at = |base: Expr| {
                Expr::new(
                    elem,
                    span,
                    ExprKind::Index { base: Box::new(base), index: Box::new(li.clone()), bounds: Bounds::Checked },
                )
            };
            let pair = (at(a.clone()), at(b.clone()));
            let body = Block { stmts: step(lw, locals, pair, span)?.into(), value: None };
            let lo = Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(0)));
            let hi = Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(n as i128)));
            Ok(Block {
                stmts: vec![Stmt { span, kind: StmtKind::for_excluded(i, lo, hi, body) }],
                value: Some(Box::new(order(EQUAL, span))),
            })
        }
        TyKind::Enum(id) => {
            let variants = lw.enum_variants(id);
            // The tags are the variants in the order they are declared.
            let tag_ty = Types::int(onsa_sema::layout::tag_kind(variants.len()));
            let tag = |e: &Expr| Expr::new(tag_ty, span, ExprKind::Tag(Box::new(e.clone())));
            let early = |op: CmpOp, n: u8| {
                let ret =
                    Block { stmts: vec![Stmt { span, kind: StmtKind::Return(Some(order(n, span))) }], value: None };
                Stmt { span, kind: StmtKind::If(cmp(op, tag(&a), tag(&b), span), ret, Block::default()) }
            };
            let stmts = vec![early(CmpOp::Lt, LESS), early(CmpOp::Gt, GREATER)];
            let mut arms = Vec::with_capacity(variants.len());
            for (t, (_, ts)) in variants.iter().enumerate() {
                let payload = |base: &Expr, i: usize, ty: CTy| {
                    let p = ExprKind::Payload { base: Box::new(base.clone()), tag: t as u32, index: i as u32 };
                    Expr::new(ty, span, p)
                };
                let pairs = ts.iter().enumerate().map(|(i, &ty)| (payload(&a, i, ty), payload(&b, i, ty))).collect();
                arms.push((t as u32, lexicographic(lw, locals, pairs, span)?));
            }
            let sw = Expr::new(u8_ty(), span, ExprKind::Switch { scrutinee: Box::new(a), arms, default: None });
            Ok(Block { stmts, value: Some(Box::new(sw)) })
        }
        // A `Span`, a `Buf`, a function type, `Str` and the scalars are not
        // ordered by a function (E0401, E0416, E0200).
        _ => Err(internal(span, "an order on a type of no `PartialOrd` by a function")),
    }
}
