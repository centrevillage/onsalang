//! Small builders of Core expressions, statements and arguments, shared by
//! the lowering of bodies ([`super::body`]) and of flows ([`super::flow`]).

use onsa_diag::Span;

use super::body::FnCx;
use super::{Lowerer, R, internal};
use crate::effects::{pure, steady, unnamed};
use crate::ir::*;

pub(super) fn local_expr(cx: &FnCx, l: LocalId, span: Span) -> Expr {
    Expr::new(cx.locals[l.0 as usize].ty, span, ExprKind::Local(l))
}

pub(super) fn lit(ty: CTy, span: Span, l: Lit) -> Expr {
    Expr::new(ty, span, ExprKind::Lit(l))
}

pub(super) fn u32_lit(span: Span, n: u32) -> Expr {
    lit(Types::U32, span, Lit::Int(n as i128))
}

pub(super) fn bool_lit(span: Span, b: bool) -> Expr {
    lit(Types::BOOL, span, Lit::Bool(b))
}

pub(super) fn stmt(span: Span, kind: StmtKind) -> Stmt {
    Stmt { span, kind }
}

pub(super) fn tag_ty(lw: &Lowerer, id: TypeId) -> CTy {
    Types::int(crate::layout::tag_kind(lw.enum_variants(id).len()))
}

pub(super) fn tag_of(lw: &Lowerer, e: Expr) -> R<Expr> {
    let TyKind::Enum(id) = *lw.m.tys.kind(e.ty) else { return Err(internal(e.span, "tag of a non-enum")) };
    let ty = tag_ty(lw, id);
    let span = e.span;
    Ok(Expr::new(ty, span, ExprKind::Tag(Box::new(e))))
}

pub(super) fn payload(lw: &Lowerer, base: Expr, tag: u32, index: u32) -> R<Expr> {
    let TyKind::Enum(id) = *lw.m.tys.kind(base.ty) else { return Err(internal(base.span, "payload of a non-enum")) };
    let ty = lw.enum_variants(id).get(tag as usize).and_then(|(_, f)| f.get(index as usize).copied());
    let Some(ty) = ty else { return Err(internal(base.span, "payload index out of range")) };
    let span = base.span;
    Ok(Expr::new(ty, span, ExprKind::Payload { base: Box::new(base), tag, index }))
}

/// The fields of the Core struct `id`, borrowed: a field is reached with no
/// copy of the others (R-498).
fn fields_of<'l>(lw: &'l Lowerer, id: TypeId) -> &'l [(String, CTy)] {
    match &lw.m.ty(id).kind {
        TypeDefKind::Struct { fields } => fields,
        _ => &[],
    }
}

pub(super) fn field(lw: &Lowerer, base: Expr, index: u32) -> R<Expr> {
    let ty = match lw.m.tys.kind(base.ty) {
        TyKind::Struct(id) => fields_of(lw, *id).get(index as usize).map(|&(_, t)| t),
        TyKind::Tuple(ts) => ts.get(index as usize).copied(),
        _ => None,
    };
    let Some(ty) = ty else { return Err(internal(base.span, "field index out of range")) };
    let span = base.span;
    Ok(Expr::new(ty, span, ExprKind::Field { base: Box::new(base), index }))
}

pub(super) fn field_by_name(lw: &Lowerer, base: Expr, name: &str, span: Span) -> R<Expr> {
    let TyKind::Struct(id) = *lw.m.tys.kind(base.ty) else {
        return Err(internal(span, format!("field `{name}` of a non-struct")));
    };
    let idx = fields_of(lw, id).iter().position(|(n, _)| n == name);
    let Some(idx) = idx else { return Err(internal(span, format!("no field `{name}`"))) };
    field(lw, base, idx as u32)
}

/// `base[idx]`, checked against the length of `base` (§18.1).
/// (`tys`: the types of the module, last so that the other arguments may
/// borrow the lowering.)
pub(super) fn index(base: Expr, idx: Expr, tys: &Types) -> R<Expr> {
    index_as(base, idx, Bounds::Checked, tys)
}

pub(super) fn index_as(base: Expr, idx: Expr, bounds: Bounds, tys: &Types) -> R<Expr> {
    let ty = match tys.kind(base.ty) {
        TyKind::Array(e, _) | TyKind::Span(e) | TyKind::Buf(e) => *e,
        _ => return Err(internal(base.span, "index of a non-sequence")),
    };
    let span = base.span;
    Ok(Expr::new(ty, span, ExprKind::Index { base: Box::new(base), index: Box::new(idx), bounds }))
}

/// Statements that evaluate `e` once, for an expression used more than once
/// (§3.5): one that needs no name ([`unnamed`]) stays as it is; a place is
/// named once, its indices and checks evaluated there in order (R-435,
/// S-1274), of an aggregate or of a value not Copy by an alias (so not
/// copied, as `__planar` in `call::coerce`; W8-04), else (a scalar, a view)
/// by a `let` of its value, as the normal form names one (`order::take`);
/// another expression is bound to a temporary, which owns its value. No
/// write between changes what an alias names (E0715). (`m`: the module,
/// last as `tys` in [`index`].)
pub(super) fn materialize(cx: &mut FnCx, e: Expr, stmts: &mut Vec<Stmt>, name: &str, m: &mut Module) -> Expr {
    let place = e.as_place();
    name_value(cx, (e, place), stmts, (name, m))
}

/// [`materialize`] of `e`, the place `place` when it is one (a payload too,
/// `pat::At`): a temporary of tails that read places owns nothing
/// (`owns::let_kind`, W8-04: a tail taken is a `Move`, no place).
pub(super) fn name_value(
    cx: &mut FnCx,
    (mut e, place): (Expr, Option<Place>),
    stmts: &mut Vec<Stmt>,
    (name, m): (&str, &mut Module),
) -> Expr {
    if unnamed(&e, m) {
        return e;
    }
    if e.const_aggregate(&m.tys) {
        crate::order::constant_indices(&mut e, &m.tys, stmts, &mut |i| bind_index(cx, i));
        return e;
    }
    name_once(cx, (e, place), stmts, (name, m))
}

/// [`name_value`] of `e`, whatever it is: of a place, its indices and
/// checks evaluated here (`drops::Waiting`).
pub(super) fn name_once(
    cx: &mut FnCx,
    (mut e, place): (Expr, Option<Place>),
    stmts: &mut Vec<Stmt>,
    (name, m): (&str, &mut Module),
) -> Expr {
    let span = e.span;
    let copy = m.copy(e.ty);
    let t = match place {
        Some(p) if m.tys.is_aggregate(e.ty) || !copy => {
            let r = cx.alias(name, e.ty, false);
            stmts.push(stmt(span, StmtKind::Alias(r, p)));
            r
        }
        _ => {
            let kind = crate::owns::let_kind(&mut e, copy, &mut |ty| cx.temp("__owned", ty));
            let t = cx.temp(name, e.ty);
            cx.locals[t.0 as usize].kind = kind;
            stmts.push(stmt(span, StmtKind::Let(t, e)));
            t
        }
    };
    local_expr(cx, t, span)
}

/// [`materialize`] where a name of a place could be read after a write of
/// it, which V-21 refuses: the sequence of an owned `for` (`move`, W8-04,
/// R-548). A place stays one: each index that is not [`steady`] is bound
/// to a `__index` first, from the base (R-435), and before one that is not
/// [`pure`], the place before it is a statement when it may panic, so that
/// its checks come first (S-1274).
pub(super) fn materialize_kept(cx: &mut FnCx, mut e: Expr, stmts: &mut Vec<Stmt>, name: &str, m: &mut Module) -> Expr {
    if e.as_place().is_none() {
        return materialize(cx, e, stmts, name, m);
    }
    bind_indices(cx, &mut e, stmts, &m.tys);
    e
}

/// Of the place `e`, each index that is not [`steady`] bound to a `__index`,
/// the base first, as [`materialize_kept`] says.
pub(super) fn bind_indices(cx: &mut FnCx, e: &mut Expr, stmts: &mut Vec<Stmt>, tys: &Types) {
    let (ExprKind::Field { base, .. } | ExprKind::Index { base, .. }) = &mut e.kind else { return };
    bind_indices(cx, base, stmts, tys);
    let ExprKind::Index { base, index, .. } = &mut e.kind else { return };
    if steady(index) {
        return;
    }
    if !pure(index, tys) && !pure(base, tys) {
        stmts.push(stmt(base.span, StmtKind::Expr((**base).clone())));
    }
    stmts.push(bind_index(cx, index));
}

fn bind_index(cx: &mut FnCx, index: &mut Expr) -> Stmt {
    let t = cx.temp("__index", index.ty);
    let x = std::mem::replace(index, local_expr(cx, t, index.span));
    stmt(x.span, StmtKind::Let(t, x))
}

/// `f` of `e`, the one place that holds the base of a path (a field, an
/// index) and of a view (W8-04, R-562): of a block whose value is a place
/// (a temporary named, `drops::name`), `f` of its value in it, a place
/// still (U4-2, D3: no copy owns a part of it). Of a base not Copy whose
/// tails are all reads of places ([`crate::owns::reads_places`]), the
/// nested blocks are flat first (a block of Core closes no scope, V-04), and
/// a fork at their end is named once by a `__base` ([`name_once`]), which
/// owns nothing (`owns::let_kind`), so that `f` is of a place too. Another
/// base, and one Copy, is as it is (the normal form names it). The one test
/// of such a base (`f` is not given one).
pub(super) fn inside<'a, 'b>(
    lw: &mut Lowerer<'a>,
    cx: &mut FnCx<'b>,
    e: Expr,
    f: impl FnOnce(&mut Lowerer<'a>, &mut FnCx<'b>, Expr) -> R<Expr>,
) -> R<Expr> {
    let held = e.as_place().is_none() && !lw.m.copy(e.ty) && crate::owns::reads_places(&e);
    let (mut stmts, mut v) = match e.kind {
        ExprKind::Block(Block { stmts, value: Some(v) }) if held || v.as_place().is_some() => (stmts, *v),
        _ if held => (Vec::new(), e),
        kind => return f(lw, cx, Expr { kind, ..e }),
    };
    while held && let ExprKind::Block(Block { stmts: s, value: Some(x) }) = v.kind {
        stmts.extend(s);
        v = *x;
    }
    if v.as_place().is_none() {
        v = name_once(cx, (v, None), &mut stmts, ("__base", &mut lw.m));
    }
    let v = f(lw, cx, v)?;
    Ok(Expr::new(v.ty, v.span, ExprKind::Block(Block { stmts, value: Some(Box::new(v)) })))
}

/// `value` after the statements `stmts` (of [`materialize`]), a block when
/// there are some.
pub(super) fn after(stmts: Vec<Stmt>, value: Expr) -> Expr {
    match stmts.is_empty() {
        true => value,
        false => Expr::new(value.ty, value.span, ExprKind::Block(Block { stmts, value: Some(Box::new(value)) })),
    }
}

/// The one conversion of a float literal's `text` (§2.4, R-20): its value
/// rounded once to `k` (for `F32`, `float_value` gives a value that is an
/// `F32` already, so `as f32` is exact). The types stage reported one out of
/// its range (E0408).
pub(super) fn float_text(text: &str, k: FloatKind, span: Span) -> R<Lit> {
    let v = onsa_syntax::float_value(text, k.width()).map_err(|_| internal(span, "float literal out of range"))?;
    Ok(match k {
        FloatKind::F32 => Lit::F32(v as f32),
        FloatKind::F64 => Lit::F64(v),
    })
}

pub(super) fn float_lit(ty: CTy, v: f64, span: Span, tys: &Types) -> R<Expr> {
    match tys.kind(ty) {
        TyKind::Float(FloatKind::F32) => Ok(lit(ty, span, Lit::F32(v as f32))),
        TyKind::Float(FloatKind::F64) => Ok(lit(ty, span, Lit::F64(v))),
        TyKind::Int(_) => Ok(lit(ty, span, Lit::Int(v as i128))),
        _ => Err(internal(span, "numeric literal of a non-numeric type")),
    }
}

pub(super) fn checked_binary(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    let (ty, span) = (lhs.ty, lhs.span);
    Expr::new(ty, span, ExprKind::Binary { op, overflow: Overflow::Checked, lhs: Box::new(lhs), rhs: Box::new(rhs) })
}

/// Wrapping arithmetic on two U32 operands, producing a U32.
pub(super) fn wrapping_binary(op: BinOp, lhs: Expr, rhs: Expr, span: Span) -> Expr {
    let (lhs, rhs) = (Box::new(lhs), Box::new(rhs));
    Expr::new(Types::U32, span, ExprKind::Binary { op, overflow: Overflow::Wrap, lhs, rhs })
}

pub(super) fn cmp(op: CmpOp, lhs: Expr, rhs: Expr) -> Expr {
    let span = lhs.span;
    Expr::new(Types::BOOL, span, ExprKind::Cmp { op, lhs: Box::new(lhs), rhs: Box::new(rhs) })
}

/// The parts `xs` joined by the short-circuit `op` in a balanced tree (none
/// of none), ⌈n/2⌉ of them on the left: up to three it is the chain
/// `(a op b) op c`. Of any tree the parts are evaluated from the left and
/// stop at the same one, so the value and the panics are those of the
/// chain, and the depth is ⌈log2 n⌉ (V-22). For a list the lowering joins;
/// a chain the source writes stays as written (§2.5 counts its depth).
pub(super) fn balanced(op: LogicOp, xs: Vec<Expr>, span: Span) -> Option<Expr> {
    fn join(op: LogicOp, xs: &mut std::vec::IntoIter<Expr>, n: usize, span: Span) -> Option<Expr> {
        if n <= 1 {
            return xs.next();
        }
        let lhs = Box::new(join(op, xs, n.div_ceil(2), span)?);
        let rhs = Box::new(join(op, xs, n / 2, span)?);
        Some(Expr::new(Types::BOOL, span, ExprKind::Logic { op, lhs, rhs }))
    }
    let n = xs.len();
    join(op, &mut xs.into_iter(), n, span)
}

pub(super) fn place_of(e: &Expr) -> R<Place> {
    e.as_place().ok_or_else(|| internal(e.span, "expected a place"))
}

pub(super) fn assign(out: &mut Vec<Stmt>, target: &Expr, value: Expr) -> R<()> {
    let span = target.span;
    out.push(stmt(span, StmtKind::Assign(place_of(target)?, value)));
    Ok(())
}

pub(super) fn expr_stmt(out: &mut Vec<Stmt>, e: Expr) {
    let span = e.span;
    out.push(stmt(span, StmtKind::Expr(e)));
}

pub(super) fn call(fid: FnId, ret: CTy, span: Span, args: Vec<Arg>) -> Expr {
    Expr::new(ret, span, ExprKind::Call { callee: Callee::Fn(fid), args })
}

pub(super) fn borrow(e: Expr) -> Arg {
    Arg { mode: Mode::Borrow, expr: e }
}

pub(super) fn inout(e: Expr) -> Arg {
    Arg { mode: Mode::Inout, expr: e }
}
