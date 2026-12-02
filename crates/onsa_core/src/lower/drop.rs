//! The generated drops (W8-04, W8-01 part 1, 3.7): one `__drop.<T>` of each
//! type whose kind of drop is `Parts`, made on the list of [`cmp_fn`], so
//! that a backend drops the leaves of their kinds and calls it; and the one
//! form of a `Drop` ([`drop_stmt`]).

use onsa_diag::Span;

use super::eq::{Made, cmp_fn};
use super::{Lowerer, R, internal};
use crate::ir::*;
use crate::layout::DropKind;

/// The `via` of a `Drop` of a value of `ty` (V-12), asked for at `span`:
/// the `__drop` of a `Parts` type, made here the first time; of another
/// kind, none.
pub(crate) fn drop_fn(lw: &mut Lowerer, ty: CTy, span: Span) -> R<Option<FnId>> {
    lw.m.fill_facts(ty);
    match lw.m.facts(ty).drop {
        DropKind::Parts => cmp_fn(lw, Made::Drop, ty, span).map(Some),
        DropKind::None | DropKind::Free | DropKind::RefCount | DropKind::User => Ok(None),
    }
}

/// The body of `__drop.<ty>(move x)`: a `Drop` of each part to drop, of a
/// struct and a tuple in the order of the declaration, of an array in a
/// `for`, of an enum in the arm of its variant of a `switch`.
pub(super) fn drop_body(lw: &mut Lowerer, locals: &mut Vec<Local>, ty: CTy, span: Span) -> R<Block> {
    let x = || Box::new(Place::Local(LocalId(0)));
    let mut out = Vec::new();
    match lw.m.tys.kind(ty).clone() {
        TyKind::Struct(id) => {
            let fields: Vec<CTy> = lw.struct_fields(id).iter().map(|f| f.1).collect();
            for (i, t) in fields.into_iter().enumerate() {
                out.extend(drop_stmt(lw, Place::Field(x(), i as u32), t, DropWhen::Sure, span)?);
            }
        }
        TyKind::Tuple(ts) => {
            for (i, &t) in ts.iter().enumerate() {
                out.extend(drop_stmt(lw, Place::Field(x(), i as u32), t, DropWhen::Sure, span)?);
            }
        }
        TyKind::Array(elem, n) => {
            let i = LocalId(locals.len() as u32);
            locals.push(Local::value("i", Types::U32));
            let index = Box::new(Expr::new(Types::U32, span, ExprKind::Local(i)));
            let mut body = Vec::new();
            let place = Place::Index(x(), index, span, Bounds::Checked);
            body.extend(drop_stmt(lw, place, elem, DropWhen::Sure, span)?);
            let int = |n| Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(n)));
            let body = Block { stmts: body, value: None };
            out.push(Stmt { span, kind: StmtKind::for_excluded(i, int(0), int(n.into()), body) });
        }
        TyKind::Enum(id) => {
            let mut arms = Vec::new();
            for (tag, (_, fields)) in lw.enum_variants(id).into_iter().enumerate() {
                let mut arm = Vec::new();
                for (i, t) in fields.into_iter().enumerate() {
                    let place = Place::Payload(x(), tag as u32, i as u32);
                    arm.extend(drop_stmt(lw, place, t, DropWhen::Sure, span)?);
                }
                arms.push((tag as u32, Block { stmts: arm, value: None }));
            }
            let scrutinee = Box::new(Expr::new(ty, span, ExprKind::Local(LocalId(0))));
            let sw = ExprKind::Switch { scrutinee, arms, default: None };
            out.push(Stmt { span, kind: StmtKind::Expr(Expr::new(Types::UNIT, span, sw)) });
        }
        _ => return Err(internal(span, "a `__drop` of a type of no parts")),
    }
    Ok(Block { stmts: out, value: None })
}

/// The one form of a `Drop` (W8-04): of `place`, of the type `ty`, `when`,
/// at `span`; none of a type of no kind of drop (of an instance of a
/// generic at a type not to drop too, decision 1, 3), of `Parts` by its
/// `__drop` ([`drop_fn`]).
pub(crate) fn drop_stmt(lw: &mut Lowerer, place: Place, ty: CTy, when: DropWhen, span: Span) -> R<Option<Stmt>> {
    lw.m.fill_facts(ty);
    if lw.m.facts(ty).drop == DropKind::None {
        return Ok(None);
    }
    let via = drop_fn(lw, ty, span)?;
    Ok(Some(Stmt { span, kind: StmtKind::Drop { place, when, via } }))
}
