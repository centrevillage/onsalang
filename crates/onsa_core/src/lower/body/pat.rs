//! Lowering of function bodies: patterns and `match` (T3-3).

use super::*;
use onsa_sema::binding::Bind;

// ---------------------------------------------------------------- patterns

/// Bind an irrefutable pattern (`let`, `for`, switch arms) to `value`.
pub(crate) fn bind_irrefutable(lw: &mut Lowerer, cx: &mut FnCx, pat: PatId, value: Expr, out: &mut Vec<Stmt>) -> R<()> {
    bind(lw, cx, pat, At::of(value), false, out)
}

/// Bindings of a (possibly refutable) pattern once it is known to match.
pub(crate) fn pat_bind(lw: &mut Lowerer, cx: &mut FnCx, pat: PatId, place: &Expr, out: &mut Vec<Stmt>) -> R<()> {
    bind(lw, cx, pat, At::of(place.clone()), true, out)
}

/// A value a pattern is bound to, and the place it is when it is one: the
/// steps of the pattern are pushed to both, a field (`Place::Field`) and a
/// field of a variant (`Place::Payload`, of which no expression is a place).
#[derive(Clone)]
struct At {
    e: Expr,
    place: Option<Place>,
}

impl At {
    fn of(e: Expr) -> At {
        let place = e.as_place();
        At { e, place }
    }

    fn field(self, lw: &Lowerer, i: u32) -> R<At> {
        let place = self.place.map(|p| Place::Field(Box::new(p), i));
        Ok(At { e: field(lw, self.e, i)?, place })
    }

    fn named(self, lw: &Lowerer, name: &ast::Ident) -> R<At> {
        let e = field_by_name(lw, self.e, &name.name, name.span)?;
        let ExprKind::Field { index, .. } = e.kind else { return Err(internal(name.span, "a field of no field")) };
        let place = self.place.map(|p| Place::Field(Box::new(p), index));
        Ok(At { e, place })
    }

    fn payload(self, lw: &Lowerer, tag: u32, i: u32) -> R<At> {
        let place = self.place.map(|p| Place::Payload(Box::new(p), tag, i));
        Ok(At { e: payload(lw, self.e, tag, i)?, place })
    }
}

/// The one walk of the bindings of pattern `pat` to `at` (W8-04): of a
/// refutable pattern (`match`), once it is known to match, `at` a place
/// named already (`lower_match_with`); else (`let`, `for`) any value, named
/// once ([`name_value`]) where the pattern takes it apart, and evaluated
/// where it binds nothing. Each binding is bound to the steps of the
/// pattern from it ([`bind_local`]). (W8-06 binds the arms of a choice of
/// many by the same walk, each arm from the place of the subject.)
fn bind(lw: &mut Lowerer, cx: &mut FnCx, pat: PatId, at: At, refutable: bool, out: &mut Vec<Stmt>) -> R<()> {
    let p = cx.ast.pat(pat);
    let span = p.span;
    match &p.kind {
        PatKind::Bind(_) => bind_local(lw, cx, (cx.pat_local(pat)?, span), at, out),
        PatKind::Wild | PatKind::Path(_) => {
            if !refutable {
                push_expr_stmt(at.e, out);
            }
            Ok(())
        }
        PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Or(_) if refutable => Ok(()),
        PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Or(_) => {
            Err(internal(span, "refutable pattern in an irrefutable position"))
        }
        PatKind::Tuple(elems) => {
            let base = whole(lw, cx, pat, at, refutable, "__tuple", out);
            for (i, &el) in elems.iter().enumerate() {
                bind(lw, cx, el, base.clone().field(lw, i as u32)?, refutable, out)?;
            }
            Ok(())
        }
        PatKind::Struct { fields, .. } => {
            let base = whole(lw, cx, pat, at, refutable, "__struct", out);
            for (name, fp) in fields {
                bind(lw, cx, *fp, base.clone().named(lw, name)?, refutable, out)?;
            }
            Ok(())
        }
        PatKind::TupleStruct { elems, .. } => {
            let (tag, _) = ctor_of(lw, cx, pat, at.e.ty)?;
            let base = whole(lw, cx, pat, at, refutable, "__variant", out);
            for (i, &el) in elems.iter().enumerate() {
                bind(lw, cx, el, base.clone().payload(lw, tag, i as u32)?, refutable, out)?;
            }
            Ok(())
        }
    }
}

/// The value pattern `pat` takes apart: of a refutable one `at`, a place;
/// else `at` named once, by an alias of a place, of a position that
/// borrows it when the pattern binds a borrow.
fn whole(lw: &mut Lowerer, cx: &mut FnCx, pat: PatId, at: At, refutable: bool, name: &str, out: &mut Vec<Stmt>) -> At {
    if refutable {
        return at;
    }
    let borrowed = borrows(cx, pat);
    At::of(name_value(cx, (at.e, at.place), borrowed, out, (name, &mut lw.m)))
}

/// Whether pattern `pat` binds a borrow (§5.4): the head it is of is of the
/// row of a borrow, and so are all its bindings.
fn borrows(cx: &FnCx, pat: PatId) -> bool {
    match &cx.ast.pat(pat).kind {
        PatKind::Bind(_) => cx.pat_local(pat).is_ok_and(|l| borrowed(cx, l)),
        PatKind::Wild | PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Path(_) => false,
        PatKind::Tuple(es) | PatKind::TupleStruct { elems: es, .. } | PatKind::Or(es) => {
            es.iter().any(|&e| borrows(cx, e))
        }
        PatKind::Struct { fields, .. } => fields.iter().any(|(_, p)| borrows(cx, *p)),
    }
}

/// Whether the local `l` is a borrow of its check (`Bind::Borrow`).
fn borrowed(cx: &FnCx, l: LocalId) -> bool {
    cx.info.locals.get(l.0 as usize).is_some_and(|x| matches!(x.state, Bind::Borrow { .. }))
}

/// The binding `l` of the value `at`: of a borrow of a type not Copy, the
/// place it derives from when `at` is one (`Alias`, so it is not copied,
/// R-484), else a `let` that owns nothing of tails that read places
/// (`owns::let_kind`, of several tails: `if c { h1.b } else { h2.b }`); of
/// a Copy borrow, its value when it is bound (§5.4); an owned binding owns
/// what it is bound to.
fn bind_local(lw: &mut Lowerer, cx: &mut FnCx, (l, span): (LocalId, Span), at: At, out: &mut Vec<Stmt>) -> R<()> {
    let Some(ty) = cx.locals.get(l.0 as usize).map(|x| x.ty) else {
        return Err(internal(span, "a binding of no local"));
    };
    let (borrowed, copy) = (borrowed(cx, l), lw.m.copy(ty));
    let (kind, s) = match at.place {
        Some(p) if borrowed && !copy => (LocalKind::Alias { write: false }, StmtKind::Alias(l, p)),
        _ => {
            let mut e = at.e;
            let kind = match borrowed {
                true => crate::owns::let_kind(&mut e, copy, &mut |ty| cx.temp("__owned", ty)),
                false => LocalKind::Value,
            };
            (kind, StmtKind::Let(l, e))
        }
    };
    cx.locals[l.0 as usize].kind = kind;
    out.push(stmt(span, s));
    Ok(())
}

/// Constructor tag (and arity) of the ctor pattern `pat` against an enum
/// type: the tag the check recorded (`BodyInfo::pat_ctors`).
fn ctor_of(lw: &mut Lowerer, cx: &FnCx, pat: PatId, ty: CTy) -> R<(u32, usize)> {
    let span = cx.ast.pat(pat).span;
    let Some(&tag) = cx.info.pat_ctors.get(&pat) else { return Err(internal(span, "pattern without a constructor")) };
    let TyKind::Enum(id) = *lw.m.tys.kind(ty) else { return Err(internal(span, "constructor pattern on a non-enum")) };
    let arity = lw.enum_variants(id).get(tag as usize).map(|(_, f)| f.len()).unwrap_or(0);
    Ok((tag, arity))
}

fn is_irrefutable(cx: &FnCx, pat: PatId) -> bool {
    match &cx.ast.pat(pat).kind {
        PatKind::Wild | PatKind::Bind(_) => true,
        PatKind::Tuple(es) => es.iter().all(|&e| is_irrefutable(cx, e)),
        PatKind::Struct { fields, .. } => fields.iter().all(|(_, p)| is_irrefutable(cx, *p)),
        _ => false,
    }
}

fn pat_binds(cx: &FnCx, pat: PatId) -> bool {
    match &cx.ast.pat(pat).kind {
        PatKind::Bind(_) => true,
        PatKind::Wild | PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Path(_) => false,
        PatKind::Tuple(es) | PatKind::TupleStruct { elems: es, .. } | PatKind::Or(es) => {
            es.iter().any(|&e| pat_binds(cx, e))
        }
        PatKind::Struct { fields, .. } => fields.iter().any(|(_, p)| pat_binds(cx, *p)),
    }
}

/// Test of a refutable pattern against a place; `None` means "always matches".
pub(crate) fn pat_test(lw: &mut Lowerer, cx: &mut FnCx, pat: PatId, place: &Expr) -> R<Option<Expr>> {
    let p = cx.ast.pat(pat);
    let span = p.span;
    // The tests of the parts that may fail, in the order of the text.
    let mut parts = Vec::new();
    match &p.kind {
        PatKind::Wild | PatKind::Bind(_) => Ok(None),
        PatKind::Lit(l) | PatKind::Neg(l) => {
            let neg = matches!(p.kind, PatKind::Neg(_));
            let v = match (l, lw.m.tys.kind(place.ty).clone()) {
                (ALit::Int { value, .. }, TyKind::Int(_)) => {
                    Lit::Int(if neg { -(*value as i128) } else { *value as i128 })
                }
                (ALit::Char(c), TyKind::Char) => Lit::Char(*c),
                (ALit::Bool(b), TyKind::Bool) => Lit::Bool(*b),
                // Of a `FixedStr[N]`, `==` to the value of the literal (§7, §4.2).
                (ALit::Str(text), TyKind::Struct(id)) => {
                    let rhs = Expr::new(place.ty, span, crate::lower::fixed_str::value(lw, cx, text, id, span)?);
                    return crate::lower::eq::eq_expr(lw, place.clone(), rhs, span, span).map(Some);
                }
                // A `Str` subject stopped the unit at its type.
                (ALit::Str(_), _) => return Err(internal(span, "a string pattern on a subject of no `FixedStr`")),
                _ => return Err(internal(span, "literal pattern type")),
            };
            let rhs = lit(place.ty, span, v);
            Ok(Some(Expr::new(
                Types::BOOL,
                span,
                ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(place.clone()), rhs: Box::new(rhs) },
            )))
        }
        PatKind::Path(_) => match cx.info.pat_consts.get(&pat).cloned() {
            Some(target) => const_test(lw, cx, target, place, span).map(Some),
            None => {
                let (tag, _) = ctor_of(lw, cx, pat, place.ty)?;
                Ok(Some(tag_test(lw, place, tag)?))
            }
        },
        PatKind::TupleStruct { elems, .. } => {
            let (tag, _) = ctor_of(lw, cx, pat, place.ty)?;
            parts.push(tag_test(lw, place, tag)?);
            for (i, &el) in elems.iter().enumerate() {
                let sub = payload(lw, place.clone(), tag, i as u32)?;
                parts.extend(pat_test(lw, cx, el, &sub)?);
            }
            Ok(balanced(LogicOp::And, parts, span))
        }
        PatKind::Tuple(elems) => {
            for (i, &el) in elems.iter().enumerate() {
                let sub = field(lw, place.clone(), i as u32)?;
                parts.extend(pat_test(lw, cx, el, &sub)?);
            }
            Ok(balanced(LogicOp::And, parts, span))
        }
        PatKind::Struct { fields, .. } => {
            for (name, fp) in fields {
                let sub = field_by_name(lw, place.clone(), &name.name, name.span)?;
                parts.extend(pat_test(lw, cx, *fp, &sub)?);
            }
            Ok(balanced(LogicOp::And, parts, span))
        }
        PatKind::Or(alts) => {
            if alts.iter().any(|&a| pat_binds(cx, a)) {
                return Err(unsupported(span, Feature::OrPatternBindings, &[]));
            }
            for &alt in alts {
                parts.push(pat_test(lw, cx, alt, place)?.unwrap_or_else(|| bool_lit(span, true)));
            }
            Ok(balanced(LogicOp::Or, parts, span))
        }
    }
}

/// The test of a constant of a pattern against a place: `==` to its value
/// (§7, S-185). A place of `Str` is none: its type stops the lowering first.
fn const_test(lw: &mut Lowerer, cx: &mut FnCx, target: Target, place: &Expr, span: Span) -> R<Expr> {
    let Target::Const { def, of, inst } = target else { return Err(internal(span, "pattern of no constant")) };
    let (def, gargs) = lw.instance_target(def, of, inst, cx, span)?;
    let rhs = Expr::new(place.ty, span, ExprKind::Const(lw.const_id(def, gargs, span)?));
    Ok(Expr::new(Types::BOOL, span, ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(place.clone()), rhs: Box::new(rhs) }))
}

pub(super) fn tag_test(lw: &Lowerer, place: &Expr, tag: u32) -> R<Expr> {
    let t = tag_of(lw, place.clone())?;
    let span = place.span;
    let rhs = lit(t.ty, span, Lit::Int(tag as i128));
    Ok(Expr::new(Types::BOOL, span, ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(t), rhs: Box::new(rhs) }))
}

// ---------------------------------------------------------------- match

pub(super) fn lower_match(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    e: ExprId,
    scrutinee: ExprId,
    arms: &[ast::MatchArm],
    ty: CTy,
) -> R<Expr> {
    let scrut_ast = match &cx.expr(scrutinee).kind {
        AK::Move(inner) => *inner,
        _ => scrutinee,
    };
    let s = lower_expr(lw, cx, scrut_ast)?;
    lower_match_with(lw, cx, e, s, arms, ty, &mut |lw, cx, i| lower_block_expr(lw, cx, arms[i].body))
}

/// The test of the arm pattern `pat` against `place` (none: always), and
/// whether it binds. One that uses an unsupported feature (S-67) never
/// matches and binds nothing, so lowering reaches the guard and the body.
pub(crate) fn arm_test(lw: &mut Lowerer, cx: &mut FnCx, pat: PatId, place: &Expr) -> R<(Option<Expr>, bool)> {
    let hole = Hole::Pat(cx.module, pat);
    if !lw.holes.contains(&hole) {
        return Ok((pat_test(lw, cx, pat, place).map_err(|f| at_hole(f, hole))?, true));
    }
    let span = cx.ast.pat(pat).span;
    cx.placeholder = true;
    Ok((Some(bool_lit(span, false)), false))
}

/// The `match` `e` of the lowered scrutinee `s`, whose arm `i` has the body
/// `body(i)`, lowered after the bindings of its pattern: of the flow body
/// too, whose hoisted fields its arms write (§11.3).
#[allow(clippy::too_many_arguments)]
pub(crate) fn lower_match_with(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    e: ExprId,
    s: Expr,
    arms: &[ast::MatchArm],
    ty: CTy,
    body: &mut dyn FnMut(&mut Lowerer, &mut FnCx, usize) -> R<Block>,
) -> R<Expr> {
    let span = cx.expr(e).span;
    let want = ty != Types::UNIT;
    // Fast path: every arm is a constructor (or a final catch-all) with
    // irrefutable sub-patterns and no guard -> `Switch`.
    let simple = matches!(lw.m.tys.kind(s.ty), TyKind::Enum(_))
        && arms.iter().all(|a| a.guard.is_none())
        && arms.iter().enumerate().all(|(i, a)| match &cx.ast.pat(a.pat).kind {
            PatKind::Path(_) => true,
            PatKind::TupleStruct { elems, .. } => elems.iter().all(|&p| is_irrefutable(cx, p)),
            PatKind::Wild | PatKind::Bind(_) => i == arms.len() - 1,
            _ => false,
        });
    // An aggregate of the general path, or a `move`, is kept a place (`materialize_kept`).
    let moved = |x: &ExprId| matches!(cx.expr(*x).kind, AK::Move(_));
    let kept = matches!(&cx.expr(e).kind, AK::Match { scrutinee, .. } if moved(scrutinee))
        || (!simple && lw.m.tys.is_aggregate(s.ty));
    let mut stmts = Vec::new();
    let place = match kept {
        true => materialize_kept(cx, s, &mut stmts, "__match", &mut lw.m),
        false => materialize(cx, s, &mut stmts, "__match", &mut lw.m),
    };
    if simple {
        let mut sw_arms = Vec::new();
        let mut default = None;
        for (i, arm) in arms.iter().enumerate() {
            let mut b = Vec::new();
            match &cx.ast.pat(arm.pat).kind {
                PatKind::Wild | PatKind::Bind(_) => {
                    pat_bind(lw, cx, arm.pat, &place, &mut b)?;
                    let body = body(lw, cx, i)?;
                    b.extend(body.stmts);
                    default = Some(Block { stmts: b, value: if want { body.value } else { None } });
                }
                _ => {
                    let (tag, _) = ctor_of(lw, cx, arm.pat, place.ty)?;
                    pat_bind(lw, cx, arm.pat, &place, &mut b)?;
                    let body = body(lw, cx, i)?;
                    b.extend(body.stmts);
                    let blk = Block { stmts: b, value: if want { body.value } else { None } };
                    if sw_arms.iter().any(|(t, _)| *t == tag) {
                        // A later arm for the same tag is unreachable; keep the first.
                        continue;
                    }
                    sw_arms.push((tag, blk));
                }
            }
        }
        let sw = Expr::new(ty, span, ExprKind::Switch { scrutinee: Box::new(place), arms: sw_arms, default });
        return Ok(if stmts.is_empty() {
            sw
        } else {
            Expr::new(ty, span, ExprKind::Block(Block { stmts, value: Some(Box::new(sw)) }))
        });
    }
    // General path: the arms in order, each `if test { binds; [if guard] { body; leave } }`
    // (a guard may fall through to the next), until one leaves (R-554).
    let result = if want { Some(cx.temp("__result", ty)) } else { None };
    let mut exits = Vec::new();
    for (i, arm) in arms.iter().enumerate() {
        let (test, binds) = arm_test(lw, cx, arm.pat, &place)?;
        // The last arm of no guard: a value that reaches it is of its pattern
        // (§7, only those count to cover all), so it has no test, and no path
        // falls through the `match`. Its test is made still: of a pattern of
        // no lowering, `arm_test` says so (E0200).
        let test = test.filter(|_| i + 1 < arms.len() || arm.guard.is_some());
        let mut inner = Vec::new();
        if binds {
            pat_bind(lw, cx, arm.pat, &place, &mut inner)?;
        }
        let body = body(lw, cx, i)?;
        let diverges = body.diverges();
        let mut body_stmts = body.stmts;
        match (result, body.value) {
            (Some(r), Some(v)) => body_stmts.push(stmt(span, StmtKind::Assign(Place::Local(r), *v))),
            (Some(_), None) if !diverges => return Err(internal(span, "match arm without a value")),
            (_, Some(v)) => push_expr_stmt(*v, &mut body_stmts),
            _ => {}
        }
        if !diverges {
            body_stmts.push(stmt(span, StmtKind::Leave));
        }
        match arm.guard {
            Some(g) => {
                let gc = lower_expr(lw, cx, g)?;
                inner.push(stmt(span, StmtKind::If(gc, Block { stmts: body_stmts, value: None }, Block::default())));
            }
            None => inner.extend(body_stmts),
        }
        exits.push(Block {
            stmts: match test {
                Some(t) => vec![stmt(span, StmtKind::If(t, Block { stmts: inner, value: None }, Block::default()))],
                None => inner,
            },
            value: None,
        });
    }
    stmts.push(stmt(span, StmtKind::Exits(exits)));
    // The general path gives no value yet (R-06): its result is assigned in
    // the arms but never declared. A `match` whose value is not used (a
    // statement, a `()` match) keeps this path; W8-06 lowers the value.
    if result.is_some() {
        return Err(unsupported(span, Feature::ValueMatch, &[]));
    }
    Ok(Expr::new(ty, span, ExprKind::Block(Block { stmts, value: None })))
}
