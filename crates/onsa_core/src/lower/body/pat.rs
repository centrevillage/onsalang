//! Lowering of function bodies: patterns and `match` (T3-3).

use super::super::build::cmp;
use super::super::drops::{Choice, Left, discard as record, discard_choice};
use super::*;
use onsa_sema::binding::Bind;
use onsa_sema::body::Unbound;

// ---------------------------------------------------------------- patterns

/// Bind an irrefutable pattern (`let`, `for`, switch arms) to the head
/// `value`, of what its consumption does (`how`, [`super::expr::lower_head`]).
pub(crate) fn bind_irrefutable(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    pat: PatId,
    (value, how): (Expr, Option<Outcome>),
    out: &mut Vec<Stmt>,
) -> R<()> {
    bind(lw, cx, pat, At::of(value, how), false, &mut Sink::Emit(out), None)
}

/// A constant let binds projections of one constant, without statements.
pub(crate) fn bind_clock(lw: &mut Lowerer, cx: &mut FnCx, pat: PatId, value: Expr) -> R<()> {
    bind(lw, cx, pat, At::of(value, None), false, &mut Sink::Clock, None)
}

/// Bindings of a (possibly refutable) pattern once it is known to match.
pub(crate) fn pat_bind(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    pat: PatId,
    (place, how): (&Expr, Option<Outcome>),
    out: &mut Vec<Stmt>,
) -> R<()> {
    bind(lw, cx, pat, At::of(place.clone(), how), true, &mut Sink::Emit(out), None)
}

/// A value a pattern is bound to, and the place it is when it is one: the
/// steps of the pattern are pushed to both, a field (`Place::Field`) and a
/// field of a variant (`Place::Payload`, of which no expression is a place);
/// and what the consumption of the head does (`how`, none of a value made).
#[derive(Clone)]
struct At {
    e: Expr,
    place: Option<Place>,
    how: Option<Outcome>,
}

impl At {
    fn of(e: Expr, how: Option<Outcome>) -> At {
        let place = e.as_place();
        At { e, place, how }
    }

    fn field(self, lw: &Lowerer, i: u32) -> R<At> {
        let place = self.place.map(|p| Place::Field(Box::new(p), i));
        Ok(At { e: field(lw, self.e, i)?, place, how: self.how })
    }

    fn named(self, lw: &Lowerer, name: &ast::Ident) -> R<At> {
        let e = field_by_name(lw, self.e, &name.name, name.span)?;
        let ExprKind::Field { index, .. } = e.kind else { return Err(internal(name.span, "a field of no field")) };
        let place = self.place.map(|p| Place::Field(Box::new(p), index));
        Ok(At { e, place, how: self.how })
    }

    fn payload(self, lw: &Lowerer, tag: u32, i: u32) -> R<At> {
        let place = self.place.map(|p| Place::Payload(Box::new(p), tag, i));
        Ok(At { e: payload(lw, self.e, tag, i)?, place, how: self.how })
    }
}

/// The owned bindings of a type not Copy of an arm with a guard, bound once
/// it passes (§7: the value is one till an arm is chosen, E0715): their
/// `Let`s, and of each its place and, if the guard reads it (`read`, the
/// locals it reads), the alias of its place it reads it by (an alias, as
/// of a borrow: a payload is no expression of a place; `Guarded`).
#[derive(Default)]
struct Late {
    lets: Vec<Stmt>,
    read: std::collections::HashSet<u32>,
    bound: Vec<(u32, super::Guarded)>,
}

/// Where [`bind`] puts what it binds (W8-06): the statements of the arm,
/// each part bound to no name recorded (`Emit`); or, of a branch of a
/// choice ([`choice`]), each binding and what it is bound to (`found`),
/// the `Let` of the number of each choice in it (`lets`, at the top of the
/// arm: read past the branch), the statements that pick it (`picks`, run
/// where the branch is taken) and the parts it binds to no name that sema
/// drops (`left`, [`unnamed`]).
enum Sink<'s> {
    Clock,
    Emit(&'s mut Vec<Stmt>),
    Collect {
        found: &'s mut Vec<(LocalId, Span, At)>,
        lets: &'s mut Vec<Stmt>,
        picks: &'s mut Vec<Stmt>,
        left: &'s mut Vec<Left>,
    },
}

/// The one walk of the bindings of pattern `pat` to `at` (W8-04): of a
/// refutable pattern (`match`), once it is known to match, `at` a place
/// named already (`lower_match_with`); else (`let`, `for`) any value, named
/// once ([`name_value`]) where the pattern takes it apart, and evaluated
/// where it binds nothing. Each binding is bound to the steps of the
/// pattern from it ([`bind_local`]), those of an arm with a guard to `late`;
/// each part bound to no name that sema drops is recorded ([`discard`]).
/// A choice that binds binds each of its own once, to the place of the
/// branch taken ([`choice`]).
fn bind(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    pat: PatId,
    at: At,
    refutable: bool,
    sink: &mut Sink<'_>,
    mut late: Option<&mut Late>,
) -> R<()> {
    let p = cx.ast.pat(pat);
    let span = p.span;
    match &p.kind {
        PatKind::Bind(_) => {
            let mut l = cx.pat_local(pat)?;
            if let Some(ids) = &mut cx.clock_bindings
                && !matches!(sink, Sink::Clock)
            {
                l = *ids.entry(l.0).or_insert_with(|| {
                    let name = cx.info.locals[l.0 as usize].name.clone();
                    let id = LocalId(cx.locals.len() as u32);
                    cx.locals.push(Local { written: true, ..Local::value(name, at.e.ty) });
                    id
                });
            }
            match sink {
                Sink::Clock => {
                    lw.clock_locals.insert((cx.def, l.0), at.e);
                    Ok(())
                }
                Sink::Emit(out) => bind_local(lw, cx, (l, span), at, out, late).map(|_| ()),
                Sink::Collect { found, .. } => {
                    found.push((l, span, at));
                    Ok(())
                }
            }
        }
        PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Or(_) if !refutable => {
            Err(internal(span, "refutable pattern in an irrefutable position"))
        }
        PatKind::Or(alts) if pat_binds(cx, pat) => choice(lw, cx, (pat, alts), at, sink, late),
        _ if matches!(sink, Sink::Collect { .. }) && !pat_binds(cx, pat) => unnamed(cx, pat, at, sink),
        PatKind::Wild if matches!(sink, Sink::Clock) => Ok(()),
        PatKind::Wild | PatKind::Path(_) | PatKind::Lit(_) | PatKind::Neg(_) => {
            let Sink::Emit(out) = sink else { return Err(internal(span, "a part of a branch bound")) };
            let ty = at.e.ty;
            let place = match at.place {
                Some(p) => p,
                // A value made (`let _ = mk(n)`), named to drop it (decided 3).
                None if !refutable && discards(lw, cx, Unbound::Pat(pat))? => {
                    let t = cx.temp("__discard", ty);
                    out.push(stmt(span, StmtKind::Let(t, at.e)));
                    return discard(cx, Unbound::Pat(pat), (Place::Local(t), ty));
                }
                None => {
                    push_expr_stmt(at.e, out);
                    return Ok(());
                }
            };
            // A wildcard does not read a field of an alias (§7, R-657).
            // Still evaluate a head with effects or an index check.
            let ignored_field = matches!(place, Place::Field(..))
                && !cx.locals[place.root().0 as usize].kind.holds_value()
                && crate::effects::unnamed(&at.e, &lw.m);
            if !refutable && !ignored_field {
                push_expr_stmt(at.e, out);
            }
            discard(cx, Unbound::Pat(pat), (place, ty))
        }
        // A choice that binds nothing: what it binds to no name is its
        // place, dropped once (decided 1).
        PatKind::Or(_) => {
            let mut keys = Vec::new();
            unbound_in(cx, pat, &mut keys);
            match (at.place, keys.iter().any(|&u| cx.drops.discards(u))) {
                (Some(p), true) => record(cx, keys, vec![(p, at.e.ty)]),
                (None, true) => return Err(internal(span, "a choice of no place")),
                (_, false) => {}
            }
            Ok(())
        }
        PatKind::Tuple(elems) => {
            let base = whole(lw, cx, pat, at, refutable, "__tuple", sink)?;
            for (i, &el) in elems.iter().enumerate() {
                bind(lw, cx, el, base.clone().field(lw, i as u32)?, refutable, sink, late.as_deref_mut())?;
            }
            Ok(())
        }
        PatKind::Struct { fields, .. } => {
            let base = whole(lw, cx, pat, at, refutable, "__struct", sink)?;
            for (name, fp) in fields {
                bind(lw, cx, *fp, base.clone().named(lw, name)?, refutable, sink, late.as_deref_mut())?;
            }
            rest(lw, cx, pat, &base, sink)
        }
        PatKind::TupleStruct { elems, .. } => {
            let (tag, _) = ctor_of(lw, cx, pat, at.e.ty)?;
            let base = whole(lw, cx, pat, at, refutable, "__variant", sink)?;
            for (i, &el) in elems.iter().enumerate() {
                bind(lw, cx, el, base.clone().payload(lw, tag, i as u32)?, refutable, sink, late.as_deref_mut())?;
            }
            Ok(())
        }
    }
}

/// Of the struct pattern `pat` of the value `base`, its last `_`: the
/// fields it leaves (sema's numbers, D-15), recorded where sema drops them,
/// of a branch of a choice left to it ([`unnamed`]).
fn rest(lw: &mut Lowerer, cx: &mut FnCx, pat: PatId, base: &At, sink: &mut Sink<'_>) -> R<()> {
    let u = Unbound::Pat(pat);
    let Some(d) = cx.info.discards.get(&u).filter(|_| cx.drops.discards(u)) else { return Ok(()) };
    let mut places = Vec::new();
    for &i in &d.fields {
        let f = base.clone().field(lw, i)?;
        let Some(p) = f.place else { return Err(internal(cx.ast.pat(pat).span, "a field left of no place")) };
        places.push((p, f.e.ty));
    }
    match sink {
        Sink::Clock => return Err(internal(base.e.span, "a drop in a constant pattern")),
        Sink::Emit(_) => record(cx, vec![u], places),
        Sink::Collect { left, .. } => {
            left.extend(places.into_iter().map(|(place, ty)| Left { when: Vec::new(), place, ty }))
        }
    }
    Ok(())
}

/// Of a branch of a choice, its part `pat` at `at` that binds nothing: its
/// place, where a key under it has a `Discard` point, left to the choice to
/// drop where the branch is taken ([`choice`]).
fn unnamed(cx: &FnCx, pat: PatId, at: At, sink: &mut Sink<'_>) -> R<()> {
    let Sink::Collect { left, .. } = sink else { return Err(internal(at.e.span, "a part of no branch left")) };
    let mut keys = Vec::new();
    unbound_in(cx, pat, &mut keys);
    if keys.iter().any(|&u| cx.drops.discards(u)) {
        let place = at.place.ok_or_else(|| internal(at.e.span, "a part of a branch of no place"))?;
        left.push(Left { when: Vec::new(), place, ty: at.e.ty });
    }
    Ok(())
}

/// The bindings of the choice `pat` of the branches `alts` at `at`, which
/// matches (W8-06, S-623): the number of the branch taken in a new local
/// `c`, the first from the left that matches (the last of no test: the
/// arm's test holds), each branch tested while none before it matched, its
/// choices picked where it is taken; then each binding bound to the place
/// of its branch taken, `Pick { choice: c, alts }` in the order of the
/// branches (the value of the first, of a `Pick` no expression, is read of
/// none: [`bind_local`]); to the choice around, of one in a branch. What it
/// binds to no name, of each branch, is recorded once, with the place and
/// the bindings that take it ([`Choice`]: an exit looks up its keys); of
/// one in a branch, left to the choice around, under the number `c` too.
fn choice(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    (pat, alts): (PatId, &[PatId]),
    at: At,
    sink: &mut Sink<'_>,
    mut late: Option<&mut Late>,
) -> R<()> {
    let span = cx.ast.pat(pat).span;
    // R-615: Pick needs places. Name just the part a binding choice
    // takes apart, after the enclosing pattern has matched its tags.
    let at = if at.place.is_none()
        && let Sink::Emit(out) = sink
    {
        let value = super::super::build::name_once(cx, (at.e, None), out, ("__match", &mut lw.m));
        At::of(value, at.how)
    } else {
        at
    };
    let last = alts.len().saturating_sub(1) as u32;
    let c = cx.temp("__choice", Types::U32);
    let read = local_expr(cx, c, span);
    let (mut lets, mut picks) = (vec![stmt(span, StmtKind::Let(c, u32_lit(span, last)))], Vec::new());
    for (k, &alt) in alts.iter().enumerate().take(last as usize) {
        let open = (k > 0).then(|| cmp(CmpOp::Eq, read.clone(), u32_lit(span, last)));
        let test = balanced(LogicOp::And, open.into_iter().chain(pat_test(lw, cx, alt, &at.e)?).collect(), span);
        let set = stmt(span, StmtKind::Assign(Place::Local(c), u32_lit(span, k as u32)));
        picks.push(match test {
            Some(t) => stmt(span, StmtKind::If(t, Block { stmts: vec![set], value: None }, Block::default())),
            None => set,
        });
    }
    let (mut each, mut lefts) = (Vec::with_capacity(alts.len()), Vec::new());
    for (k, &alt) in alts.iter().enumerate() {
        let (mut found, mut inner, mut left) = (Vec::new(), Vec::new(), Vec::new());
        let mut branch = Sink::Collect { found: &mut found, lets: &mut lets, picks: &mut inner, left: &mut left };
        bind(lw, cx, alt, at.clone(), true, &mut branch, None)?;
        if !inner.is_empty() {
            let taken = cmp(CmpOp::Eq, read.clone(), u32_lit(span, k as u32));
            picks.push(stmt(span, StmtKind::If(taken, Block { stmts: inner, value: None }, Block::default())));
        }
        left.iter_mut().for_each(|l| l.when.insert(0, (c, k as u32)));
        lefts.append(&mut left);
        each.push(found);
    }
    let first = each.first().cloned().unwrap_or_default();
    let whole = (at.place.clone(), at.e.ty);
    match sink {
        Sink::Clock => return Err(internal(span, "a choice in a constant pattern")),
        Sink::Emit(out) => {
            out.append(&mut lets);
            out.append(&mut picks);
        }
        Sink::Collect { lets: l, picks: p, left, .. } => {
            l.append(&mut lets);
            p.append(&mut picks);
            left.append(&mut lefts);
        }
    }
    let mut taken = Vec::new();
    for (l, span, at) in first {
        let mut places = Vec::with_capacity(each.len());
        for found in &each {
            let Some((.., b)) = found.iter().find(|b| b.0 == l) else {
                return Err(internal(span, "a binding of a choice of no branch (S-318)"));
            };
            places.push(b.place.clone().ok_or_else(|| internal(span, "a binding of a choice of no place"))?);
        }
        let pick = At { place: Some(Place::Pick { choice: Box::new(read.clone()), alts: places }), ..at };
        match sink {
            Sink::Clock => unreachable!(),
            Sink::Emit(out) => {
                if bind_local(lw, cx, (l, span), pick, out, late.as_deref_mut())? {
                    taken.push((l, lw.m.to_drop(cx.locals[l.0 as usize].ty)));
                }
            }
            Sink::Collect { found, .. } => found.push((l, span, pick)),
        }
    }
    let mut keys = Vec::new();
    unbound_in(cx, pat, &mut keys);
    if matches!(sink, Sink::Emit(_)) && keys.iter().any(|&u| cx.drops.discards(u)) {
        let whole = (whole.0.ok_or_else(|| internal(span, "a choice of no place"))?, whole.1);
        discard_choice(cx, keys, Choice { left: lefts, whole, taken });
    }
    Ok(())
}

/// The value pattern `pat` takes apart: of a refutable one `at`, a place;
/// a place `at` of a pattern that moves or drops a part too, whose parts
/// its bindings take (W8-04: the root of a `Move` or a `Drop` is no alias,
/// V-11): a local, or the element of a `for` at its `__i` (an element moves
/// with its array alone, §5.2), read again of the same value; else `at`
/// named once, by an alias of a place (its index evaluated once, §5.4).
fn whole(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    pat: PatId,
    at: At,
    refutable: bool,
    name: &str,
    sink: &mut Sink<'_>,
) -> R<At> {
    if matches!(sink, Sink::Clock) || refutable || at.place.is_some() && moves(lw, cx, pat)? {
        return Ok(at);
    }
    let Sink::Emit(out) = sink else { return Err(internal(at.e.span, "an irrefutable branch of a choice")) };
    Ok(At::of(name_value(cx, (at.e, at.place), out, (name, &mut lw.m)), at.how))
}

/// Whether pattern `pat` has a binding that takes what it is bound to (an
/// owned one of a type not Copy, [`bind_local`]) or drops a part it binds
/// to no name ([`discards`]).
pub(super) fn moves(lw: &mut Lowerer, cx: &FnCx, pat: PatId) -> R<bool> {
    let parts = |lw: &mut Lowerer, ps: &mut dyn Iterator<Item = PatId>| -> R<bool> {
        for p in ps {
            if moves(lw, cx, p)? {
                return Ok(true);
            }
        }
        Ok(false)
    };
    Ok(match &cx.ast.pat(pat).kind {
        PatKind::Bind(_) => cx.pat_local(pat).is_ok_and(|l| owning(lw, cx, l)),
        PatKind::Wild | PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Path(_) => discards(lw, cx, Unbound::Pat(pat))?,
        PatKind::Tuple(es) | PatKind::TupleStruct { elems: es, .. } | PatKind::Or(es) => {
            parts(lw, &mut es.iter().copied())?
        }
        PatKind::Struct { fields, .. } => {
            discards(lw, cx, Unbound::Pat(pat))? || parts(lw, &mut fields.iter().map(|f| f.1))?
        }
    })
}

/// Whether sema drops what `u` binds to no name (its `Discard` point) and
/// a part of it is of a type to drop at the instance (decision 1, 3).
fn discards(lw: &mut Lowerer, cx: &FnCx, u: Unbound) -> R<bool> {
    let Some(d) = cx.info.discards.get(&u).filter(|_| cx.drops.discards(u)) else { return Ok(false) };
    for &t in &d.tys {
        let ty = lw.core_ty(t, &cx.args, d.at)?;
        if lw.m.to_drop(ty) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The part `(place, ty)` that `u` binds to no name, recorded where sema
/// drops it ([`super::super::drops::discard`]).
pub(super) fn discard(cx: &mut FnCx, u: Unbound, part: (Place, CTy)) -> R<()> {
    if cx.drops.discards(u) {
        record(cx, vec![u], vec![part]);
    }
    Ok(())
}

/// Each key under the pattern `p`, its own too (of a choice, those it
/// binds to no name).
fn unbound_in(cx: &FnCx, p: PatId, keys: &mut Vec<Unbound>) {
    keys.push(Unbound::Pat(p));
    match &cx.ast.pat(p).kind {
        PatKind::Tuple(ps) | PatKind::TupleStruct { elems: ps, .. } | PatKind::Or(ps) => {
            ps.iter().for_each(|&q| unbound_in(cx, q, keys))
        }
        PatKind::Struct { fields, .. } => fields.iter().for_each(|&(_, q)| unbound_in(cx, q, keys)),
        PatKind::Bind(_) | PatKind::Wild | PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Path(_) => {}
    }
}

/// Whether the binding `l` owns what it is bound to, of a type not Copy:
/// it takes the place it is bound to ([`bind_local`]; but of a `Dup` and
/// of a path taken out, [`super::expr::take`]).
fn owning(lw: &mut Lowerer, cx: &FnCx, l: LocalId) -> bool {
    !borrowed(cx, l) && cx.locals.get(l.0 as usize).is_some_and(|x| !lw.m.copy(x.ty))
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
/// what it is bound to: of a type not Copy, it takes the place it is bound
/// to when it is one (W8-04, [`super::expr::take`]), of an arm with a guard
/// once it passes (`late`), an alias of the place here where it reads it.
/// Whether it takes the place, its `Move` (not a `Dup` nor a read of a
/// path taken out, of which V-11 keeps the root live: [`super::expr::take`];
/// of a choice, [`Choice`]'s `taken`, decided 1 of W8-06 U7b).
fn bind_local(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    (l, span): (LocalId, Span),
    at: At,
    out: &mut Vec<Stmt>,
    late: Option<&mut Late>,
) -> R<bool> {
    let Some(ty) = cx.locals.get(l.0 as usize).map(|x| x.ty) else {
        return Err(internal(span, "a binding of no local"));
    };
    cx.bind(l);
    let (borrowed, copy) = (borrowed(cx, l), lw.m.copy(ty));
    // Of a choice, a value read (no `Move`) is read of an alias of its
    // `Pick`, which no expression is (V-35).
    let at = match at.place {
        Some(p @ Place::Pick { .. }) if copy || !borrowed && super::expr::read_out(at.how) => {
            let t = cx.alias("__pick", ty, false);
            out.push(stmt(span, StmtKind::Alias(t, p)));
            At::of(local_expr(cx, t, span), at.how)
        }
        _ => at,
    };
    let (kind, s) = match at.place {
        Some(p) if borrowed && !copy => (LocalKind::Alias { write: false }, StmtKind::Alias(l, p)),
        Some(p) if !copy => {
            let value = super::expr::take(&mut lw.m, at.e, Some(p.clone()), at.how);
            let takes = matches!(value.kind, ExprKind::Move(_));
            let s = stmt(span, StmtKind::Let(l, value));
            cx.locals[l.0 as usize].kind = LocalKind::Value;
            let Some(late) = late else {
                out.push(s);
                return Ok(takes);
            };
            late.lets.push(s);
            let read = late.read.contains(&l.0).then(|| {
                let r = cx.alias(&cx.locals[l.0 as usize].name.clone(), ty, false);
                out.push(stmt(span, StmtKind::Alias(r, p.clone())));
                local_expr(cx, r, span)
            });
            late.bound.push((l.0, super::Guarded { place: p, read }));
            return Ok(takes);
        }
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
    Ok(false)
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
        // Of one that binds too: its branch is picked after ([`choice`]).
        PatKind::Or(alts) => {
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
    let head = super::expr::lower_head(lw, cx, scrutinee)?;
    let arm = &mut |lw: &mut Lowerer, cx: &mut FnCx, i: usize| {
        fit_value(lower_block_expr(lw, cx, arms[i].body)?, ty, &lw.m.tys)
    };
    let guard = &mut |lw: &mut Lowerer, cx: &mut FnCx, i: usize| {
        let g = arms[i].guard.ok_or_else(|| internal(arms[i].span, "the guard of an arm of none"))?;
        Ok(Block { stmts: Vec::new(), value: Some(Box::new(lower_expr(lw, cx, g)?)) })
    };
    lower_match_with(lw, cx, e, head, arms, ty, (arm, guard))
}

/// What the arms of [`lower_match_with`] are lowered by: of arm `i`, its
/// body, and its guard, the block of its value (and what goes before it).
pub(crate) type ArmParts<'f> = (
    &'f mut dyn FnMut(&mut Lowerer, &mut FnCx, usize) -> R<Block>,
    &'f mut dyn FnMut(&mut Lowerer, &mut FnCx, usize) -> R<Block>,
);

/// The test of the arm pattern `pat` against `place` (none: always), and
/// whether it binds ([`bind`]). One that uses an unsupported feature (S-67,
/// of a constant) never matches and binds nothing, so lowering reaches the
/// guard and the body.
pub(crate) fn arm_test(lw: &mut Lowerer, cx: &mut FnCx, pat: PatId, place: &Expr) -> R<(Option<Expr>, bool)> {
    let hole = Hole::Pat(cx.module, pat);
    if !lw.holes.contains(&hole) {
        return Ok((pat_test(lw, cx, pat, place).map_err(|f| at_hole(f, hole))?, true));
    }
    let span = cx.ast.pat(pat).span;
    cx.placeholder = true;
    Ok((Some(bool_lit(span, false)), false))
}

/// The `match` `e` of the lowered scrutinee `s`, of what its consumption
/// does (`how`, [`super::expr::lower_head`]), whose arm `i` has the body
/// `body(i)` and a guard the value of `guard(i)` ([`ArmParts`]), lowered
/// after the bindings of its pattern: of the flow body too, whose hoisted
/// fields its arms and its guards write (§11.3).
#[allow(clippy::too_many_arguments)]
pub(crate) fn lower_match_with(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    e: ExprId,
    (s, how): (Expr, Option<Outcome>),
    arms: &[ast::MatchArm],
    ty: CTy,
    (body, guard): ArmParts<'_>,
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
    let mut stmts = Vec::new();
    // Taken first where a guard or an arm writes it (R-548).
    let (s, how) = match &cx.expr(e).kind {
        AK::Match { scrutinee, .. } => super::expr::kept_head(lw, cx, *scrutinee, (s, how), &mut stmts, "__match"),
        _ => (s, how),
    };
    // Named where it is evaluated, its checks there, once (R-558).
    let place = materialize(cx, s, &mut stmts, "__match", &mut lw.m);
    if simple {
        let mut sw_arms = Vec::new();
        let mut default = None;
        for (i, arm) in arms.iter().enumerate() {
            let mut b = Vec::new();
            match &cx.ast.pat(arm.pat).kind {
                PatKind::Wild | PatKind::Bind(_) => {
                    let mark = cx.bound.len();
                    pat_bind(lw, cx, arm.pat, (&place, how), &mut b)?;
                    let body = body(lw, cx, i)?;
                    let body = super::super::drops::close(lw, cx, mark, body)?;
                    b.extend(body.stmts);
                    default = Some(Block { stmts: b, value: if want { body.value } else { None } });
                }
                _ => {
                    let (tag, _) = ctor_of(lw, cx, arm.pat, place.ty)?;
                    let mark = cx.bound.len();
                    pat_bind(lw, cx, arm.pat, (&place, how), &mut b)?;
                    let body = body(lw, cx, i)?;
                    let body = super::super::drops::close(lw, cx, mark, body)?;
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
        return Ok(in_block(stmts, sw));
    }
    // General path: the arms in order, until one leaves (R-554), cut at the
    // last arm of no guard. A value that reaches it is of its pattern (§7:
    // only those count to cover all), so it has no test, no path falls
    // through the `match`, and no later arm is reached. A later arm is
    // lowered still, so that the lowering says what it says of it (E0200,
    // E0422), and dropped: only a `match` past the limit of the steps of §7
    // has one, which no E0503 stops.
    let Some(last) = arms.iter().rposition(|a| a.guard.is_none()) else {
        return Err(internal(span, "a `match` checked whole of no arm of no guard"));
    };
    let mut exits = Vec::new();
    for i in 0..arms.len() {
        exits.push(lower_arm(lw, cx, (arms, i), (&place, how), (i == last, want, span), (body, guard))?);
    }
    exits.truncate(last + 1);
    Ok(in_block(stmts, Expr::new(ty, span, ExprKind::Exits { arms: exits })))
}

/// `e` after `stmts`, a block of them when there are some.
fn in_block(stmts: Vec<Stmt>, e: Expr) -> Expr {
    if stmts.is_empty() {
        return e;
    }
    let (ty, span) = (e.ty, e.span);
    Expr::new(ty, span, ExprKind::Block(Block { stmts, value: Some(Box::new(e)) }))
}

/// Of the general path of a `match` of `place` (of `how`, its head), arm
/// `i`: `if test { binds; [if guard] { body; leave v } }` (a guard may fall
/// through to the next arm), of no test when `last` (the last arm of no
/// guard), its value `v` the value of the `Exits` when `want` (none of a
/// body that diverges). The owned bindings of a type not Copy of an arm
/// with a guard are bound once it passes (`Late`): in it, each it reads
/// ([`guard_reads`]) is read by an alias of its place (`FnCx::guarded`).
fn lower_arm(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    (arms, i): (&[ast::MatchArm], usize),
    (place, how): (&Expr, Option<Outcome>),
    (last, want, span): (bool, bool, Span),
    (body, guard): ArmParts<'_>,
) -> R<Block> {
    let arm = &arms[i];
    // Made of the last too: of a pattern of no lowering, `arm_test` says so (E0200).
    let (test, binds) = arm_test(lw, cx, arm.pat, place)?;
    let test = test.filter(|_| !last);
    let mut late = Late { read: arm.guard.map(|g| guard_reads(cx, g)).unwrap_or_default(), ..Late::default() };
    let (mut inner, mark) = (Vec::new(), cx.bound.len());
    if binds {
        let at = At::of(place.clone(), how);
        let late = arm.guard.is_some().then_some(&mut late);
        bind(lw, cx, arm.pat, at, true, &mut Sink::Emit(&mut inner), late)?;
    }
    // Its bindings at the end of the body, in the guard's `If` (bound there).
    let body = body(lw, cx, i)?;
    let body = super::super::drops::close(lw, cx, mark, body)?;
    let diverges = body.diverges();
    let mut body_stmts = std::mem::take(&mut late.lets);
    body_stmts.extend(body.stmts);
    // Of a body that diverges, its value (a panic) is evaluated where it is.
    let value = match (want && !diverges, body.value) {
        (true, Some(v)) => Some(*v),
        (true, None) => return Err(internal(span, "match arm without a value")),
        (false, v) => {
            v.into_iter().for_each(|v| push_expr_stmt(*v, &mut body_stmts));
            None
        }
    };
    if !diverges {
        body_stmts.push(stmt(span, StmtKind::Leave(value)));
    }
    match arm.guard {
        Some(_) => {
            // Of the bindings of this arm alone: a guard in it adds its own.
            let keys: Vec<u32> = late.bound.iter().map(|b| b.0).collect();
            cx.guarded.extend(late.bound);
            let gc = guard(lw, cx, i);
            for k in &keys {
                cx.guarded.remove(k);
            }
            let Block { stmts: before, value: Some(gc) } = gc? else {
                return Err(internal(span, "a guard of no value"));
            };
            inner.extend(before);
            inner.push(stmt(span, StmtKind::If(*gc, Block { stmts: body_stmts, value: None }, Block::default())));
        }
        None => inner.extend(body_stmts),
    }
    let stmts = match test {
        Some(t) => {
            // Of a test of a part of no atom, on a subject of a leaf to drop,
            // its tags outside (R-590): V-11 reads them where the arm leaves.
            let tags = match tags_of(&t) {
                (Some(tags), true) if lw.m.to_drop(place.ty) => Some(tags),
                _ => None,
            };
            let arm = stmt(span, StmtKind::If(t, Block { stmts: inner, value: None }, Block::default()));
            vec![match tags {
                Some(tags) => stmt(span, StmtKind::If(tags, Block { stmts: vec![arm], value: None }, Block::default())),
                None => arm,
            }]
        }
        None => inner,
    };
    Ok(Block { stmts, value: None })
}

/// Of the test `t` of an arm, its atoms of tags alone ([`Expr::tag_atom`];
/// `&&` of either side, `||` of both; none: no atom to keep), and whether
/// a part of it is of no atom (no comparison and no literal: the `==` of a
/// `FixedStr`, which the normal form evaluates apart, R-590). The atoms
/// kept are those V-11 reads a fact of (`held_tags`, `verify/owned/facts.rs`):
/// were it to read an atom of another form, this keeps it too.
fn tags_of(t: &Expr) -> (Option<Expr>, bool) {
    match &t.kind {
        ExprKind::Logic { op, lhs, rhs } => {
            let ((a, x), (b, y)) = (tags_of(lhs), tags_of(rhs));
            let both = |a, b| balanced(*op, vec![a, b], t.span);
            let tags = match (op, a, b) {
                (_, Some(a), Some(b)) => both(a, b),
                (LogicOp::And, a, b) => a.or(b),
                (LogicOp::Or, ..) => None,
            };
            (tags, x || y)
        }
        ExprKind::Cmp { .. } | ExprKind::Lit(_) => (t.tag_atom().map(|_| t.clone()), false),
        _ => (None, true),
    }
}

/// The locals the guard `g` reads, of the walk of it once.
fn guard_reads(cx: &FnCx, g: ExprId) -> std::collections::HashSet<u32> {
    let (mut read, mut work) = (std::collections::HashSet::new(), vec![g]);
    while let Some(e) = work.pop() {
        if let Some(Target::Local(l)) = cx.info.targets.get(&e) {
            read.insert(l.0);
        }
        work.extend(cx.ast.work_exprs(e));
    }
    read
}
