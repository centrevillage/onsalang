//! What evaluating a node of Core does besides giving its value (D-03: the
//! classification of the operations is in this one place, W8-03): the
//! lowering asks whether an expression may be evaluated twice
//! ([`repeatable`]), and the interpreter stops with an internal error when a
//! node it classifies [`Own::Pure`] panics.

use crate::ir::{
    Arg, BinOp, Bounds, Expr, ExprKind, Lit, LocalId, Mode, Module, Overflow, Place, Stmt, StmtKind, TyKind, Types,
    UnOp,
};
use crate::prim::PrimEffect;
use crate::walk::{Child, Shape, expr_children, place_children, shape, walk_expr};

/// What a node does itself, its children not counted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Own {
    /// Nothing but its value.
    Pure,
    /// It may panic, and has no other effect.
    Panics,
    /// An effect: a call, a primitive that writes or allocates, a panic; and
    /// the forms of statements (`Block`, `IfExpr`, `Switch`, `Exits`, `Build`), which only a
    /// statement position holds once the tree is normal.
    Effect,
    /// It writes a place: a call or a primitive with an `inout` argument.
    Writes,
}

/// What `e` does itself (`tys`: the types of its module). Without a `_`, so
/// that a new form must say.
pub fn own(e: &Expr, tys: &Types) -> Own {
    match &e.kind {
        // Reserve a panic point before normalization decides the order (V-10).
        ExprKind::ConstOnPath(_) => Own::Panics,
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Const(_)
        | ExprKind::Unset
        | ExprKind::Cast(_)
        | ExprKind::Field { .. }
        | ExprKind::EventRead(..)
        | ExprKind::Tag(_)
        | ExprKind::Payload { .. }
        | ExprKind::SpanOf(_)
        | ExprKind::FnRef(_)
        | ExprKind::Closure { .. }
        | ExprKind::AsClosure(_)
        | ExprKind::Struct { .. }
        | ExprKind::Event { .. }
        | ExprKind::Variant { .. }
        | ExprKind::Array(_)
        | ExprKind::Repeat { .. }
        | ExprKind::Tuple(_)
        | ExprKind::Logic { .. }
        | ExprKind::Cmp { .. } => Own::Pure,
        // Taking or copying a value is no effect to observe (V-11 sees a use
        // of a place gone); its place is a child.
        ExprKind::Move(_) | ExprKind::Dup(_) | ExprKind::RefOf(_) => Own::Pure,
        // `-MIN`; of a float, IEEE.
        ExprKind::Unary(UnOp::Neg, _) if tys.is_int(e.ty) => Own::Panics,
        ExprKind::Unary(..) => Own::Pure,
        ExprKind::Binary { op, overflow, lhs, rhs } => match tys.kind(lhs.ty) {
            TyKind::Int(k) => binary(*op, *overflow, (k.bits(), k.signed()), rhs),
            _ => Own::Pure,
        },
        ExprKind::Index { bounds, .. } => match bounds {
            Bounds::Checked => Own::Panics,
            Bounds::Known => Own::Pure,
        },
        ExprKind::Call { args, .. } => writes_or(args, Own::Effect),
        ExprKind::Prim { prim, args } => writes_or(
            args,
            match prim.effect() {
                PrimEffect::Pure => Own::Pure,
                PrimEffect::Panics => Own::Panics,
                PrimEffect::Effect => Own::Effect,
            },
        ),
        ExprKind::Panic { .. }
        | ExprKind::Block(_)
        | ExprKind::IfExpr { .. }
        | ExprKind::Switch { .. }
        | ExprKind::Exits { .. }
        | ExprKind::Build { .. } => Own::Effect,
    }
}

/// An integer operator `op` on operands of `bits` bits, signed or not, of
/// the right operand `rhs` (§3.4): a `/` or `%` by a literal other than 0
/// (a `/` of a signed type, other than -1 too) and a shift by a literal
/// below the width cannot panic.
fn binary(op: BinOp, overflow: Overflow, (bits, signed): (u32, bool), rhs: &Expr) -> Own {
    let lit = match rhs.kind {
        ExprKind::Lit(Lit::Int(n)) => Some(n),
        _ => None,
    };
    let safe = match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => match overflow {
            Overflow::Checked => false,
            // Proved not to overflow (V-41).
            Overflow::Known | Overflow::Wrap | Overflow::Sat => true,
        },
        // `MIN / -1` does not fit; `MIN % -1` is 0 (§3.4).
        BinOp::Div => lit.is_some_and(|n| n != 0 && !(signed && n == -1)),
        BinOp::Rem => lit.is_some_and(|n| n != 0),
        BinOp::Shl | BinOp::Shr => lit.is_some_and(|n| (0..i128::from(bits)).contains(&n)),
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => true,
    };
    if safe { Own::Pure } else { Own::Panics }
}

/// Whether `e` is a form of statements (`Block`, `IfExpr`, `Switch`, `Exits`, `Build`), which
/// [`own`] counts [`Own::Effect`].
pub fn form(e: &Expr) -> bool {
    shape(e) == Shape::Form
}

/// Whether `e` stands only at a root of the normal form (V-09): a form of
/// statements or a node that writes, which at a position of a tree goes to
/// a `let __t` before (R1).
pub fn rooted(e: &Expr, tys: &Types) -> bool {
    form(e) || own(e, tys) == Own::Writes
}

/// What statement `s` does itself, its children not counted: a loop or a
/// way out is `Effect` (a form with one acts, W8-03), an assignment
/// `Writes`. Without a `_`, so that a new statement must say.
pub fn stmt(s: &Stmt) -> Own {
    match s.kind {
        StmtKind::While(..)
        | StmtKind::ForRange { .. }
        | StmtKind::Break(_)
        | StmtKind::Continue(_)
        | StmtKind::Leave(_)
        | StmtKind::Return(_)
        // It frees, or calls its `__drop`.
        | StmtKind::Drop { .. } => Own::Effect,
        StmtKind::Assign(..) => Own::Writes,
        StmtKind::Let(..) | StmtKind::Alias(..) | StmtKind::Expr(_) | StmtKind::If(..) => Own::Pure,
    }
}

/// What the step `p` of a place does itself: a checked index may panic.
pub fn place(p: &Place) -> Own {
    match p {
        Place::Index(_, _, _, Bounds::Checked) => Own::Panics,
        Place::Index(_, _, _, Bounds::Known) | Place::Local(_) | Place::Field(..) | Place::Payload(..) => Own::Pure,
        // It chooses; the check of an index of an alt is of the alt.
        Place::Pick { .. } => Own::Pure,
    }
}

/// [`Own::Writes`] when an argument is `inout`, else `other`.
fn writes_or(args: &[Arg], other: Own) -> Own {
    if args.iter().any(|a| a.mode == Mode::Inout) { Own::Writes } else { other }
}

/// Whether evaluating `e` a second time gives the same value or the same
/// panic, in the same order (what the lowering may evaluate again, V-23): no
/// node of it has an effect, writes or is a form of statements.
/// None takes the value of a place ([`takes`]): evaluated again, it would
/// take what it took already.
pub fn repeatable(e: &Expr, tys: &Types) -> bool {
    every(e, tys, |o| matches!(o, Own::Pure | Own::Panics)) && !takes(e)
}

/// Whether a node of `e`, in its blocks too, is a `Move` or a `Dup`: it
/// takes or copies the value of a place, which [`own`] counts `Pure` (V-10)
/// but which is not to be evaluated twice ([`repeatable`]) nor dropped
/// ([`pure`]): the place is gone or its value is shared (V-11, V-12).
pub fn takes(e: &Expr) -> bool {
    let mut any = false;
    walk_expr(e, &mut |x| any |= crate::paths::whole(x).is_some());
    any
}

/// Whether `e` is a literal or a constant: its evaluation does nothing, and
/// read again it gives the same value (an index the lowering never binds to
/// a temporary, an operand dropped where only its effects are kept).
pub fn steady(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Lit(_) | ExprKind::Const(_))
}

/// Whether `e` is a local, or of one a field or an element at a [`steady`]
/// index: read again, the same place, but for a write of its local
/// between, which the positions that read it again do not allow (E0715).
/// A literal is a value, which a view cannot read.
pub fn bare(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Local(_) => true,
        ExprKind::Field { base, .. } => bare(base),
        ExprKind::Index { base, index, .. } => steady(index) && bare(base),
        _ => false,
    }
}

/// Whether `e` needs no name to be read more than once, or not at all (the
/// lowering's `materialize`, W8-06): a [`bare`] place or a chain on a
/// constant ([`Expr::const_chain`], written by nothing) that panics
/// nowhere ([`in_range`]). Another is named, so that the check of its
/// index is made where it is evaluated, once (§3.5, S-1274), also where a
/// position reads it under a condition or not at all (R-558).
pub fn unnamed(e: &Expr, m: &Module) -> bool {
    (bare(e) || e.const_chain()) && in_range(e, m)
}

/// Whether each index of the steps of `e` down to its root is a literal or
/// a constant ([`crate::bounds::const_int`]) below the length of its array:
/// no index of it panics.
pub fn in_range(e: &Expr, m: &Module) -> bool {
    match &e.kind {
        ExprKind::Field { base, .. } | ExprKind::Payload { base, .. } => in_range(base, m),
        ExprKind::Index { base, index, .. } => {
            let at = match index.kind {
                ExprKind::Lit(Lit::Int(i)) => u64::try_from(i).ok(),
                ExprKind::Const(c) => crate::bounds::const_int(m, c),
                _ => None,
            };
            let below = match m.tys.kind(base.ty) {
                TyKind::Array(_, n) => at.is_some_and(|i| i < u64::from(*n)),
                _ => false,
            };
            below && in_range(base, m)
        }
        _ => true,
    }
}

/// Whether `e` may be an end of a `ForRange` in the normal form (V-24): a
/// literal, a constant, or a local `kept` takes: one of a value of its own
/// (`LocalKind::Value`), which the body does not write (the normalization
/// keeps one nothing in the function writes; the verifier sees the writes).
pub fn end(e: &Expr, kept: impl Fn(LocalId) -> bool) -> bool {
    steady(e) || matches!(e.kind, ExprKind::Local(l) if kept(l))
}

/// Whether no node of `e` writes a place: none of [`Own::Writes`] and no
/// form of statements, whose statements may write (`every` sees a block).
pub fn writes_none(e: &Expr, tys: &Types) -> bool {
    every(e, tys, |o| o != Own::Writes)
}

/// Whether evaluating `e` gives its value and does nothing else: no node of
/// it may panic, has an effect or writes, and none [`takes`].
pub fn pure(e: &Expr, tys: &Types) -> bool {
    every(e, tys, |o| o == Own::Pure) && !takes(e)
}

/// Whether what every node of `e` does itself is `ok`.
fn every(e: &Expr, tys: &Types, ok_own: fn(Own) -> bool) -> bool {
    let mut ok = ok_own(own(e, tys));
    expr_children(e, &mut |c| ok = ok && every_child(c, tys, ok_own));
    ok
}

/// [`every`] of a child: of a place (of a `Move`, a `Dup`), each step and index.
fn every_child(c: Child<'_>, tys: &Types, ok_own: fn(Own) -> bool) -> bool {
    match c {
        Child::Expr(x, ..) => every(x, tys, ok_own),
        Child::Place(p, role) => {
            let mut ok = ok_own(place(p));
            place_children(p, role, &mut |c| ok = ok && every_child(c, tys, ok_own));
            ok
        }
        // Not a guard: a block is a child of the forms of statements only,
        // which are `Effect` already.
        Child::Block(..) => false,
    }
}
