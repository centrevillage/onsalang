//! The table of `effects::own` row by row (W8-03): what a node does itself,
//! its children not counted, and `repeatable`, `pure` and `takes` of a tree;
//! `unnamed`, what the lowering reads again with no name (R-558).

use onsa_diag::{FileId, Span};

use crate::effects::{Own, own, pure, repeatable, takes, unnamed};
use crate::ir::*;
use crate::prim::{CheckedOp, GenOp, MathFn, Prim};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn lit(ty: CTy, n: i128) -> Expr {
    Expr::new(ty, sp(), ExprKind::Lit(Lit::Int(n)))
}

fn local(ty: CTy) -> Expr {
    Expr::new(ty, sp(), ExprKind::Local(LocalId(0)))
}

fn bin(op: BinOp, overflow: Overflow, lhs: Expr, rhs: Expr) -> Expr {
    Expr::new(lhs.ty, sp(), ExprKind::Binary { op, overflow, lhs: Box::new(lhs), rhs: Box::new(rhs) })
}

#[test]
fn each_row_of_the_table_of_own() {
    use Own::{Effect, Panics, Pure, Writes};
    let tys = Types::default();
    let (i32_, u8_, f32_) = (Types::int(IntKind::I32), Types::int(IntKind::U8), Types::float(FloatKind::F32));
    let of = |kind| own(&Expr::new(Types::U32, sp(), kind), &tys);
    // Integer operators, by the right operand (§3.4).
    let x = || local(i32_);
    let rows = [
        (bin(BinOp::Add, Overflow::Checked, x(), x()), Panics),
        (bin(BinOp::Mul, Overflow::Wrap, x(), x()), Pure),
        (bin(BinOp::Sub, Overflow::Sat, x(), x()), Pure),
        (bin(BinOp::Div, Overflow::Checked, x(), x()), Panics),
        (bin(BinOp::Add, Overflow::Known, x(), x()), Pure),
        (bin(BinOp::Div, Overflow::Checked, x(), lit(i32_, 0)), Panics),
        (bin(BinOp::Div, Overflow::Checked, x(), lit(i32_, -1)), Panics),
        (bin(BinOp::Div, Overflow::Checked, x(), lit(i32_, 3)), Pure),
        (bin(BinOp::Div, Overflow::Checked, local(u8_), lit(u8_, 255)), Pure),
        (bin(BinOp::Rem, Overflow::Checked, x(), lit(i32_, 0)), Panics),
        // `MIN % -1` is 0 (§3.4).
        (bin(BinOp::Rem, Overflow::Checked, x(), lit(i32_, -1)), Pure),
        (bin(BinOp::Shl, Overflow::Checked, x(), local(Types::U32)), Panics),
        (bin(BinOp::Shl, Overflow::Checked, x(), lit(Types::U32, 31)), Pure),
        (bin(BinOp::Shr, Overflow::Checked, x(), lit(Types::U32, 32)), Panics),
        (bin(BinOp::Shr, Overflow::Checked, local(u8_), lit(Types::U32, 7)), Pure),
        (bin(BinOp::Shl, Overflow::Checked, local(u8_), lit(Types::U32, 8)), Panics),
        (bin(BinOp::BitXor, Overflow::Checked, x(), x()), Pure),
        (bin(BinOp::Div, Overflow::Checked, local(f32_), local(f32_)), Pure),
        (Expr::new(i32_, sp(), ExprKind::Unary(UnOp::Neg, Box::new(x()))), Panics),
        (Expr::new(f32_, sp(), ExprKind::Unary(UnOp::Neg, Box::new(local(f32_)))), Pure),
        (Expr::new(i32_, sp(), ExprKind::Unary(UnOp::Not, Box::new(x()))), Pure),
    ];
    for (e, want) in &rows {
        assert_eq!(own(e, &tys), *want, "{e:?}");
    }
    let index = |bounds| ExprKind::Index { base: Box::new(local(Types::U32)), index: Box::new(x()), bounds };
    assert_eq!(of(index(Bounds::Checked)), Panics);
    assert_eq!(of(index(Bounds::Known)), Pure);
    let arg = |mode| Arg { mode, expr: local(Types::U32) };
    assert_eq!(
        of(ExprKind::Call { callee: Callee::Fn(FnId(0)), args: vec![arg(Mode::Borrow), arg(Mode::Move)] }),
        Effect
    );
    assert_eq!(
        of(ExprKind::Call { callee: Callee::Fn(FnId(0)), args: vec![arg(Mode::Borrow), arg(Mode::Inout)] }),
        Writes
    );
    let prim = |prim: Prim, mode| ExprKind::Prim { prim, args: vec![arg(mode)] };
    assert_eq!(of(prim(Prim::IntMin(IntKind::I32), Mode::Inout)), Writes);
    // Each row of `Prim::effect`.
    let (fk, ik) = (FloatKind::F32, IntKind::I32);
    let prims = [
        (Prim::Math(MathFn::Sqrt, fk), Pure),
        (Prim::IntAbs(ik), Panics),
        (Prim::IntMin(ik), Pure),
        (Prim::IntMax(ik), Pure),
        (Prim::NarrowParts { from: ik, to: IntKind::U8 }, Pure),
        (Prim::IntToFloat { from: ik, to: fk }, Pure),
        (Prim::FloatToFloat { from: fk, to: FloatKind::F64 }, Pure),
        (Prim::TruncToInt { from: fk, to: ik, sat: true }, Pure),
        (Prim::TruncToInt { from: fk, to: ik, sat: false }, Panics),
        (Prim::ToBits(fk), Pure),
        (Prim::FromBits(fk), Pure),
        (Prim::Parts(CheckedOp::Div, ik), Pure),
        (Prim::DivEuclid(ik), Panics),
        (Prim::RemEuclid(ik), Panics),
        (Prim::IsNan(fk), Pure),
        (Prim::IsFinite(fk), Pure),
        (Prim::Len, Pure),
        (Prim::Slice, Panics),
        (Prim::StrLen, Pure),
        (Prim::Fill, Effect),
        (Prim::AddFrom, Effect),
        (Prim::CopyFrom, Effect),
        (Prim::BufFilled, Effect),
        (Prim::BufZeroed, Effect),
        (Prim::AssertNear, Effect),
        (Prim::Check, Effect),
        (Prim::Gen(GenOp::U32), Panics),
        (Prim::BytesDefault, Effect),
    ];
    for (p, want) in prims {
        assert_eq!(of(prim(p.clone(), Mode::Borrow)), want, "{p:?}");
    }
    let panic = ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: Vec::new() };
    assert_eq!(of(panic), Effect);
    assert_eq!(of(ExprKind::Block(Block::default())), Effect);
    assert_eq!(of(ExprKind::Cast(Box::new(local(u8_)))), Pure);
    // A tree: a panic of an operand may be repeated, a call not.
    let div = bin(BinOp::Div, Overflow::Checked, x(), x());
    assert!(repeatable(&div, &tys));
    let call = Expr::new(i32_, sp(), ExprKind::Call { callee: Callee::Fn(FnId(0)), args: Vec::new() });
    assert!(!repeatable(&bin(BinOp::Add, Overflow::Wrap, x(), call), &tys));
}

/// W8-04 U3-0: a tree a node of which takes or copies the value of a place
/// (`Move`, `Dup`), in a block too, is neither repeatable nor pure; `own`
/// counts each of them `Pure` still (V-10).
#[test]
fn a_tree_that_takes_is_not_repeatable_nor_pure() {
    let tys = Types::default();
    let u = || local(Types::U32);
    let at = |kind| Expr::new(Types::U32, sp(), kind);
    let mv = || at(ExprKind::Move(Place::Local(LocalId(0))));
    let dup = || at(ExprKind::Dup(Place::Local(LocalId(0))));
    let tuple = |a| at(ExprKind::Tuple(vec![a, lit(Types::U32, 3)]));
    let field = |b| at(ExprKind::Field { base: Box::new(b), index: 1 });
    let block = |v| at(ExprKind::Block(Block { stmts: Vec::new(), value: Some(Box::new(v)) }));
    let add = |a, b| bin(BinOp::Add, Overflow::Wrap, a, b);
    let checked = |a, b| bin(BinOp::Add, Overflow::Checked, a, b);
    // The tree, whether it takes, is repeatable and is pure.
    let rows = [
        (u(), false, true, true),
        (mv(), true, false, false),
        (dup(), true, false, false),
        (field(tuple(mv())), true, false, false),
        (field(tuple(u())), false, true, true),
        (add(u(), mv()), true, false, false),
        (add(u(), u()), false, true, true),
        (checked(dup(), u()), true, false, false),
        (checked(u(), u()), false, true, false),
        (block(u()), false, false, false),
        (block(mv()), true, false, false),
    ];
    for (e, t, r, p) in &rows {
        assert_eq!((takes(e), repeatable(e, &tys), pure(e, &tys)), (*t, *r, *p), "{e:?}");
    }
    assert_eq!((own(&mv(), &tys), own(&dup(), &tys)), (Own::Pure, Own::Pure));
}

/// W8-06 (R-558): a local, or an element of one or of a constant at
/// literals or named constants (`bounds::const_int`, of a computed value
/// too) below the lengths, needs no name; at a literal or a constant out of
/// range (of an array of none too), at a variable (under a field too), at
/// an index of a `Buf`, or a constant of no one value, it is named; of a
/// nested chain, every step is asked.
#[test]
fn what_needs_no_name_panics_nowhere_read_again() {
    let mut m = Module::default();
    let arr = m.tys.intern(TyKind::Array(Types::U32, 4));
    let grid = m.tys.intern(TyKind::Array(arr, 2));
    let buf = m.tys.intern(TyKind::Buf(Types::U32));
    let consts = [("IN", lit(Types::U32, 3)), ("OUT", lit(Types::U32, 4)), ("CALLED", local(Types::U32))];
    for (name, init) in consts {
        m.consts.push(ConstDef::new(name.into(), Types::U32, init.span, onsa_sema::DefId(0), ConstInit::Expr(init)));
    }
    let konst = |c: u32| Expr::new(Types::U32, sp(), ExprKind::Const(ConstId(c)));
    let at = |base: Expr, index: Expr| {
        let ty = match base.ty {
            t if t == grid => arr,
            _ => Types::U32,
        };
        Expr::new(ty, sp(), ExprKind::Index { base: Box::new(base), index: Box::new(index), bounds: Bounds::Checked })
    };
    let xs = || Expr::new(arr, sp(), ExprKind::Local(LocalId(0)));
    let g = || Expr::new(grid, sp(), ExprKind::Local(LocalId(1)));
    let b = || Expr::new(buf, sp(), ExprKind::Local(LocalId(2)));
    let table = || Expr::new(arr, sp(), ExprKind::Const(ConstId(3)));
    m.consts.push(ConstDef::new(
        "T".into(),
        arr,
        sp(),
        onsa_sema::DefId(0),
        ConstInit::Expr(Expr::new(arr, sp(), ExprKind::Repeat { elem: Box::new(lit(Types::U32, 0)), n: 4 })),
    ));
    let sum = |a: i128, b: i128| {
        let (lhs, rhs) = (Box::new(lit(Types::U32, a)), Box::new(lit(Types::U32, b)));
        Expr::new(Types::U32, sp(), ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Checked, lhs, rhs })
    };
    for (name, init) in [("SUM", sum(1, 2)), ("OVER", sum(1, 3)), ("CHAIN", konst(4))] {
        m.consts.push(ConstDef::new(name.into(), Types::U32, init.span, onsa_sema::DefId(0), ConstInit::Expr(init)));
    }
    let none = m.tys.intern(TyKind::Array(Types::U32, 0));
    let pair = m.tys.intern(TyKind::Tuple(vec![Types::U32, Types::U32].into()));
    let pairs = m.tys.intern(TyKind::Array(pair, 4));
    let empty = || Expr::new(none, sp(), ExprKind::Local(LocalId(3)));
    let ps = || Expr::new(pairs, sp(), ExprKind::Local(LocalId(4)));
    let of_pair = |index: Expr| {
        let p = Expr::new(
            pair,
            sp(),
            ExprKind::Index { base: Box::new(ps()), index: Box::new(index), bounds: Bounds::Checked },
        );
        Expr::new(Types::U32, sp(), ExprKind::Field { base: Box::new(p), index: 1 })
    };
    let u = || lit(Types::U32, 1);
    let rows = [
        (at(xs(), konst(4)), true),
        (at(xs(), konst(6)), true),
        (of_pair(lit(Types::U32, 3)), true),
        (at(xs(), konst(5)), false),
        (at(empty(), lit(Types::U32, 0)), false),
        (of_pair(local(Types::U32)), false),
        (xs(), true),
        (at(xs(), lit(Types::U32, 3)), true),
        (at(xs(), konst(0)), true),
        (at(table(), lit(Types::U32, 0)), true),
        (at(table(), konst(0)), true),
        (at(at(g(), lit(Types::U32, 1)), konst(0)), true),
        (at(xs(), lit(Types::U32, 4)), false),
        (at(xs(), konst(1)), false),
        (at(xs(), konst(2)), false),
        (at(table(), lit(Types::U32, 4)), false),
        (at(xs(), local(Types::U32)), false),
        (at(b(), lit(Types::U32, 0)), false),
        (at(at(g(), lit(Types::U32, 2)), lit(Types::U32, 0)), false),
        (at(at(g(), local(Types::U32)), lit(Types::U32, 0)), false),
        (at(at(g(), lit(Types::U32, 1)), lit(Types::U32, 4)), false),
        (u(), false),
    ];
    for (e, want) in &rows {
        assert_eq!(unnamed(e, &m), *want, "{e:?}");
    }
}
