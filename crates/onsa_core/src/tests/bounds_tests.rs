//! The intervals of the indexes (`bounds/`, §9.2, S-1264 P2): each rule of
//! the list of `Env::interval` at its edge, in a Core made by hand, both by
//! the stage (does it make the index `Known`) and by the verifier (does it
//! take the index `Known`, V-25): the two read the same functions (D-15), so
//! each case asks both and they must agree. V-28: the variable of a `for` is
//! not written in its body. And the stage on Core lowered from a source.

use onsa_diag::{FileId, Span};

use crate::bounds::Val::{self, Never, Of};
use crate::ir::*;
use crate::lower::flow::Given;
use crate::prim::Prim;
use crate::walk::{
    ChildMut, PartMut, Role, block_children_mut, expr_children_mut, place_children_mut, stmt_children_mut,
};
use crate::{Rule, verify};

const U8_: CTy = Types::int(IntKind::U8);
const U16_: CTy = Types::int(IntKind::U16);

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn int(ty: CTy, n: i128) -> Expr {
    Expr::new(ty, sp(), ExprKind::Lit(Lit::Int(n)))
}

fn u32_(n: i128) -> Expr {
    int(Types::U32, n)
}

fn local(ty: CTy, l: u32) -> Expr {
    Expr::new(ty, sp(), ExprKind::Local(LocalId(l)))
}

fn bin(op: BinOp, overflow: Overflow, a: Expr, b: Expr) -> Expr {
    Expr::new(a.ty, sp(), ExprKind::Binary { op, overflow, lhs: Box::new(a), rhs: Box::new(b) })
}

fn cast(e: Expr) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Cast(Box::new(e)))
}

fn stmt(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

/// `for l in lo..<hi` (`..=` when `inclusive`) of the body `stmts`.
fn for_(l: u32, lo: Expr, hi: Expr, inclusive: bool, stmts: Vec<Stmt>) -> Stmt {
    let body = Block { stmts, value: None };
    stmt(StmtKind::ForRange { local: LocalId(l), lo, hi, body, inclusive })
}

/// The statement that reads `xs[index]`, of the parameter `xs` (local 0),
/// checked: `if xs[index] == 0 {}`, which the stage does not drop (R-533).
fn read(base: CTy, index: Expr) -> Stmt {
    let xs = Box::new(local(base, 0));
    let x = Expr::new(Types::U32, sp(), ExprKind::Index { base: xs, index: Box::new(index), bounds: Bounds::Checked });
    let zero = Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(x), rhs: Box::new(u32_(0)) });
    stmt(StmtKind::If(zero, Block::default(), Block::default()))
}

/// A module of the function `g(xs: base)`, of the other locals `tys` (from
/// local 1) and the statements `stmts`, made by `make` given the type of `xs`.
fn module(base: TyKind, tys: &[CTy], make: impl FnOnce(CTy) -> Vec<Stmt>) -> Module {
    let mut m = Module::default();
    let base = m.tys.intern(base);
    let ty = |t: &CTy| Local::value("l", *t);
    let locals = std::iter::once(Local::value("xs", base)).chain(tys.iter().map(ty)).collect();
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "g".into(),
        params: vec![Param { local: LocalId(0), mode: Mode::Borrow, ty: base }],
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals,
        body: Some(Block { stmts: make(base), value: None }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    m.fill_all_facts();
    m
}

/// The bounds of every index of the bodies of `m`, each changed by `f`.
pub(super) fn each_index(m: &mut Module, f: &mut dyn FnMut(&mut Bounds)) {
    fn child(c: ChildMut<'_>, f: &mut dyn FnMut(&mut Bounds)) {
        match c {
            ChildMut::Expr(x, ..) => {
                expr_children_mut(x, &mut |c| child(c, f));
                if let ExprKind::Index { bounds, .. } = &mut x.kind {
                    f(bounds);
                }
            }
            ChildMut::Block(b, ..) => block_children_mut(b, Role::Read, &mut |p| match p {
                PartMut::Stmt(s) => stmt_children_mut(s, &mut |c| child(c, f)),
                PartMut::Value(v, _) => child(ChildMut::Expr(v, crate::walk::Eval::Always, Role::Read), f),
            }),
            ChildMut::Place(p, role) => {
                place_children_mut(p, role, &mut |c| child(c, f));
                if let Place::Index(_, _, _, bounds) = p {
                    f(bounds);
                }
            }
        }
    }
    for def in &mut m.fns {
        if let Some(b) = &mut def.body {
            child(ChildMut::Block(b, crate::walk::Scope::Opens, crate::walk::Eval::Always), f);
        }
    }
}

/// Whether the index of `m` is proved in range: the stage makes it `Known`
/// exactly when the verifier takes it `Known` (else it rejects it by V-25).
fn proved(m: &Module) -> bool {
    let mut marked = m.clone();
    crate::bounds::module(&mut marked);
    verify(&marked).unwrap_or_else(|e| panic!("{e}"));
    all_proved(m, &marked, 1)
}

/// Whether the stage proved all the indexes of `marked` (from `m`), of which
/// all but one at most are proved (`n` in all): exactly when the verifier
/// takes all of `m` `Known` (else it rejects them by V-25).
pub(super) fn all_proved(m: &Module, marked: &Module, n: usize) -> bool {
    let (mut known, mut all) = (0, m.clone());
    each_index(&mut marked.clone(), &mut |b| known += usize::from(*b == Bounds::Known));
    each_index(&mut all, &mut |b| *b = Bounds::Known);
    let taken = verify(&all);
    if let Err(e) = &taken {
        assert_eq!(e.rule, Rule::V25, "{e}");
    }
    assert!(known + 1 >= n && known <= n, "{known} of {n} indexes");
    assert_eq!(known == n, taken.is_ok(), "the stage and the verifier: {taken:?}");
    known == n
}

/// Of `m` whose indexes are all where nothing runs:
/// the verifier takes them all `Known` (all is proved there, V-25), and the
/// stage leaves them all `Checked` ([`crate::bounds::Env::runs`]).
pub(super) fn kept(m: &Module) {
    let (mut marked, mut all) = (m.clone(), m.clone());
    crate::bounds::module(&mut marked);
    let (mut known, mut n) = (0, 0);
    each_index(&mut marked, &mut |b| known += usize::from(*b == Bounds::Known));
    each_index(&mut all, &mut |b| (*b, n) = (Bounds::Known, n + 1));
    assert!(known == 0 && n > 0, "the stage marks none in a body that does not run: {known} of {n}");
    verify(&all).unwrap_or_else(|e| panic!("{e}"));
}

/// Of a source of `n` indexes all but one proved at most: whether the stage
/// proved all ([`all_proved`]). The lowering verifies what it made: the
/// verifier proves again, on the normal form, what the stage proved before it.
pub(super) fn source(src: &str, n: usize) -> bool {
    let m = crate::tests::core(src);
    all_proved(&m, &m, n)
}

/// `for i in lo..<hi` (`..=` when `inclusive`) of `[U32; n]` reading `xs[index(i)]`.
fn looped(n: u32, lo: i128, hi: i128, inclusive: bool, index: impl FnOnce(Expr) -> Expr) -> bool {
    let i = local(Types::U32, 1);
    proved(&module(TyKind::Array(Types::U32, n), &[Types::U32], |xs| {
        vec![for_(1, u32_(lo), u32_(hi), inclusive, vec![read(xs, index(i))])]
    }))
}

#[test]
fn the_variable_of_a_for_is_below_its_end() {
    assert!(looped(4, 0, 4, false, |i| i));
    // A loop as long as the array and one more.
    assert!(!looped(3, 0, 4, false, |i| i));
    // `..=` reaches its end.
    assert!(looped(3, 0, 2, true, |i| i));
    assert!(!looped(3, 0, 3, true, |i| i));
    // A loop that never runs proves all its body reads (nothing there runs): `5..<3`, `i - 3`; the
    // stage keeps their checks (W8-19 U4f: a C compiler that cannot see the loop does not run warns).
    let unrun = |n, lo, hi, inclusive, index: fn(Expr) -> Expr| {
        let i = local(Types::U32, 1);
        kept(&module(TyKind::Array(Types::U32, n), &[Types::U32], |xs| {
            vec![for_(1, u32_(lo), u32_(hi), inclusive, vec![read(xs, index(i))])]
        }))
    };
    unrun(4, 5, 3, false, |i| bin(BinOp::Sub, Overflow::Checked, i, u32_(3)));
    unrun(4, 5, 3, false, |i| i);
    unrun(4, 0, 0, false, |i| i);
    unrun(1, 3, 2, true, |_| u32_(7));
    // Past it, nothing more is proved than before, and nothing less (the stage marks again).
    let past = |n| {
        proved(&module(TyKind::Array(Types::U32, 4), &[Types::U32], |xs| {
            vec![for_(1, u32_(5), u32_(3), false, Vec::new()), read(xs, u32_(n))]
        }))
    };
    assert!(past(3) && !past(4));
}

#[test]
fn a_difference_is_proved_when_it_is_not_below_zero() {
    let minus_one = |i| bin(BinOp::Sub, Overflow::Checked, i, u32_(1));
    assert!(looped(4, 1, 5, false, minus_one));
    assert!(!looped(4, 0, 4, false, minus_one));
    // Wrapping below zero gives no interval either.
    assert!(!looped(4, 0, 4, false, |i| bin(BinOp::Sub, Overflow::Wrap, i, u32_(1))));
}

#[test]
fn the_rules_of_and_or_shift_and_remainder() {
    let op = |op, k| move |i| bin(op, Overflow::Checked, i, u32_(k));
    assert!(looped(8, 0, 100, false, op(BinOp::BitAnd, 7)));
    assert!(!looped(7, 0, 100, false, op(BinOp::BitAnd, 7)));
    assert!(looped(5, 0, 7, false, op(BinOp::Rem, 5)));
    assert!(!looped(4, 0, 7, false, op(BinOp::Rem, 5)));
    // Below the divisor, the remainder is the value.
    assert!(looped(3, 0, 3, false, op(BinOp::Rem, 5)));
    assert!(looped(4, 0, 16, false, op(BinOp::Shr, 2)));
    assert!(!looped(3, 0, 16, false, op(BinOp::Shr, 2)));
    // `i | 1` of `i` below 5 has at most the bits of 4: below 8.
    assert!(looped(8, 0, 5, false, op(BinOp::BitOr, 1)));
    assert!(!looped(7, 0, 5, false, op(BinOp::BitOr, 1)));
}

/// `for a in 0..=last` of `ty` reading `xs[(f(a)) as U32]` of `[U32; n]`.
fn small(ty: CTy, n: u32, last: i128, f: impl FnOnce(Expr) -> Expr) -> bool {
    let a = local(ty, 1);
    proved(&module(TyKind::Array(Types::U32, n), &[ty], |xs| {
        vec![for_(1, int(ty, 0), int(ty, last), true, vec![read(xs, cast(f(a)))])]
    }))
}

fn bytes(n: u32, last: i128, f: impl FnOnce(Expr) -> Expr) -> bool {
    small(U8_, n, last, f)
}

/// Of a value that may overflow, an operation gives no interval of its
/// own: the value has every value of its type, of a `U8` below 256.
#[test]
fn a_value_that_may_overflow_its_type_has_no_interval() {
    let shl = |a| bin(BinOp::Shl, Overflow::Checked, a, u32_(4));
    // `a << 4` of `a` up to 15 is at most 240; of `a` up to 31 it drops a bit.
    assert!(bytes(241, 15, shl));
    assert!(!bytes(255, 31, shl));
    assert!(bytes(256, 31, shl));
    let wrap = |a| bin(BinOp::Add, Overflow::Wrap, a, int(U8_, 1));
    assert!(bytes(255, 253, wrap));
    assert!(!bytes(254, 253, wrap));
    assert!(!bytes(255, 255, wrap));
    assert!(bytes(256, 255, wrap));
    let sat = |a| bin(BinOp::Add, Overflow::Sat, a, int(U8_, 1));
    assert!(!bytes(255, 255, sat));
    // A shift by the width panics: no interval.
    assert!(!bytes(255, 0, |a| bin(BinOp::Shl, Overflow::Checked, a, u32_(8))));
}

/// A node of no rule has every value of its type: of a `U8`, below 256; of
/// a `U16`, below 65536; a `>>` of a value not known is below the values
/// of the bits left.
#[test]
fn a_value_of_no_rule_has_the_values_of_its_type() {
    let not = |a: Expr| Expr::new(a.ty, sp(), ExprKind::Unary(UnOp::Not, Box::new(a)));
    assert!(bytes(256, 3, not));
    assert!(!bytes(255, 3, not));
    let wrap16 = |a| bin(BinOp::Add, Overflow::Wrap, a, int(U16_, 1));
    assert!(small(U16_, 65536, 65535, wrap16));
    assert!(!small(U16_, 65535, 65535, wrap16));
    let shr = |k| move |xs, a| vec![read(xs, bin(BinOp::Shr, Overflow::Checked, a, u32_(k)))];
    assert!(unknown(256, shr(24)));
    assert!(!unknown(255, shr(24)));
    assert!(!unknown(256, shr(23)));
}

/// `min(a, b)` of `U32` (`Prim::IntMin`, `IntMax` when `max`).
fn min_max(max: bool, a: Expr, b: Expr) -> Expr {
    let prim = if max { Prim::IntMax(IntKind::U32) } else { Prim::IntMin(IntKind::U32) };
    let args = [a, b].map(|expr| Arg { mode: Mode::Borrow, expr }).into();
    Expr::new(Types::U32, sp(), ExprKind::Prim { prim, args })
}

/// `min` is from the least of the least to the least of the greatest; `max`
/// from the greatest of the least to the greatest of the greatest.
#[test]
fn the_rules_of_min_and_max() {
    let min = |k| move |i| min_max(false, i, u32_(k));
    let max = |k| move |i| min_max(true, i, u32_(k));
    assert!(looped(8, 0, 100, false, min(7)));
    assert!(!looped(8, 0, 100, false, min(8)));
    // `min(i, 7) - 2` of `i` from 2.
    assert!(looped(6, 2, 100, false, |i| wrap_sub(min(7)(i), u32_(2))));
    assert!(!looped(6, 1, 100, false, |i| wrap_sub(min(7)(i), u32_(2))));
    assert!(looped(4, 0, 4, false, max(2)));
    assert!(!looped(3, 0, 4, false, max(2)));
    assert!(!looped(4, 0, 5, false, max(2)));
    // `max(i, 5) - 5` is at least 0.
    assert!(looped(3, 0, 8, false, |i| wrap_sub(max(5)(i), u32_(5))));
    assert!(!looped(3, 0, 8, false, |i| wrap_sub(max(4)(i), u32_(5))));
    // `min(max(i, 2), 7)` of `i` not known: 2 to 7.
    let clamp = |xs, a| vec![read(xs, wrap_sub(min(7)(max(2)(a)), u32_(2)))];
    assert!(unknown(6, clamp));
    assert!(!unknown(5, clamp));
}

/// `a * b` from the product of the least to that of the greatest, when it
/// fits; `a / b` of a divisor of 1 or more, of 1 when it is 0.
#[test]
fn the_rules_of_a_product_and_a_quotient() {
    let op = |op, k| move |i| bin(op, Overflow::Checked, i, u32_(k));
    assert!(looped(7, 0, 4, false, op(BinOp::Mul, 2)));
    assert!(!looped(6, 0, 4, false, op(BinOp::Mul, 2)));
    let mul = |i, j| bin(BinOp::Mul, Overflow::Checked, i, j);
    // Up to the product of the greatest: `i * j` of `i` to 3 and `j` from 1 to 3, at most 9.
    assert!(twice(10, (0, 4), (1, 4), mul));
    assert!(!twice(9, (0, 4), (1, 4), mul));
    // `i * j - 4` of `i` from 2 and `j` from 2.
    assert!(twice(6, (2, 4), (2, 4), |i, j| wrap_sub(mul(i, j), u32_(4))));
    assert!(!twice(6, (1, 4), (2, 4), |i, j| wrap_sub(mul(i, j), u32_(4))));
    assert!(!twice(6, (2, 4), (2, 4), |i, j| wrap_sub(mul(i, j), u32_(5))));
    let double = |a| bin(BinOp::Mul, Overflow::Wrap, a, int(U8_, 2));
    assert!(bytes(255, 127, double));
    assert!(!bytes(254, 127, double));
    assert!(!bytes(255, 128, double));
    // `(a *% 2) >> 1` of `a` up to 128: `128 *% 2` wraps, the value of its type, at most 127.
    assert!(bytes(128, 128, |a| bin(BinOp::Shr, Overflow::Checked, double(a), u32_(1))));
    assert!(looped(4, 0, 8, false, op(BinOp::Div, 2)));
    assert!(!looped(3, 0, 8, false, op(BinOp::Div, 2)));
    let div = |i, j| bin(BinOp::Div, Overflow::Checked, i, j);
    // `i / j` of `i` from 8 to 9 and `j` from 1 to 2: 4 to 9.
    assert!(twice(10, (8, 10), (1, 3), div));
    assert!(!twice(9, (8, 10), (1, 3), div));
    assert!(twice(6, (8, 10), (1, 3), |i, j| wrap_sub(div(i, j), u32_(4))));
    assert!(!twice(6, (8, 10), (1, 3), |i, j| wrap_sub(div(i, j), u32_(5))));
    // A divisor that may be 0: of the others, at least 1. `8 / j`.
    let eight = |_, j| div(u32_(8), j);
    assert!(twice(9, (0, 1), (0, 4), eight));
    assert!(!twice(8, (0, 1), (0, 4), eight));
    // A divisor that is 0: no value, that of a divisor of 1 (no wider than of 0 to 1).
    assert!(twice(9, (0, 1), (0, 1), eight) && !twice(8, (0, 1), (0, 1), eight));
}

/// `&` of two values not one is at most the least greatest; `^` has at
/// most the bits of the wider and is at least 0; `%` by a divisor from 1
/// is below the greatest, the value itself below the least.
#[test]
fn the_rules_of_and_xor_and_a_remainder_of_an_interval() {
    let (and, xor, rem) = (
        |i, j| bin(BinOp::BitAnd, Overflow::Checked, i, j),
        |i, j| bin(BinOp::BitXor, Overflow::Checked, i, j),
        |i, j| bin(BinOp::Rem, Overflow::Checked, i, j),
    );
    assert!(twice(4, (0, 6), (0, 4), and));
    assert!(!twice(3, (0, 6), (0, 4), and));
    assert!(!twice(5, (0, 6), (2, 6), and));
    assert!(twice(8, (0, 5), (1, 2), xor));
    assert!(!twice(7, (0, 5), (1, 2), xor));
    // `(i ^ 4) - 1` of `i` from 4: `4 ^ 4` is 0.
    assert!(!twice(8, (4, 8), (4, 5), |i, j| wrap_sub(xor(i, j), u32_(1))));
    assert!(twice(3, (0, 100), (1, 4), rem));
    assert!(!twice(2, (0, 100), (1, 4), rem));
    assert!(twice(3, (0, 3), (1, 10), rem));
    assert!(!twice(2, (0, 3), (1, 10), rem));
    // Below the least divisor, `i % j` is `i`: `(i % j) - 2` of `i` from 2.
    assert!(twice(2, (2, 4), (5, 8), |i, j| wrap_sub(rem(i, j), u32_(2))));
    assert!(!twice(2, (2, 4), (3, 8), |i, j| wrap_sub(rem(i, j), u32_(2))));
    // A divisor that is 0: no value, that of a divisor of 1 (no wider than of 0 to 1).
    assert!(twice(1, (0, 4), (0, 1), rem));
}

#[test]
fn a_value_of_u16_has_an_interval() {
    assert!(small(U16_, 300, 299, |a| a));
    assert!(!small(U16_, 299, 299, |a| a));
}

/// `for i in a..<b { for j in c..<d { xs[index(i, j)] } }` of `[U32; n]`.
fn twice(n: u32, (a, b): (i128, i128), (c, d): (i128, i128), index: impl FnOnce(Expr, Expr) -> Expr) -> bool {
    let (i, j) = (local(Types::U32, 1), local(Types::U32, 2));
    proved(&module(TyKind::Array(Types::U32, n), &[Types::U32, Types::U32], |xs| {
        let inner = for_(2, u32_(c), u32_(d), false, vec![read(xs, index(i, j))]);
        vec![for_(1, u32_(a), u32_(b), false, vec![inner])]
    }))
}

fn wrap_sub(a: Expr, b: Expr) -> Expr {
    bin(BinOp::Sub, Overflow::Wrap, a, b)
}

/// `a - b` is not below 0 when the least `a` is the greatest `b` or more,
/// and is at most the greatest `a` less the least `b`; below 0 it wraps
/// (`-%`) or panics, of any operation before it of a least value too small.
#[test]
fn the_least_value_of_each_operation_bounds_a_difference() {
    assert!(!twice(8, (0, 4), (0, 4), wrap_sub));
    // `i` from 3 to 6, `j` from 0 to 3: 0 to 6.
    assert!(twice(7, (3, 7), (0, 4), wrap_sub));
    assert!(!twice(6, (3, 7), (0, 4), wrap_sub));
    let five = |j| wrap_sub(u32_(5), j);
    assert!(looped(6, 0, 4, false, five));
    assert!(!looped(3, 0, 4, false, five));
    let op = |op, i, k| bin(op, Overflow::Checked, i, u32_(k));
    // `i | 1` is at least 1, `i | 4` at least 4.
    assert!(!looped(8, 0, 4, false, |i| wrap_sub(op(BinOp::BitOr, i, 1), u32_(3))));
    assert!(looped(8, 0, 4, false, |i| wrap_sub(op(BinOp::BitOr, i, 4), u32_(4))));
    assert!(!looped(8, 0, 8, false, |i| wrap_sub(op(BinOp::Shr, i, 1), u32_(2))));
    assert!(looped(8, 4, 8, false, |i| wrap_sub(op(BinOp::Shr, i, 1), u32_(2))));
    assert!(!looped(8, 0, 4, false, |i| wrap_sub(op(BinOp::Shl, i, 1), u32_(4))));
    assert!(looped(8, 2, 6, false, |i| wrap_sub(op(BinOp::Shl, i, 1), u32_(4))));
    let sum = |i, j| wrap_sub(bin(BinOp::Add, Overflow::Checked, i, j), u32_(3));
    assert!(!twice(8, (0, 4), (0, 4), sum));
    assert!(twice(8, (1, 4), (2, 4), sum));
    // Of a value not known, `% 4` and `& 3` are at least 0.
    assert!(!unknown(8, |xs, a| vec![read(xs, wrap_sub(op(BinOp::Rem, a, 4), u32_(2)))]));
    assert!(!unknown(8, |xs, a| vec![read(xs, wrap_sub(op(BinOp::BitAnd, a, 3), u32_(1)))]));
    // `for i in (a & 3) ..< 8` is from 0.
    let from_and = |index: fn(Expr) -> Expr| {
        move |xs, a| vec![for_(2, op(BinOp::BitAnd, a, 3), u32_(8), false, vec![read(xs, index(local(Types::U32, 2)))])]
    };
    assert!(!unknown(8, from_and(|i| wrap_sub(i, u32_(3)))));
    assert!(unknown(8, from_and(|i| i)));
}

/// `let a` (local 1) of a value not known, then `stmts(xs, a)`, of `[U32; n]`
/// and a local 2 of `U32`.
fn unknown(n: u32, stmts: impl FnOnce(CTy, Expr) -> Vec<Stmt>) -> bool {
    proved(&unknown_module(n, stmts))
}

fn unknown_module(n: u32, stmts: impl FnOnce(CTy, Expr) -> Vec<Stmt>) -> Module {
    let mut m = module(TyKind::Array(Types::U32, n), &[Types::U32, Types::U32], |xs| stmts(xs, local(Types::U32, 1)));
    let a = stmt(StmtKind::Let(LocalId(1), m.leaf(Types::U32, sp())));
    m.fns[0].body.as_mut().expect("a body").stmts.insert(0, a);
    m
}

/// The variable of a `for` of a `U32` from a value not known is at least 0.
#[test]
fn a_for_from_a_value_not_known_is_from_zero() {
    let from =
        |end, inclusive| move |xs, a| vec![for_(2, a, u32_(end), inclusive, vec![read(xs, local(Types::U32, 2))])];
    assert!(unknown(4, from(4, false)));
    assert!(!unknown(4, from(5, false)));
    assert!(unknown(4, from(3, true)));
    assert!(!unknown(4, from(4, true)));
    // At least 0, not 1.
    let minus_one = |xs, a| {
        let i = local(Types::U32, 2);
        vec![for_(2, a, u32_(4), false, vec![read(xs, wrap_sub(i, u32_(1)))])]
    };
    assert!(!unknown(4, minus_one));
}

/// `7 & i` is at most 7, whatever `i`; the place `t.0[i]` of a tuple has the
/// type of its field.
#[test]
fn the_forms_a_bound_reads_through() {
    assert!(looped(8, 0, 100, false, |i| bin(BinOp::BitAnd, Overflow::Checked, u32_(7), i)));
    assert!(!looped(7, 0, 100, false, |i| bin(BinOp::BitAnd, Overflow::Checked, u32_(7), i)));
    let written = |n| {
        let mut m = module(TyKind::Array(Types::U32, 4), &[Types::U32], |_| Vec::new());
        let t = m.tys.intern(TyKind::Tuple([m.fns[0].params[0].ty, Types::U32].into()));
        m.fill_all_facts();
        let zero = stmt(StmtKind::Let(LocalId(2), m.leaf(t, sp())));
        let f = &mut m.fns[0];
        f.locals.push(Local::value("t", t));
        let field = Place::Field(Box::new(Place::Local(LocalId(2))), 0);
        let write = Place::Index(Box::new(field), Box::new(local(Types::U32, 1)), sp(), Bounds::Checked);
        let body = vec![zero, for_(1, u32_(0), u32_(n), false, vec![stmt(StmtKind::Assign(write, u32_(0)))])];
        f.body = Some(Block { stmts: body, value: None });
        proved(&m)
    };
    assert!(written(4));
    assert!(!written(5));
}

/// `let a = 2` (local 1), `stmts` of `a`, then `xs[a]` of `[U32; 3]`.
fn let_two(stmts: impl FnOnce() -> Vec<Stmt>) -> bool {
    proved(&module(TyKind::Array(Types::U32, 3), &[Types::U32], |xs| {
        let mut body = vec![stmt(StmtKind::Let(LocalId(1), u32_(2)))];
        body.extend(stmts());
        body.push(read(xs, local(Types::U32, 1)));
        body
    }))
}

#[test]
fn a_local_of_one_let_that_nothing_writes_has_the_interval_of_its_value() {
    assert!(let_two(Vec::new));
    let assign = || vec![stmt(StmtKind::Assign(Place::Local(LocalId(1)), u32_(5)))];
    assert!(!let_two(assign));
    // A second `let` of it.
    assert!(!let_two(|| vec![stmt(StmtKind::Let(LocalId(1), u32_(5)))]));
}

#[test]
fn the_base_of_a_span_is_not_proved() {
    let span = TyKind::Span(Types::U32);
    assert!(!proved(&module(span, &[], |xs| vec![read(xs, u32_(0))])));
}

/// `const K = k` and `const L = K - 1`, and `xs[L]` (`xs[K]` when `of_k`) of `[U32; 3]`.
fn constants(k: i128, of_k: bool) -> bool {
    let mut m = module(TyKind::Array(Types::U32, 3), &[], |xs| {
        let c = Expr::new(Types::U32, sp(), ExprKind::Const(ConstId(u32::from(!of_k))));
        vec![read(xs, c)]
    });
    let konst = |name: &str, init: Expr| {
        ConstDef::new(name.into(), Types::U32, init.span, onsa_sema::DefId(0), ConstInit::Expr(init))
    };
    let k_ = Expr::new(Types::U32, sp(), ExprKind::Const(ConstId(0)));
    m.consts = vec![konst("K", u32_(k)), konst("L", bin(BinOp::Sub, Overflow::Checked, k_, u32_(1)))];
    proved(&m)
}

#[test]
fn a_constant_has_the_interval_of_its_initializer() {
    assert!(constants(2, true));
    assert!(!constants(3, true));
    assert!(constants(3, false));
    assert!(!constants(4, false));
}

/// V-28: the variable of a `for` is not written in its body, by `write`.
fn writes_its_variable(write: Stmt) {
    let mut m = module(TyKind::Array(Types::U32, 3), &[Types::U32], |xs| {
        vec![for_(1, u32_(0), u32_(3), false, vec![write, read(xs, local(Types::U32, 1))])]
    });
    let err = verify(&m).expect_err("V-28");
    assert_eq!(err.rule, Rule::V28, "{err}");
    // Not proved by the stage: it is no fixed local, and the verifier rejects the loop itself.
    crate::bounds::module(&mut m);
    let mut known = 0;
    each_index(&mut m, &mut |b| known += usize::from(*b == Bounds::Known));
    assert_eq!(known, 1, "the stage proves what V-28 makes true");
}

#[test]
fn the_variable_of_a_for_is_not_written_in_its_body() {
    writes_its_variable(stmt(StmtKind::Assign(Place::Local(LocalId(1)), u32_(0))));
    writes_its_variable(stmt(StmtKind::Let(LocalId(1), u32_(0))));
    writes_its_variable(for_(1, u32_(0), u32_(1), false, Vec::new()));
}

/// The stage on a source: the indexes it proves are dumped `[known `.
#[test]
fn the_stage_proves_the_indexes_of_a_source() {
    let src = "const K: U32 = 4\nconst L: U32 = K - 1\n\
               pub fn f(xs: [U32; 4]) -> U32 {\n  var s: U32 = 0\n  for i in 0 ..< K {\n    s = s + xs[i]\n  }\n  \
               for i in 0 ..= 3 {\n    s = s + xs[i]\n  }\n  for i in 0 ..= 4 {\n    s = s + xs[i % 4] + xs[i & 3] + xs[i]\n  }\n  \
               let j = s & 1\n  s + xs[K - 1] + xs[L] + xs[j] + xs[s]\n}\n";
    // As the stage makes it, before the normal form splits the sums (R2).
    let d = crate::dump::dump_item(&crate::tests::core_unnormalized(src), "t.f");
    let known = ["xs[known i@2]", "xs[known i@3]", "xs[known (i@4 % 4:U32)]", "xs[known (i@4 & 3:U32)]"];
    for k in known.into_iter().chain(["xs[known (const t.K - 1:U32)]", "xs[known const t.L]", "xs[known j]"]) {
        assert!(d.contains(k), "{k}: {d}");
    }
    // `i` up to 4 of `0 ..= 4`, and a local written.
    assert!(d.contains("+ xs[i@4])") && d.contains("+ xs[s])"), "{d}");
    assert_eq!(d.matches("[known ").count(), 7, "{d}");
}

/// W8-19 U4f: the stage keeps the checks of the body of a `for` that does
/// not run, of constant ends (`4 ..= 3`) and of an end of an element of a
/// table (`5 ..< T[a % 3]`, `T` below 3), where a C compiler that cannot
/// see the loop does not run warns of `xs[7]`; past the loop, it proves
/// again (U4/b M-1: the body that does not run ends there), `Y3[a % 3]`
/// and not `Y3[a]`. The verifier takes the body `Known` (all is proved there).
#[test]
fn the_stage_keeps_the_checks_of_a_for_that_does_not_run() {
    let src = "const Y3: [U32; 3] = [5, 6, 7]\nconst T: [U32; 3] = [0, 1, 2]\n\
               pub fn f(a: U32) -> U32 {\n  var xs = [1, 2, 3]\n  var s = a\n  \
               for i in 5 ..< T[a % 3] {\n    s = s + xs[i] + Y3[i] + xs[7]\n  }\n  \
               for i in 4 ..= 3 {\n    s = s + xs[i]\n  }\n  s + Y3[a % 3] + Y3[a]\n}\n";
    let m = crate::tests::core_unnormalized(src);
    let d = crate::dump::dump_item(&m, "t.f");
    for k in ["xs[i@3]", "const t.Y3[i@3]", "xs[7:U32]", "xs[i@4]", "const t.Y3[a]"] {
        assert!(d.contains(k), "{k}: {d}");
    }
    // The element of `T` at the end of the loop, and `Y3[a % 3]` past both loops.
    assert!(d.contains("T[known (a % 3:U32)]") && d.contains("Y3[known (a % 3:U32)]"), "{d}");
    assert_eq!(d.matches("[known ").count(), 2, "{d}");
    // All `Known` but the last index (`Y3[a]`, the last a walk after the children reaches), and all.
    let known = |but: usize| {
        let (mut m, mut n) = (m.clone(), 0);
        each_index(&mut m, &mut |b| (*b, n) = (if n + 1 < but { Bounds::Known } else { *b }, n + 1));
        assert_eq!(n, 7, "the indexes of `f`");
        verify(&m).map_err(|e| e.rule)
    };
    assert_eq!((known(7), known(8)), (Ok(()), Err(Rule::V25)));
}

/// R-319: a chain of constants is read once each, on no deep recursion:
/// `C{k} = C{k-1} & C{k-1}`, which a walk without the table reads 2^k times.
#[test]
fn a_chain_of_constants_is_read_once_each() {
    let mut src = String::from("const C0: U32 = 1\n");
    for k in 1..300 {
        src.push_str(&format!("const C{k}: U32 = C{} & C{}\n", k - 1, k - 1));
    }
    src.push_str("pub fn f(xs: [U32; 2]) -> U32 {\n  xs[C299]\n}\n");
    let d = onsa_diag::stack::spawn("consts", move || crate::dump::dump_item(&crate::tests::core(&src), "t.f"));
    let d = d.unwrap().join().unwrap();
    assert!(d.contains("xs[known const t.C299]"), "{d}");
}

/// A flow of a `prev~` of `U32` (field 0) and a delay of 5 (its ring field
/// 1, its write position field 2), lowered.
fn ring() -> Module {
    crate::tests::core("pub flow f(x: U32 at sample) -> U32 at sample {\n  prev~(x) + delay~(x, 5)\n}\n")
}

/// The state of the flow of `m`, its type and the expression `s` of the parameter of `tick`.
fn state(m: &Module) -> (TypeId, CTy, Expr) {
    let (id, tick) = (m.flows[0].fns.state, m.fns.iter().find(|f| f.name == "t.f.__tick").expect("tick"));
    let p = &tick.params[0];
    (id, p.ty, Expr::new(p.ty, sp(), ExprKind::Local(p.local)))
}

fn field(s: &Expr, i: u32) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Field { base: Box::new(s.clone()), index: i })
}

/// The module `m` with `stmts` (given `s`) at the end of the statements of `tick`, verified.
fn tick_with(mut m: Module, stmts: impl FnOnce(&Expr) -> Vec<Stmt>) -> Result<(), crate::VerifyError> {
    let s = state(&m).2;
    let tick = m.fns.iter_mut().find(|f| f.name == "t.f.__tick").expect("tick");
    tick.body.as_mut().expect("a body").stmts.extend(stmts(&s));
    // The table of what a call writes is of the body before (V-29).
    m.writes = Default::default();
    verify(&m)
}

fn v26(r: Result<(), crate::VerifyError>) {
    assert_eq!(r.expect_err("V-26").rule, Rule::V26);
}

/// The write position of a delay is below the length of its ring, and the
/// field of a `prev~` of `U32` has every value of its type: the index `s.1[s.2]` of the
/// lowering is proved (V-25), into a ring of 5 and not of 4.
#[test]
fn the_write_position_of_a_delay_is_below_the_length_of_its_ring() {
    let mut m = ring();
    let (id, ty, s) = state(&m);
    let (five, four) = (m.tys.intern(TyKind::Array(Types::U32, 5)), m.tys.intern(TyKind::Array(Types::U32, 4)));
    let tables = crate::bounds::tables(&m);
    let env = crate::bounds::Env::new(Parts { tys: &m.tys, types: &m.types }, &tables, None, None);
    // Of the fields of the state, the write position only.
    let TyKind::Struct(t) = m.tys.kind(ty) else { panic!("a state") };
    assert_eq!(*t, id);
    assert_eq!((0..4).map(|i| env.below(ty, i)).collect::<Vec<_>>(), [None, None, Some(5), None]);
    assert_eq!(env.interval(&field(&s, 2)), Some(Of(crate::bounds::Iv { lo: 0, hi: 4 })));
    let every = crate::bounds::Iv { lo: 0, hi: u64::from(u32::MAX) };
    assert_eq!((env.interval(&field(&s, 0)), env.below(ty, 2)), (Some(Of(every)), Some(5)));
    let ring = crate::bounds::Base::Expr(&s);
    assert!(env.proved(&field(&s, 2), five, ring) && !env.proved(&field(&s, 2), four, ring));
    // The stage proved the read and the write of the ring: the dump of `tick`.
    let d = crate::dump::dump_item(&m, "t.f.__tick");
    assert_eq!(d.matches("s.1[known s.2]").count(), 2, "{d}");
}

/// V-26: a value written to the write position is proved below 5.
#[test]
fn a_write_of_the_write_position_is_proved_below_its_length() {
    let assign =
        |v: fn(&Expr) -> Expr| move |s: &Expr| vec![stmt(StmtKind::Assign(field(s, 2).as_place().unwrap(), v(s)))];
    v26(tick_with(ring(), assign(|_| u32_(5))));
    assert!(tick_with(ring(), assign(|_| u32_(4))).is_ok());
    // `w + 1` with no `% 5`; with it, below 5.
    fn next(s: &Expr) -> Expr {
        bin(BinOp::Add, Overflow::Checked, field(s, 2), u32_(1))
    }
    v26(tick_with(ring(), assign(next)));
    assert!(tick_with(ring(), assign(|s| bin(BinOp::Rem, Overflow::Checked, next(s), u32_(5)))).is_ok());
    // A value not known is not below 5.
    v26(tick_with(ring(), assign(|s| field(s, 0))));
    // The field of the `prev~` is below no length.
    let prev = |s: &Expr| vec![stmt(StmtKind::Assign(field(s, 0).as_place().unwrap(), u32_(9)))];
    assert!(tick_with(ring(), prev).is_ok());
}

/// V-26 of the facts of the conditions (W8-20 U1-2): under `if s.0 < n`,
/// `s.2 = s.0` is proved below 5 of `n` 5 and not of 6; in an arm under an
/// empty meet (`if s.0 < 8 { if s.0 >= 8 { s.2 = 99 } }`), a write out of
/// range is accepted because the arm does not run (R-647).
#[test]
fn a_write_of_the_write_position_under_a_condition() {
    fn cmp(s: &Expr, op: CmpOp, n: i128) -> Expr {
        Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op, lhs: Box::new(field(s, 0)), rhs: Box::new(u32_(n)) })
    }
    fn then(c: Expr, s: Stmt) -> Stmt {
        stmt(StmtKind::If(c, Block { stmts: vec![s], value: None }, Block::default()))
    }
    let write = |s: &Expr, v: Expr| stmt(StmtKind::Assign(field(s, 2).as_place().unwrap(), v));
    let guarded = |n| move |s: &Expr| vec![then(cmp(s, CmpOp::Lt, n), write(s, field(s, 0)))];
    assert!(tick_with(ring(), guarded(5)).is_ok());
    v26(tick_with(ring(), guarded(6)));
    let nested = |v| move |s: &Expr| vec![then(cmp(s, CmpOp::Lt, 8), then(cmp(s, CmpOp::Ge, 8), write(s, u32_(v))))];
    assert!(tick_with(ring(), nested(4)).is_ok());
    assert!(tick_with(ring(), nested(99)).is_ok());
}

/// R-647 (B8): both nested conditions and two atoms of one key
/// can leave no value. V-26 accepts the write in either case.
#[test]
fn an_empty_meet_makes_the_arm_unreachable() {
    let cmp = |s: &Expr, op: CmpOp, n: i128| {
        Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op, lhs: Box::new(field(s, 0)), rhs: Box::new(u32_(n)) })
    };
    let then = |c: Expr, s: Stmt| stmt(StmtKind::If(c, Block { stmts: vec![s], value: None }, Block::default()));
    let write = |s: &Expr| stmt(StmtKind::Assign(field(s, 2).as_place().unwrap(), field(s, 0)));
    let and = |s: &Expr, lo: i128| {
        let (lhs, rhs) = (Box::new(cmp(s, CmpOp::Gt, lo)), Box::new(cmp(s, CmpOp::Lt, 3)));
        then(Expr::new(Types::BOOL, sp(), ExprKind::Logic { op: LogicOp::And, lhs, rhs }), write(s))
    };
    assert!(tick_with(ring(), |s| vec![then(cmp(s, CmpOp::Gt, 6), then(cmp(s, CmpOp::Lt, 3), write(s)))]).is_ok());
    assert!(tick_with(ring(), |s| vec![and(s, 6)]).is_ok());
    // Of a fact not empty, the write is proved: the forms are read.
    assert!(tick_with(ring(), |s| vec![then(cmp(s, CmpOp::Gt, 0), then(cmp(s, CmpOp::Lt, 3), write(s)))]).is_ok());
    assert!(tick_with(ring(), |s| vec![and(s, 0)]).is_ok());
}

/// R-647 (F7): under `if s.0 == 0`, the loop `0 ..< s.0` does not run,
/// just like `0 ..< 0`. V-26 accepts a write out of range in both bodies.
#[test]
fn the_facts_can_make_a_for_that_does_not_run() {
    let of = |guarded: bool| {
        let mut m = ring();
        let s = state(&m).2;
        let tick = m.fns.iter_mut().find(|f| f.name == "t.f.__tick").expect("tick");
        let k = LocalId(tick.locals.len() as u32);
        tick.locals.push(Local::value("k", Types::U32));
        let write = stmt(StmtKind::Assign(field(&s, 2).as_place().unwrap(), u32_(99)));
        let hi = if guarded { field(&s, 0) } else { u32_(0) };
        let mut lp = for_(k.0, u32_(0), hi, false, vec![write]);
        if guarded {
            let eq = ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(field(&s, 0)), rhs: Box::new(u32_(0)) };
            lp = stmt(StmtKind::If(
                Expr::new(Types::BOOL, sp(), eq),
                Block { stmts: vec![lp], value: None },
                Block::default(),
            ));
        }
        tick.body.as_mut().expect("a body").stmts.push(lp);
        m.writes = Default::default();
        verify(&m)
    };
    assert!(of(true).is_ok());
    assert!(of(false).is_ok());
}

/// V-26: a struct literal of the state has its write position below 5;
/// an `inout` argument is not the write position itself.
#[test]
fn a_struct_literal_and_an_inout_argument_of_the_write_position() {
    let literal = |w: i128| {
        let mut m = ring();
        let (id, ty, _) = state(&m);
        let TypeDefKind::Struct { fields } = &m.types[id.0 as usize].kind else { panic!("a struct") };
        let tys: Vec<CTy> = fields.iter().map(|f| f.1).collect();
        let value = |(i, t): (u32, CTy)| (i, if i == 2 { u32_(w) } else { m.leaf(t, sp()) });
        let lit = Expr::new(ty, sp(), ExprKind::Struct { ty: id, fields: (0..).zip(tys).map(value).collect() });
        tick_with(m, |s| vec![stmt(StmtKind::Assign(s.as_place().unwrap(), lit))])
    };
    v26(literal(5));
    assert!(literal(4).is_ok());
    // `h(inout s.2)` gives the callee the field to write any value to; `h(inout s.0)` and `h(inout s)` do not.
    let call = |arg: fn(&Expr) -> Expr| {
        let mut m = ring();
        let (h, ty) = (FnId(m.fns.len() as u32), arg(&state(&m).2).ty);
        m.fns.push(FnDef {
            env: 0,
            wrapper: false,
            name: "h".into(),
            params: vec![Param { local: LocalId(0), mode: Mode::Inout, ty }],
            ret: Types::UNIT,
            sret: false,
            rt: true,
            locals: vec![Local::value("a", ty)],
            body: Some(Block::default()),
            span: sp(),
            fp_relaxed: false,
            test: None,
            decl: None,
            hoisted: Vec::new(),
            ret_local: None,
            reuse: None,
            homes: Vec::new(),
            no_fill: Vec::new(),
        });
        tick_with(m, |s| {
            let args = vec![Arg { mode: Mode::Inout, expr: arg(s) }];
            vec![stmt(StmtKind::Expr(Expr::new(Types::UNIT, sp(), ExprKind::Call { callee: Callee::Fn(h), args })))]
        })
    };
    v26(call(|s| field(s, 2)));
    assert!(call(|s| field(s, 0)).is_ok());
    assert!(call(|s| s.clone()).is_ok());
}

/// R-533: the statement of the iterable of a `for` over a row of length 0
/// that the stage proves in range is dropped; one of an index not proved
/// stays (of a `move`, a place kept); a name checks it (W8-03 U7b1).
#[test]
fn the_statement_of_an_iterable_proved_in_range_is_dropped() {
    let src = "pub fn g(gs: [[U32; 0]; 2], i: U32) -> U32 {\n  var s: U32 = 0\n  for x in gs[1] {\n    s = s + x\n  }\n  \
               for x in gs[i] {\n    s = s + x\n  }\n  for x in move gs[i] {\n    s = s + x\n  }\n  s\n}\n";
    let d = crate::dump::dump_item(&crate::tests::core(src), "t.g");
    let (named, kept) = ("\n  alias __seq: [U32; 0] = gs[i]\n", "\n  let __index: U32 = i\n  gs[__index]\n");
    assert!(!d.contains("gs[known") && d.contains(named) && d.contains(kept), "{d}");
}

/// The index of a replica of a `par~` from 2 is `i -% 2` in a loop of `i`
/// over 2..<5 (§11.5), proved below 3; and an index by `i` itself in its
/// body has the interval of the variable of the `for`: `T[i + (x % 3)]` is
/// at most 4 + 2, below 8.
#[test]
fn the_variable_of_the_replicas_of_a_par_is_that_of_a_for() {
    let src = "const T: [U32; 8] = [1, 2, 3, 4, 5, 6, 7, 8]\n\
               pub flow f(x: U32 at sample) -> [U32; 3] at sample {\n  par~ i in 2 ..< 5 { delay~(T[i + (x % 3)], 3) }\n}\n";
    let m = crate::tests::core(src);
    let d = crate::dump::dump_item(&m, "t.f.__tick");
    assert!(d.contains("for i in 2:U32..5:U32 {") && !d.contains("let i"), "{d}");
    assert!(d.contains("const t.T[known (i + (x % 3:U32))]") && d.contains("s.0[known (i -% 2:U32)].1 ="), "{d}");
    // The index of the replicas is of no check.
    assert!(!d.contains("(i - 2:U32)") && !d.contains("[(i -% 2:U32)]"), "{d}");
}

/// `let k = 1; alias r = k; …; xs[k]` of `xs: [U32; 2]`: a local an alias
/// written through names is written by a write through it (`r = 5`), so it
/// has no interval and the index is not proved; through an alias not written
/// through it keeps that of its value. The index of the place an `Alias`
/// names is proved there (`alias r = xs[1]`).
#[test]
fn a_local_written_through_an_alias_is_written() {
    let arr = TyKind::Array(Types::U32, 2);
    let aliased = |write: bool| {
        let mut m = module(arr.clone(), &[Types::U32, Types::U32], |base| {
            let mut s = vec![
                stmt(StmtKind::Let(LocalId(1), u32_(1))),
                stmt(StmtKind::Alias(LocalId(2), Place::Local(LocalId(1)))),
            ];
            if write {
                s.push(stmt(StmtKind::Assign(Place::Local(LocalId(2)), u32_(5))));
            }
            s.push(read(base, local(Types::U32, 1)));
            s
        });
        m.fns[0].locals[2].kind = LocalKind::Alias { write };
        proved(&m)
    };
    assert!(!aliased(true));
    assert!(aliased(false));
    let mut m = module(arr, &[Types::U32], |_| {
        let at = Place::Index(Box::new(Place::Local(LocalId(0))), Box::new(u32_(1)), sp(), Bounds::Checked);
        vec![stmt(StmtKind::Alias(LocalId(1), at))]
    });
    m.fns[0].locals[1].kind = LocalKind::Alias { write: false };
    assert!(proved(&m));
}

/// `a == 0` of the local `a`: a condition of a value not known.
fn cond(a: &Expr) -> Expr {
    let (lhs, rhs) = (Box::new(a.clone()), Box::new(u32_(0)));
    Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op: CmpOp::Eq, lhs, rhs })
}

fn value(e: Expr) -> Block {
    Block { stmts: Vec::new(), value: Some(Box::new(e)) }
}

fn if_(a: &Expr, then: Block, else_: Block) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::IfExpr { cond: Box::new(cond(a)), then, else_ })
}

/// `panic` of the message of the leaf of [`unknown`].
fn panic_() -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: Vec::new() })
}

type Arm = fn(&Expr) -> Block;

/// `xs[if a == 0 { then } else { else_ }]` of `[U32; n]`, of `a` not known.
fn arms(n: u32, then: Arm, else_: Arm) -> bool {
    unknown(n, |xs, a| vec![read(xs, if_(&a, then(&a), else_(&a)))])
}

/// An `if` has the values of those of its arms that give one: not of an
/// arm whose value panics, that ends in a way out (of a value or not) or
/// has no value; of none that gives one, the index is never evaluated.
#[test]
fn an_if_has_the_values_of_its_arms() {
    let one: Arm = |_| value(u32_(1));
    let low: Arm = |a| value(bin(BinOp::BitAnd, Overflow::Checked, a.clone(), u32_(3)));
    let four: Arm = |_| value(u32_(4));
    assert!(arms(4, one, low) && arms(4, low, one));
    assert!(!arms(3, one, low) && !arms(3, low, one));
    assert!(arms(5, one, four) && arms(5, four, one));
    assert!(!arms(4, one, four) && !arms(4, four, one));
    let panics: Arm = |_| value(panic_());
    let returns: Arm = |_| Block { stmts: vec![stmt(StmtKind::Return(None))], value: None };
    let past: Arm = |_| Block { stmts: vec![stmt(StmtKind::Return(None))], value: Some(Box::new(u32_(9))) };
    for none in [panics, returns, past] {
        assert!(arms(2, one, none) && arms(2, none, one));
        assert!(!arms(1, one, none) && !arms(1, none, one));
    }
    kept(&unknown_module(1, |xs, a| vec![read(xs, if_(&a, panics(&a), returns(&a)))]));
    // From the least of the arms: `(if a == 0 { k } else { 4 }) -% 1`.
    let less = |k| move |xs, a: Expr| vec![read(xs, wrap_sub(if_(&a, value(u32_(k)), value(u32_(4))), u32_(1)))];
    assert!(unknown(4, less(1)) && !unknown(3, less(1)));
    assert!(!unknown(4, less(0)));
    // Nested: `if a == 0 { if a == 0 { 1 } else { 2 } } else { 1 }`.
    let inner: Arm = |a| value(if_(a, value(u32_(1)), value(u32_(2))));
    assert!(arms(3, inner, one) && arms(3, one, inner));
    assert!(!arms(2, inner, one) && !arms(2, one, inner));
}

/// A block has the values of its value: `xs[{ let t = a & k; t }]` (a
/// local of a `let` in it is defined there) and `xs[{ b = b + 1; v }]` (a
/// statement that writes).
#[test]
fn a_block_has_the_values_of_its_value() {
    let block = |stmts, v| Expr::new(Types::U32, sp(), ExprKind::Block(Block { stmts, value: Some(Box::new(v)) }));
    let t = |k| {
        move |xs, a| {
            let t = stmt(StmtKind::Let(LocalId(2), bin(BinOp::BitAnd, Overflow::Checked, a, u32_(k))));
            vec![read(xs, block(vec![t], local(Types::U32, 2)))]
        }
    };
    assert!(unknown(4, t(3)));
    assert!(!unknown(3, t(3)));
    let bump = |v| {
        move |xs, a| {
            let b = || local(Types::U32, 2);
            let add = stmt(StmtKind::Assign(Place::Local(LocalId(2)), bin(BinOp::Add, Overflow::Wrap, b(), u32_(1))));
            vec![stmt(StmtKind::Let(LocalId(2), a)), read(xs, block(vec![add], u32_(v)))]
        }
    };
    assert!(unknown(1, bump(0)));
    assert!(!unknown(1, bump(1)));
    // Of a value that panics, none.
    kept(&unknown_module(1, |xs, _| vec![read(xs, block(Vec::new(), panic_()))]));
}

/// The forms of the carry-over of S-1298 (W8-19): an index of a block that
/// writes a variable before its value, which the normal form takes out of
/// the index (the stage proves it before, the verifier after).
#[test]
fn an_index_of_a_block_is_proved() {
    let w = |v| {
        format!(
            "pub struct W {{ a: U32, b: U32 }}\npub fn f(w0: [W; 3], k0: U32) -> U32 {{\n  var ws = w0\n  var k = k0\n  \
             ws[{{ k = k + 1\n    {v} }}].b = 7\n  ws[0].a + k\n}}\n"
        )
    };
    assert!(source(&w(0), 2) && source(&w(2), 2));
    assert!(!source(&w(3), 2));
    let t = |n| format!("pub fn f(xs: [U32; {n}], i: U32) -> U32 {{\n  xs[{{ let t = i & 3\n    t }}]\n}}\n");
    assert!(source(&t(4), 1));
    assert!(!source(&t(3), 1));
}

/// A `match` has the values of its arms that give one, its default arm
/// too; of an arm that returns, none.
#[test]
fn a_match_has_the_values_of_its_arms() {
    let src = |n, last| {
        format!(
            "pub enum K {{ A, B, C }}\npub fn f(xs: [U32; {n}], k: K, i: U32) -> U32 {{\n  \
             xs[match k {{\n    K.A => 1,\n    K.B => {{\n      return 0\n    }},\n    _ => {last},\n  }}]\n}}\n"
        )
    };
    assert!(source(&src(4, "i & 3"), 1));
    assert!(!source(&src(3, "i & 3"), 1));
    assert!(source(&src(2, "1"), 1));
    assert!(!source(&src(1, "1"), 1));
    let every = "pub enum K { A, B, C }\npub fn f(xs: [U32; 3], k: K) -> U32 {\n  \
                 xs[match k {\n    K.A => 0,\n    K.B => 2,\n    K.C => 1,\n  }]\n}\n";
    assert!(source(every, 1));
    assert!(!source(&every.replace("K.B => 2", "K.B => 3"), 1));
}

/// `for i in 0 ..< end { xs[i] }` of `xs: [U32; 4]`, of the functions `fns`.
fn ended(fns: &str, end: &str) -> bool {
    let src = format!(
        "const K: U32 = 4\n{fns}\npub fn f(xs: [U32; 4]) -> U32 {{\n  var s: U32 = 0\n  \
         for i in 0 ..< {end} {{\n    s = s + xs[i]\n  }}\n  s\n}}\n"
    );
    source(&src, 1)
}

/// A call of a function of a body of a literal or a constant has its
/// value (`len` of an array); of a body of a statement or an operation, or
/// a function that calls one, every value of its type.
#[test]
fn a_call_of_a_function_of_a_literal_or_a_constant_has_its_value() {
    assert!(ended("", "xs.len()"));
    assert!(ended("fn size() -> U32 { 4 }", "size()"));
    assert!(!ended("fn size() -> U32 { 5 }", "size()"));
    assert!(ended("fn size() -> U32 { K }", "size()"));
    assert!(!ended("const L: U32 = 5\nfn size() -> U32 { L }", "size()"));
    assert!(!ended("fn size() -> U32 {\n  let n = 4\n  n\n}", "size()"));
    assert!(!ended("fn size() -> U32 { 2 + 2 }", "size()"));
    assert!(!ended("fn size() -> U32 {\n  assert(K > 0)\n  4\n}", "size()"));
    assert!(!ended("fn size(xs: [U32; 4]) -> U32 { xs.len() }", "size(xs)"));
}

/// `xs[T[i & 7]]` of `xs: [U32; n]`, of the constants `consts` (and `REV`,
/// `K` and `twice`): of `T` an array of `U32` at any depth, the index has
/// the values of its elements; of an element of a form not known, every
/// value of its type.
fn table(consts: &str, index: &str, n: u32) -> bool {
    let src = format!(
        "const K: U32 = 8\nconst REV: [U32; 8] = [7, 6, 5, 4, 3, 2, 1, 0]\nfn twice(x: U32) -> U32 {{ x * 2 }}\n\
         {consts}\npub fn f(xs: [U32; {n}], i: U32) -> U32 {{\n  xs[{index}]\n}}\n"
    );
    let inner = index.matches('[').count();
    source(&src, inner + 1)
}

#[test]
fn an_element_of_a_table_of_constants_has_the_values_of_the_table() {
    // No element interval before evaluation, as after it (Values::int_ranges).
    let empty = crate::tests::core("const EMPTY: [U32; 0] = []\n");
    assert_eq!(crate::bounds::const_intervals(&empty), [None]);
    let t = |init: &str, n| table(&format!("const T: [U32; 2] = {init}"), "T[i & 1]", n);
    assert!(table("", "REV[i & 7]", 8) && !table("", "REV[i & 7]", 7));
    // A table of an element as long as the array is out of it.
    assert!(t("[3, 8]", 9) && !t("[3, 8]", 8));
    // Of another table: a name of it, its rows, an element of it.
    assert!(table("const T: [U32; 8] = REV", "T[i & 7]", 8) && !table("const T: [U32; 8] = REV", "T[i & 7]", 7));
    let grid = "const T: [[U32; 8]; 2] = [REV, REV]";
    assert!(table(grid, "T[i & 1][i & 7]", 8) && !table(grid, "T[i & 1][i & 7]", 7));
    assert!(t("[REV[K - 1], REV[1]]", 8) && !t("[REV[K - 1], REV[1]]", 7));
    let rows = "const G: [[U32; 3]; 2] = [[1, 5, 2], [9, 0, 4]]\nconst T: [[U32; 3]; 2] = [G[1], G[0]]";
    assert!(table(rows, "T[i & 1][i % 3]", 10) && !table(rows, "T[i & 1][i % 3]", 9));
    let s1 = "const S: U32 = REV[2]";
    assert!(table(s1, "S", 8) && !table(s1, "S", 7));
    // A repeat, and a narrow element widened.
    assert!(t("[K; 2]", 9) && !t("[K; 2]", 8));
    let narrow = "const B: U8 = 200\nconst T: [U32; 2] = [B as U32, 1]";
    assert!(table(narrow, "T[i & 1]", 201) && !table(narrow, "T[i & 1]", 200));
    // A call of a function of a constant declared after.
    let later = "const T: [U32; 2] = [size(), 1]\nfn size() -> U32 { L }\nconst L: U32 = 5";
    assert!(table(later, "T[i & 1]", 6) && !table(later, "T[i & 1]", 5));
    // An `if`, of its arms.
    assert!(t("[if K > 4 { 9 } else { 2 }, 1]", 10) && !t("[if K > 4 { 9 } else { 2 }, 1]", 9));
    // A call: every value of its type, never in range (its value is 200).
    assert!(!t("[twice(100), 1]", 4) && !t("[twice(100), 1]", 256) && !t("[twice(4), 1]", 9));
}

/// Of a Core made by hand, of `xs: [U32; 3]`: `xs[T[0]]` of `const T = [1,
/// k]`, or of `const T = U` and `const U = [1, k]` when `alias` (when not
/// `call`), and `xs[f()]` of `fn f() -> U32 { k }`.
#[test]
fn a_table_and_a_function_of_a_literal_made_by_hand() {
    let of = |k, call: bool, alias: bool| {
        let mut m = module(TyKind::Array(Types::U32, 3), &[], |_| Vec::new());
        let (xs, row) = (m.fns[0].params[0].ty, m.tys.intern(TyKind::Array(Types::U32, 2)));
        let init = Expr::new(row, sp(), ExprKind::Array(vec![u32_(1), u32_(k)]));
        let u = Expr::new(row, sp(), ExprKind::Const(ConstId(1)));
        m.consts.push(ConstDef::new(
            "T".into(),
            row,
            sp(),
            onsa_sema::DefId(0),
            ConstInit::Expr(if alias { u } else { init.clone() }),
        ));
        m.consts.push(ConstDef::new("U".into(), row, init.span, onsa_sema::DefId(0), ConstInit::Expr(init)));
        let f = FnDef { name: "f".into(), params: Vec::new(), ret: Types::U32, locals: Vec::new(), ..m.fns[0].clone() };
        m.fns.push(FnDef { body: Some(value(u32_(k))), ..f });
        let t = Box::new(Expr::new(row, sp(), ExprKind::Const(ConstId(0))));
        let index = match call {
            true => Expr::new(Types::U32, sp(), ExprKind::Call { callee: Callee::Fn(FnId(1)), args: Vec::new() }),
            false => Expr::new(
                Types::U32,
                sp(),
                ExprKind::Index { base: t, index: Box::new(u32_(0)), bounds: Bounds::Checked },
            ),
        };
        m.fns[0].body = Some(Block { stmts: vec![read(xs, index)], value: None });
        m.fill_all_facts();
        let mut marked = m.clone();
        crate::bounds::module(&mut marked);
        verify(&marked).unwrap_or_else(|e| panic!("{e}"));
        all_proved(&m, &marked, if call { 1 } else { 2 })
    };
    assert!(of(2, false, false) && !of(3, false, false));
    assert!(of(2, false, true) && !of(3, false, true));
    assert!(of(2, true, false) && !of(3, true, false));
}

/// A row of a table of constants whose index the normal form names before an
/// `if` that may panic (`GRID[__t][…]`, R-566), or a local of a row: its elements
/// have the values of the table, for the stage before and the verifier
/// after the normal form.
#[test]
fn a_named_row_of_a_table_of_constants_has_the_values_of_the_table() {
    let src = |n, index: &str| {
        format!(
            "const GRID: [[U32; 3]; 2] = [[1, 5, 2], [9, 0, 4]]\npub fn f(xs: [U32; {n}], a: U32, c: U32, w: U32) -> U32 {{\n  \
             let r = GRID[a & 1]\n  xs[{index}] + r[0]\n}}\n"
        )
    };
    let named = "GRID[(a * c) % 2][(if a == c { panic(\"no\") } else { w }) % 3]";
    let d = crate::dump::dump_item(&crate::tests::core(&src(10, named)), "t.f");
    assert!(d.contains("let __t@") && d.contains("xs[known const t.GRID[known __t@"), "{d}");
    assert!(source(&src(10, named), 5) && !source(&src(9, named), 5));
    assert!(source(&src(10, "r[w % 3]"), 4) && !source(&src(9, "r[w % 3]"), 4));
}

/// The indexes of the function `t.<name>` of `m`: those known in range and all.
fn known_of(m: &Module, name: &str) -> (usize, usize) {
    let (mut known, mut all) = (0, 0);
    let mut one = m.clone();
    one.fns.retain(|f| f.name == format!("t.{name}"));
    each_index(&mut one, &mut |b| (known, all) = (known + usize::from(*b == Bounds::Known), all + 1));
    (known, all)
}

/// V-37: the parameter of the variable of a `par~` of the stage of an event
/// has the values its callers give it, of the record of the lowering: from
/// a first not 0 (`i -% 2`), in a stage another calls (`ev_0` → `ev_1`), to
/// the last of `U32`. Every index of the replica there is proved.
#[test]
fn the_parameter_of_a_replica_has_the_values_of_its_par() {
    let m = super::verify_tests::replicas();
    for name in ["f.__ev_0", "f.__ev_1"] {
        let (known, all) = known_of(&m, name);
        assert!(all >= 2 && known == all, "{name}: {known} of {all}");
    }
    let d = crate::dump::dump_item(&m, "t.f.__ev_1");
    assert!(d.contains("s.1[known (i -% 2:U32)].0[known j].0") && !d.contains("(i - 2:U32)"), "{d}");
    let top = "flow gen(x: U32 at sample) -> U32 at event { if x % 3 != 0 { Some(x) } else { None } }
flow fwd(m: U32 at event) -> U32 at event { Some(m) }
pub flow f(x: U32 at sample) -> U32 at sample {
  let d = gen~(x)
  let r = par~ i in 4294967294..=4294967295 { (match~ fwd~(d + i) { 0 => 9, n => prev~(n) }) at sample }
  r[0] + r[1]
}
";
    let m = crate::tests::core(top);
    let ev_1 = super::verify_tests::fn_id(&m, "f.__ev_1");
    let ranges = &m.flows.last().expect("f").fns.ranges;
    assert!(matches!(ranges[..], [Given { fn_, from: 4294967294, count: 2, .. }] if fn_ == ev_1), "{ranges:?}");
    let (known, all) = known_of(&m, "f.__ev_1");
    assert!(all >= 1 && known == all, "{known} of {all}");
}

/// V-37 and V-25 of a record not of the values the callers give: of one
/// value more, the index of the replica is not proved below its number (V-25);
/// of one less, nor a call of a value past it (V-37). A parameter of a record
/// the body writes has not its values: its index is not proved (V-25).
#[test]
fn a_record_of_other_values_is_rejected() {
    let changed = |count: u32, first: u32| {
        let mut m = super::verify_tests::replicas();
        let fl = m.flows.last_mut().expect("f");
        fl.fns.ranges.iter_mut().filter(|r| r.count == 3).for_each(|r| (r.from, r.count) = (first, count));
        verify(&m).map_err(|e| e.rule)
    };
    assert_eq!(changed(3, 2), Ok(()));
    assert_eq!(changed(4, 2), Err(Rule::V25));
    assert_eq!(changed(2, 2), Err(Rule::V37));
    assert_eq!(changed(3, 3), Err(Rule::V37));
    let mut m = super::verify_tests::replicas();
    let ev_1 = super::verify_tests::fn_id(&m, "f.__ev_1");
    let f = &mut m.fns[ev_1.0 as usize];
    let i = f.params.iter().map(|p| p.local).find(|l| f.locals[l.0 as usize].name == "i").expect("i");
    f.body.as_mut().expect("a body").stmts.push(stmt(StmtKind::Assign(Place::Local(i), u32_(0))));
    m.writes = Default::default();
    assert_eq!(verify(&m).expect_err("V-25").rule, Rule::V25);
}

/// The facts of an integer (its interval) or of an array of them (that of
/// its elements, read at `[0]` and `[0][0]`) of `e` in `env`.
fn fact(env: &crate::bounds::Env<'_>, e: &Expr, m: &Module) -> Option<Val> {
    let mut e = e.clone();
    while let TyKind::Array(elem, _) = m.tys.kind(e.ty) {
        e = at(*elem, e, u32_(0));
    }
    env.interval(&e)
}

/// `base[i]` of a value of `ty`, checked.
fn at(ty: CTy, base: Expr, i: Expr) -> Expr {
    Expr::new(ty, sp(), ExprKind::Index { base: Box::new(base), index: Box::new(i), bounds: Bounds::Checked })
}

/// What a form of a fact of [`names`] reads: `t` (a `let` of `X2`) and
/// `i` (the variable of a `for`), and the types of `X2` and of its rows.
struct Named {
    t: Expr,
    i: Expr,
    grid: CTy,
    row: CTy,
}

impl Named {
    fn x2(&self) -> Expr {
        Expr::new(self.grid, sp(), ExprKind::Const(ConstId(1)))
    }
}

/// Of `g(a: U32, b: U32)` and the constants `K = 5` and `X2 = [[1, 3, 2],
/// [0, 3, 1]]`, in `let t = X2` and `for i in 0 ..< 2 { … }`: the facts of
/// the form `make` gives, and those of each name of it there: `let x = e`,
/// the read aliases `alias r = x` (a name of a `__t`) and `alias rr = r`
/// (of an alias), and of a place, `alias p = e`.
fn names(make: impl Fn(&Named) -> Expr) -> Vec<Option<Val>> {
    let mut m = Module::default();
    let row = m.tys.intern(TyKind::Array(Types::U32, 3));
    let grid = m.tys.intern(TyKind::Array(row, 2));
    let n = Named { t: local(grid, 3), i: local(Types::U32, 2), grid, row };
    let (e, x2) = (make(&n), n.x2());
    let rows = [[1, 3, 2], [0, 3, 1]].map(|r| Expr::new(row, sp(), ExprKind::Array(r.map(u32_).into())));
    m.consts.push(ConstDef::new("K".into(), Types::U32, sp(), onsa_sema::DefId(0), ConstInit::Expr(u32_(5))));
    m.consts.push(ConstDef::new(
        "X2".into(),
        grid,
        sp(),
        onsa_sema::DefId(0),
        ConstInit::Expr(Expr::new(grid, sp(), ExprKind::Array(rows.into()))),
    ));
    let read = LocalKind::Alias { write: false };
    let mut locals = ["a", "b", "i"].map(|n| Local::value(n, Types::U32)).to_vec();
    locals.extend([Local::value("t", grid), Local::value("x", e.ty)]);
    locals.extend(["r", "rr", "p"].map(|n| Local { kind: read, ..Local::value(n, e.ty) }));
    let mut body = vec![stmt(StmtKind::Let(LocalId(4), e.clone()))];
    body.push(stmt(StmtKind::Alias(LocalId(5), Place::Local(LocalId(4)))));
    body.push(stmt(StmtKind::Alias(LocalId(6), Place::Local(LocalId(5)))));
    body.extend(e.as_place().map(|p| stmt(StmtKind::Alias(LocalId(7), p))));
    let stmts = vec![stmt(StmtKind::Let(LocalId(3), x2)), for_(2, u32_(0), u32_(2), false, body)];
    let params = [0, 1].map(|l| Param { local: LocalId(l), mode: Mode::Borrow, ty: Types::U32 }).into();
    let f = module(TyKind::Unit, &[], |_| Vec::new()).fns.remove(0);
    m.fns.push(FnDef { params, locals, body: Some(Block { stmts, value: None }), ..f });
    m.fill_all_facts();
    let tables = crate::bounds::tables(&m);
    let mut env =
        crate::bounds::Env::new(Parts { tys: &m.tys, types: &m.types }, &tables, Some((FnId(0), &m.fns[0])), None);
    let stmts = &m.fns[0].body.as_ref().expect("a body").stmts;
    env.define(&stmts[0]);
    let StmtKind::ForRange { body, .. } = &stmts[1].kind else { unreachable!("a for") };
    let saved = env.variable(crate::walk::Of::Stmt(&stmts[1])).and_then(|v| env.enter(v));
    body.stmts.iter().for_each(|s| env.define(s));
    let named: Vec<Expr> = (4..4 + body.stmts.len() as u32).map(|l| local(e.ty, l)).collect();
    let facts = std::iter::once(&e).chain(&named).map(|x| fact(&env, x, &m)).collect();
    env.leave(saved);
    facts
}

/// A name has the facts of what it names (`Env::define`, which the verifier
/// needs of the normal form, `design/04-core.md`): of each form of a fact,
/// a `let`, a read alias of it (a `__t` named), an alias of that alias and,
/// of a place, an alias of the place.
#[test]
fn a_name_has_the_facts_of_what_it_names() {
    let iv = |lo, hi| Some(Of(crate::bounds::Iv { lo, hi }));
    // `a % n`, `b % n` of the parameters.
    fn rem(l: u32, n: i128) -> Expr {
        bin(BinOp::Rem, Overflow::Checked, local(Types::U32, l), u32_(n))
    }
    type Make = fn(&Named) -> Expr;
    let forms: [(&str, Make, _); 13] = [
        ("a literal", |_| u32_(7), iv(7, 7)),
        ("a % 4", |_| rem(0, 4), iv(0, 3)),
        ("the variable of a for", |n| n.i.clone(), iv(0, 1)),
        ("a constant", |_| Expr::new(Types::U32, sp(), ExprKind::Const(ConstId(0))), iv(5, 5)),
        ("X2[i][b % 3]", |n| at(Types::U32, at(n.row, n.x2(), n.i.clone()), rem(1, 3)), iv(0, 3)),
        ("t[i][b % 3]", |n| at(Types::U32, at(n.row, n.t.clone(), n.i.clone()), rem(1, 3)), iv(0, 3)),
        ("min", |_| min_max(false, rem(0, 4), u32_(2)), iv(0, 2)),
        ("an if", |_| if_(&local(Types::U32, 0), value(u32_(2)), value(u32_(9))), iv(2, 9)),
        ("a block", |_| Expr::new(Types::U32, sp(), ExprKind::Block(value(u32_(6)))), iv(6, 6)),
        ("X2", |n| n.x2(), iv(0, 3)),
        ("X2[i]", |n| at(n.row, n.x2(), n.i.clone()), iv(0, 3)),
        ("t", |n| n.t.clone(), iv(0, 3)),
        ("t[i]", |n| at(n.row, n.t.clone(), n.i.clone()), iv(0, 3)),
    ];
    for (name, make, want) in forms {
        let facts = names(make);
        assert!(facts.len() >= 4 && facts.iter().all(|f| *f == want), "{name}: {facts:?}");
    }
}

/// The ends of the intervals of [`the_rules_are_monotone`].
const ENDS: [u64; 7] = [0, 1, 2, 3, 7, 8, 255];

/// Of `g(a: U8, b: U8)` of no body: its [`Env`](crate::bounds::Env), in
/// the bodies of `for a in x` and `for b in y` (`..=`) as `look` sees it.
fn in_loops<T>(normal: bool, x: Val, y: Val, look: impl FnOnce(&mut crate::bounds::Env<'_>) -> T) -> T {
    let mut m = module(TyKind::Unit, &[U8_, U8_, U8_], |_| Vec::new());
    m.fns[0].locals.remove(0);
    m.fns[0].params.clear();
    if normal {
        m.form = crate::verify::Form::Normal;
    }
    let tables = crate::bounds::tables(&m);
    let mut env =
        crate::bounds::Env::new(Parts { tys: &m.tys, types: &m.types }, &tables, Some((FnId(0), &m.fns[0])), None);
    let mut saved = Vec::new();
    for (l, iv) in [(0, x), (1, y)] {
        let Of(iv) = iv else {
            // A let in an empty loop gives a Never operand outside the loop.
            let empty = for_(2, int(U8_, 1), int(U8_, 0), true, Vec::new());
            let scope = env.enter(env.variable(crate::walk::Of::Stmt(&empty)).unwrap());
            env.define(&stmt(StmtKind::Let(LocalId(l), int(U8_, 1))));
            env.leave(scope);
            continue;
        };
        let ends = (int(U8_, iv.lo as i128), int(U8_, iv.hi as i128));
        let s = for_(l, ends.0, ends.1, true, Vec::new());
        saved.push(env.variable(crate::walk::Of::Stmt(&s)).and_then(|v| env.enter(v)));
    }
    let r = look(&mut env);
    saved.into_iter().rev().for_each(|s| env.leave(s));
    r
}

/// Observe both operands and the variable of `for v in a ..< b` at
/// each marker, including the continuing path past a return.
fn under_conditions() -> Block {
    use super::bounds_facts_tests::{at, block};
    let (a, b) = (local(U8_, 0), local(U8_, 1));
    let cmp =
        |op, x: Expr, y: Expr| Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op, lhs: Box::new(x), rhs: Box::new(y) });
    let both = |c| stmt(StmtKind::If(c, block(vec![at(1)]), block(vec![at(2)])));
    // Only a is a key, so the reversed atom cannot mask a missing check.
    let rhs = bin(BinOp::BitOr, Overflow::Checked, b.clone(), int(U8_, 0));
    let mut forms = vec![both(cmp(CmpOp::Lt, a.clone(), rhs))];
    for op in [CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge, CmpOp::Eq, CmpOp::Ne] {
        let c = cmp(op, a.clone(), b.clone());
        forms.push(both(c.clone()));
        forms.push(both(cmp(op, bin(BinOp::Add, Overflow::Checked, a.clone(), int(U8_, 1)), b.clone())));
        let outer = cmp(CmpOp::Lt, a.clone(), int(U8_, 3));
        let and = ExprKind::Logic { op: LogicOp::And, lhs: Box::new(outer.clone()), rhs: Box::new(c.clone()) };
        forms.push(both(Expr::new(Types::BOOL, sp(), and)));
        let leaves = stmt(StmtKind::If(c.clone(), block(vec![stmt(StmtKind::Return(None))]), Block::default()));
        forms.push(stmt(StmtKind::If(outer, block(vec![both(c), leaves, at(3)]), block(vec![at(4)]))));
    }
    block(forms)
}

/// A row and a span named in a loop, read after leaving its scope, as
/// in the join of an arm. The slice ends use a local from that loop too.
fn row_and_lengths(empty: bool) -> [Val; 5] {
    let mut m = module(TyKind::Span(Types::U32), &[Types::U32, Types::U32], |_| Vec::new());
    m.form = crate::verify::Form::Normal;
    let span = m.fns[0].params[0].ty;
    let row = m.tys.intern(TyKind::Array(Types::U32, 2));
    for ty in [row, span, span, span] {
        m.fns[0].locals.push(Local::value("l", ty));
    }
    let init = Expr::new(row, sp(), ExprKind::Array(vec![u32_(1), u32_(2)]));
    m.consts.push(ConstDef::new("T".into(), row, sp(), onsa_sema::DefId(0), ConstInit::Expr(init)));
    let tables = crate::bounds::tables(&m);
    let mut env =
        crate::bounds::Env::new(Parts { tys: &m.tys, types: &m.types }, &tables, Some((FnId(0), &m.fns[0])), None);
    let s = for_(1, u32_(i128::from(empty)), u32_(0), true, Vec::new());
    let saved = env.enter(env.variable(crate::walk::Of::Stmt(&s)).unwrap());
    let bind = |id, e| stmt(StmtKind::Let(LocalId(id), e));
    env.define(&bind(2, u32_(1)));
    env.define(&bind(3, Expr::new(row, sp(), ExprKind::Const(ConstId(0)))));
    env.define(&bind(4, local(span, 0)));
    env.leave(saved);
    let arg = |expr| Arg { mode: Mode::Borrow, expr };
    let end = local(Types::U32, 2);
    for (id, a, b) in [(5, end.clone(), u32_(2)), (6, u32_(0), end)] {
        let args = [local(span, 0), a, b].map(arg).into();
        env.define(&bind(id, Expr::new(span, sp(), ExprKind::Prim { prim: Prim::Slice, args })));
    }
    // The index proved for length 1 stays proved when the length becomes Never.
    assert!(env.proved(&u32_(0), span, crate::bounds::Base::Expr(&local(span, 5))));
    let index = |base| ExprKind::Index { base: Box::new(base), index: Box::new(u32_(0)), bounds: Bounds::Checked };
    let len = |id| ExprKind::Prim { prim: Prim::Len, args: vec![arg(local(span, id))] };
    [index(local(row, 3)), len(4), len(5), len(6), index(local(span, 5))]
        .map(|kind| env.interval(&Expr::new(Types::U32, sp(), kind)).unwrap())
}

#[test]
fn exits_join_only_values_that_return() {
    let src = r#"const T: [U32; 2] = [1, 2]
pub fn f(i: U32) -> U32 {
  let v = match i {
    x if x < 2 => 1,
    x if x < 3 => panic("p"),
    _ => 0,
  }
  T[v]
}
"#;
    assert!(source(src, 1));
}

/// The rules are monotone (`design/04-core.md`): of children of fewer
/// values, a result of the same or fewer, so that the verifier proves again
/// on the Core the normalization and the evaluation of the `const`s made
/// narrower. Of each binary operation of `U8` over two intervals of the
/// ends [`ENDS`] (of no rule, every value of the type), and of the values
/// of the variable of a `for` of those ends (of no value, its body does not
/// run: the least, as all is proved there).
#[test]
fn the_rules_are_monotone() {
    use crate::bounds::Iv;
    let one = Of(Iv { lo: 1, hi: 1 });
    let full = Of(Iv { lo: 0, hi: u32::MAX.into() });
    assert_eq!(row_and_lengths(false), [Of(Iv { lo: 1, hi: 2 }), full, one, one, full]);
    assert_eq!(row_and_lengths(true), [Never; 5]);
    let mut ivs: Vec<Val> = ENDS
        .iter()
        .flat_map(|&lo| ENDS.iter().filter(move |&&hi| lo <= hi).map(move |&hi| Of(Iv { lo, hi })))
        .collect();
    ivs.push(Never);
    let within = |a: Val, b: Val| match (a, b) {
        (Never, _) => true,
        (Of(_), Never) => false,
        (Of(a), Of(b)) => b.lo <= a.lo && a.hi <= b.hi,
    };
    // Of the results `table` by the indexes of `ivs`: of every pair of operands, and every narrower pair.
    let n = ivs.len();
    let pairs: Vec<_> = (0..n * n).map(|p| (p / n, p % n)).filter(|&(i, k)| within(ivs[k], ivs[i])).collect();
    let check = |what: &str, wide: &[Vec<Val>], narrow: &[Vec<Val>]| {
        for &(i, k) in &pairs {
            for &(j, l) in &pairs {
                let (narrow, wide) = (narrow[k][l], wide[i][j]);
                let ok = within(narrow, wide);
                assert!(ok, "{what}: {narrow:?} of {:?} not in {wide:?} of {:?}", (ivs[k], ivs[l]), (ivs[i], ivs[j]));
            }
        }
    };
    let (a, b) = (local(U8_, 0), local(U8_, 1));
    let table_of = |e: &Expr| {
        let of = |x, y| in_loops(false, x, y, |env| env.interval(e).unwrap());
        ivs.iter().map(|&x| ivs.iter().map(|&y| of(x, y)).collect()).collect::<Vec<Vec<Val>>>()
    };
    let strict = |what: &str, table: &[Vec<Val>]| {
        assert!(table.iter().all(|row| row[n - 1] == Never) && table[n - 1].iter().all(|v| *v == Never), "{what}");
        assert!(table.iter().flatten().any(|v| *v != Never), "{what}");
        check(what, table, table);
    };
    let ops = [BinOp::BitAnd, BinOp::BitOr, BinOp::BitXor, BinOp::Shr, BinOp::Shl, BinOp::Add, BinOp::Mul];
    for op in ops.into_iter().chain([BinOp::Sub, BinOp::Div, BinOp::Rem]) {
        strict(&format!("{op:?}"), &table_of(&bin(op, Overflow::Checked, a.clone(), b.clone())));
    }
    for max in [false, true] {
        strict(&format!("min/max, max {max}"), &table_of(&min_max(max, cast(a.clone()), cast(b.clone()))));
    }
    let table = table_of(&if_(&u32_(0), value(cast(a.clone())), value(cast(b.clone()))));
    assert_eq!(table[n - 1], ivs);
    assert!(table.iter().zip(&ivs).all(|(row, x)| row[n - 1] == *x));
    check("join", &table, &table);
    // The ends of a `for`: Never at either end makes the body unreachable.
    for inclusive in [false, true] {
        let s = for_(2, a.clone(), b.clone(), inclusive, Vec::new());
        let of = |x, y| {
            in_loops(false, x, y, |env| {
                let saved = env.variable(crate::walk::Of::Stmt(&s)).and_then(|v| env.enter(v));
                let v = env.interval(&local(U8_, 2)).expect("a value of U8");
                env.leave(saved);
                v
            })
        };
        let table: Vec<Vec<Val>> = ivs.iter().map(|&x| ivs.iter().map(|&y| of(x, y)).collect()).collect();
        strict(&format!("for, inclusive {inclusive}"), &table);
    }
    // A table per marker and value, with and without facts. Never is the least result.
    let forms = under_conditions();
    let range = for_(2, a.clone(), b.clone(), false, Vec::new());
    let observe = |normal, x, y| {
        in_loops(normal, x, y, |env| {
            let mut out = Vec::new();
            super::bounds_facts_tests::walk(env, &forms, &mut |env, _| {
                for e in [&a, &b] {
                    out.push(env.interval(e).unwrap());
                }
                let saved = env.enter(env.variable(crate::walk::Of::Stmt(&range)).unwrap());
                out.push(env.interval(&local(U8_, 2)).unwrap());
                env.leave(saved);
            });
            assert_eq!(out.len(), (2 + 6 * 10) * 3);
            out
        })
    };
    let tables = [false, true].map(|normal| {
        ivs.iter().map(|&x| ivs.iter().map(|&y| observe(normal, x, y)).collect::<Vec<_>>()).collect::<Vec<_>>()
    });
    // Both outcomes of the first comparison are dead if either side gives no value.
    let with = &tables[1];
    for probes in with[n - 1].iter().chain(with.iter().map(|row| &row[n - 1])) {
        assert_eq!(&probes[..6], &[Never; 6]);
    }
    for p in 0..tables[0][0][0].len() {
        let [without, with] =
            tables.each_ref().map(|t| t.iter().map(|row| row.iter().map(|v| v[p]).collect()).collect::<Vec<_>>());
        let what = format!("condition probe {p}");
        check(&what, &without, &without);
        check(&what, &with, &with);
        check(&what, &without, &with);
    }
}

/// The stage reads no call of a function whose body is not of a literal or
/// a constant alone (W8-19 U1b/b M-1), of `Y3[g(k, b, a)]` of `let k = 1`
/// (of the number of `z` in `f`): of its parameter `z`, of a statement
/// before its literal (`return 99`), of an operation (`z * 2`). Of a
/// literal, it does.
#[test]
fn a_call_of_a_body_not_an_atom_is_not_read() {
    let src = |body: &str| {
        format!(
            "fn g(x: U32, y: U32, z: U32) -> U32 {{\n{body}\n}}\nconst Y3: [U32; 3] = [5, 6, 7]\n\
             pub fn f(a: U32, b: U32) -> U32 {{\n  let k = 1\n  Y3[g(k, b, a)] + k\n}}\n"
        )
    };
    assert!(source(&src("  1"), 1));
    assert!(!source(&src("  z"), 1));
    assert!(!source(&src("  if x > 1 {\n    return 99\n  }\n  1"), 1));
    assert!(!source(&src("  z * 2"), 1));
}
