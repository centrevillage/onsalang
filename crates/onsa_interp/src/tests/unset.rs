//! W8-07 U5: a value not yet written (`ExprKind::Unset`, V-27) on hand-built
//! Core. An array is unset by element (of `F32` too), another type of the
//! program whole: a read of an unset leaf, a part of one read and a write
//! into a part of one are internal errors at the node that reads or writes;
//! a copy of a whole value carries what is unset in it. The zero of a long
//! chain of types is made with no recursion (R-319).

use onsa_core::*;
use onsa_diag::internal::InternalBug;
use onsa_diag::{FileId, Span};

use super::{panic_of, sp};
use crate::value::{ArrayData, unset, zero};
use crate::{Interp, Value};

const F32: CTy = Types::float(FloatKind::F32);

/// The position of the node that reads or writes.
fn at() -> Span {
    Span::new(FileId(0), 7, 9)
}

/// The types of [`module`]: `[U32; 2]`, `[F32; 2]` and `S { x: U32 }`.
struct Tys {
    a: CTy,
    fa: CTy,
    s: CTy,
}

/// The locals of each function: `n: U32`, `a: [U32; 2]`, `fa: [F32; 2]`, `s: S`, `c: [U32; 2]`.
const N: u32 = 0;
const A: u32 = 1;
const FA: u32 = 2;
const S: u32 = 3;
const C: u32 = 4;

fn local(l: u32, ty: CTy) -> Expr {
    Expr::new(ty, sp(), ExprKind::Local(LocalId(l)))
}

fn place(l: u32) -> Place {
    Place::Local(LocalId(l))
}

fn u32_(n: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(n)))
}

fn f32_(x: f32) -> Expr {
    Expr::new(F32, sp(), ExprKind::Lit(Lit::F32(x)))
}

/// `base[i]` of a place, the place.
fn elem(base: Place, i: i128) -> Place {
    Place::Index(Box::new(base), Box::new(u32_(i)), sp(), Bounds::Checked)
}

/// `l[i]` read at `at`.
fn read_elem(l: u32, of: CTy, ty: CTy, i: i128) -> Expr {
    Expr::new(
        ty,
        at(),
        ExprKind::Index { base: Box::new(local(l, of)), index: Box::new(u32_(i)), bounds: Bounds::Checked },
    )
}

/// `let l = unset`.
fn let_unset(l: u32, ty: CTy) -> Stmt {
    Stmt { span: sp(), kind: StmtKind::Let(LocalId(l), Expr::new(ty, sp(), ExprKind::Unset)) }
}

fn assign(p: Place, e: Expr, span: Span) -> Stmt {
    Stmt { span, kind: StmtKind::Assign(p, e) }
}

/// A function of `stmts` and the value `value`; of `param`, of one
/// parameter `a: [U32; 2]` of its mode (the local `n` is then the parameter).
fn func(t: &Tys, stmts: Vec<Stmt>, value: Expr, param: Option<Mode>) -> FnDef {
    let names = [("n", Types::U32), ("a", t.a), ("fa", t.fa), ("s", t.s), ("c", t.a)];
    let mut locals: Vec<_> = names.iter().map(|&(n, ty)| Local::value(n, ty)).collect();
    let params = param.map(|mode| {
        locals[0] = Local::value("p", t.a);
        Param { local: LocalId(0), mode, ty: t.a }
    });
    FnDef {
        env: 0,
        wrapper: false,
        name: "f".into(),
        params: params.into_iter().collect(),
        ret: value.ty,
        sret: false,
        rt: false,
        locals,
        body: Some(Block { stmts, value: Some(Box::new(value)) }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    }
}

/// The module of the types of [`Tys`] and the functions `fns` makes.
fn module(fns: impl FnOnce(&Tys) -> Vec<FnDef>) -> Module {
    module_fa(2, fns)
}

/// [`module`], of `fa: [F32; n]`.
fn module_fa(n: u32, fns: impl FnOnce(&Tys) -> Vec<FnDef>) -> Module {
    let mut m = Module::default();
    m.types.push(TypeDef { name: "S".into(), kind: TypeDefKind::Struct { fields: vec![("x".into(), Types::U32)] } });
    let t = Tys {
        a: m.tys.intern(TyKind::Array(Types::U32, 2)),
        fa: m.tys.intern(TyKind::Array(F32, n)),
        s: m.tys.intern(TyKind::Struct(TypeId(0))),
    };
    m.fns = fns(&t);
    m
}

/// The internal error the first function of `m` stops with: its position and message.
fn stops(m: &Module) -> (Option<Span>, String) {
    let run = || Interp::new(m).call(FnId(0), Vec::new());
    let payload = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).expect_err("an internal error");
    let b = payload.downcast::<InternalBug>().unwrap_or_else(|p| std::panic::resume_unwind(p));
    (b.span, b.message)
}

/// The value of the first function of `m` called with `args`, shown.
fn runs(m: &Module, args: impl FnOnce() -> Vec<Value> + Send) -> String {
    crate::show(m, m.fn_(FnId(0)).ret, &Interp::new(m).call(FnId(0), args()).map_err(panic_of).expect("a value"))
}

const READ: &str = "a read of a place not yet written";
const PART: &str = "a part of a place not yet written";

/// A read of an unset scalar, of an element of an array of `U32` and of
/// `F32` not written, and of a field of a struct, which is unset whole,
/// is an internal error at the node that reads; so is a write into its field.
#[test]
fn a_read_of_what_is_not_yet_written_is_an_internal_error_where_it_is_read() {
    let scalar = module(|_| {
        let t = Tys { a: Types::U32, fa: Types::U32, s: Types::U32 };
        vec![func(&t, vec![let_unset(N, Types::U32)], Expr::new(Types::U32, at(), ExprKind::Local(LocalId(N))), None)]
    });
    assert_eq!(stops(&scalar), (Some(at()), READ.into()));
    let element = module(|t| {
        let stmts = vec![let_unset(A, t.a), assign(elem(place(A), 0), u32_(1), sp())];
        vec![func(t, stmts, read_elem(A, t.a, Types::U32, 1), None)]
    });
    assert_eq!(stops(&element), (Some(at()), READ.into()));
    let of_f32 = module(|t| {
        let stmts = vec![let_unset(FA, t.fa), assign(elem(place(FA), 0), f32_(1.0), sp())];
        vec![func(t, stmts, read_elem(FA, t.fa, F32, 1), None)]
    });
    assert_eq!(stops(&of_f32), (Some(at()), READ.into()));
    let field = module(|t| {
        let x = Expr::new(Types::U32, at(), ExprKind::Field { base: Box::new(local(S, t.s)), index: 0 });
        vec![func(t, vec![let_unset(S, t.s)], x, None)]
    });
    assert_eq!(stops(&field), (Some(at()), PART.into()));
    let written = module(|t| {
        let stmts = vec![let_unset(S, t.s), assign(Place::Field(Box::new(place(S)), 0), u32_(1), at())];
        vec![func(t, stmts, u32_(0), None)]
    });
    assert_eq!(stops(&written), (Some(at()), PART.into()));
}

/// Each element written, an array of `F32` unset is read as one of
/// `F32`; a copy of a whole array (a `let`, a `move`, an argument by value
/// or `inout`) carries an element not written yet, which the callee writes.
#[test]
fn a_copy_of_a_whole_value_carries_what_is_not_written() {
    let sum = module(|t| {
        let fa = |i| assign(elem(place(FA), i), f32_(i as f32 + 1.0), sp());
        let add = |a, b| {
            Expr::new(
                F32,
                sp(),
                ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Wrap, lhs: Box::new(a), rhs: Box::new(b) },
            )
        };
        let value = add(read_elem(FA, t.fa, F32, 0), read_elem(FA, t.fa, F32, 1));
        vec![func(t, vec![let_unset(FA, t.fa), fa(0), fa(1)], value, None)]
    });
    assert_eq!(runs(&sum, Vec::new), "3.0");
    // `let a = unset; a[0] = 5; let c = a; let c = move a; c[0]`.
    let copied = |by: ExprKind| {
        module(|t| {
            let c = Stmt { span: sp(), kind: StmtKind::Let(LocalId(C), Expr::new(t.a, sp(), by)) };
            let stmts = vec![let_unset(A, t.a), assign(elem(place(A), 0), u32_(5), sp()), c];
            vec![func(t, stmts, read_elem(C, t.a, Types::U32, 0), None)]
        })
    };
    assert_eq!(runs(&copied(ExprKind::Local(LocalId(A))), Vec::new), "5");
    assert_eq!(runs(&copied(ExprKind::Move(place(A))), Vec::new), "5");
    // `g(p)` of `let a = unset; a[0] = 5; g(a)`, by value or `inout`: `p[1] = 7; p[0] + p[1]`.
    for mode in [Mode::Move, Mode::Inout] {
        let m = module(|t| {
            let p = |i| read_elem(0, t.a, Types::U32, i);
            let sum = Expr::new(
                Types::U32,
                sp(),
                ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Wrap, lhs: Box::new(p(0)), rhs: Box::new(p(1)) },
            );
            let g = func(t, vec![assign(elem(place(0), 1), u32_(7), sp())], sum, Some(mode));
            let arg = Arg { mode, expr: local(A, t.a) };
            let call = Expr::new(Types::U32, sp(), ExprKind::Call { callee: Callee::Fn(FnId(1)), args: vec![arg] });
            let stmts = vec![let_unset(A, t.a), assign(elem(place(A), 0), u32_(5), sp())];
            vec![func(t, stmts, call, None), g]
        });
        assert_eq!(runs(&m, Vec::new), "12", "{mode:?}");
    }
}

/// [`unset`] opens an array by element, of `F32` too, of arrays too;
/// another type of no flow it leaves one unset value (of a state:
/// `onsa_tests/tests/interp.rs`). The zero of the same types.
#[test]
fn unset_opens_the_arrays() {
    let mut m = module(|_| Vec::new());
    let (s, fa) = (m.tys.intern(TyKind::Struct(TypeId(0))), m.tys.intern(TyKind::Array(F32, 2)));
    let fields = vec![("s".into(), s), ("fa".into(), fa)];
    m.types.push(TypeDef { name: "St".into(), kind: TypeDefKind::Struct { fields } });
    let st = m.tys.intern(TyKind::Struct(TypeId(1)));
    let (sts, fas) = (m.tys.intern(TyKind::Array(st, 2)), m.tys.intern(TyKind::Array(fa, 2)));
    let states = crate::value::state_types(&m);
    let shown = |t: CTy| crate::show(&m, t, &unset(&m, &states, t));
    assert_eq!(shown(st), "<unset>");
    assert_eq!(shown(sts), "[<unset>, <unset>]");
    assert_eq!(shown(fas), "[[<unset>, <unset>], [<unset>, <unset>]]");
    assert!(matches!(unset(&m, &states, fa), Value::Array(ArrayData::Unset(2))));
    let v = zero(&m, st, None);
    let Some([s, Value::Array(ArrayData::F32(xs))]) = v.struct_fields() else { panic!("zero of St") };
    assert!(matches!(s.struct_fields(), Some([Value::U32(0)])));
    assert_eq!(xs, &[0.0, 0.0]);
}

/// W8-07 U6f: an array of no element written is held by the number of its
/// elements (`ArrayData::Unset`; of arrays, each one of them), however
/// long; a read of an element of it is an internal error where it is read;
/// an element written, it is read and another is not yet; written whole
/// (`Repeat`, a literal), each element is read.
#[test]
fn an_unset_array_is_held_by_the_number_of_its_elements() {
    const BIG: u32 = 1_000_000;
    let mut m = module(|_| Vec::new());
    let (big, fa3) = (m.tys.intern(TyKind::Array(F32, BIG)), m.tys.intern(TyKind::Array(F32, 3)));
    let fas = m.tys.intern(TyKind::Array(fa3, 2));
    let states = crate::value::state_types(&m);
    assert!(matches!(unset(&m, &states, big), Value::Array(ArrayData::Unset(BIG))));
    let nested = unset(&m, &states, fas);
    assert!(
        matches!(&nested, Value::Array(ArrayData::Any(xs)) if xs.len() == 2
        && xs.iter().all(|x| matches!(x, Value::Array(ArrayData::Unset(3))))),
        "{nested:?}"
    );
    let last =
        module_fa(BIG, |t| vec![func(t, vec![let_unset(FA, t.fa)], read_elem(FA, t.fa, F32, BIG as i128 - 1), None)]);
    assert_eq!(stops(&last), (Some(at()), READ.into()));
    // `fa[1] = 1.5`, then `fa[i]`.
    let one = |i| {
        module_fa(4, |t| {
            let stmts = vec![let_unset(FA, t.fa), assign(elem(place(FA), 1), f32_(1.5), sp())];
            vec![func(t, stmts, read_elem(FA, t.fa, F32, i), None)]
        })
    };
    assert_eq!(runs(&one(1), Vec::new), "1.5");
    assert_eq!(stops(&one(0)), (Some(at()), READ.into()));
    assert_eq!(stops(&one(3)), (Some(at()), READ.into()));
    // `fa = whole`, then `fa[i]`.
    let whole = |n: u32, e: &dyn Fn(CTy) -> Expr, i| {
        module_fa(n, |t| {
            let stmts = vec![let_unset(FA, t.fa), assign(place(FA), e(t.fa), sp())];
            vec![func(t, stmts, read_elem(FA, t.fa, F32, i), None)]
        })
    };
    let repeat = |ty| Expr::new(ty, sp(), ExprKind::Repeat { elem: Box::new(f32_(0.5)), n: BIG });
    assert_eq!(runs(&whole(BIG, &repeat, BIG as i128 - 1), Vec::new), "0.5");
    let literal = |ty| Expr::new(ty, sp(), ExprKind::Array(vec![f32_(1.0), f32_(2.0)]));
    assert_eq!(runs(&whole(2, &literal, 1), Vec::new), "2.0");
}
