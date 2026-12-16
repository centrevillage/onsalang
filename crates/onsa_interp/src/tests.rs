//! Unit tests of the interpreter on hand-built Core (numeric rules of spec
//! §3.3, §3.4, §13.4 and the S-25 decisions). End-to-end tests over Onsa
//! source live in `crates/onsa_tests/tests/interp.rs`.

use onsa_core::prim::{MathFn, Prim};
use onsa_core::*;
use onsa_diag::{FileId, Span};

use crate::{Failure, Interp, Panic, Value};

/// The table of the types of the modules of these tests, which every one of
/// them starts from: a type of it has the same id in each.
fn tys() -> Types {
    let mut t = Types::default();
    let (u32t, i32t) = (Types::U32, Types::int(IntKind::I32));
    let kinds = [
        TyKind::Enum(TypeId(0)),
        TyKind::Array(u32t, 1),
        TyKind::Tuple(Box::new([u32t, u32t])),
        TyKind::Array(i32t, 1),
    ];
    for k in kinds {
        t.intern(k);
    }
    for k in
        [IntKind::I8, IntKind::I16, IntKind::I32, IntKind::I64, IntKind::U8, IntKind::U16, IntKind::U32, IntKind::U64]
    {
        t.intern(TyKind::Tuple(Box::new([Types::BOOL, Types::int(k)])));
    }
    t
}

/// The id of `k`, one of the types of [`tys`].
fn ty(k: TyKind) -> CTy {
    let mut t = tys();
    let n = t.kinds().len();
    let id = t.intern(k);
    assert_eq!(t.kinds().len(), n, "a type of `tys`");
    id
}

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn int(k: IntKind, n: i128) -> Expr {
    Expr::new(Types::int(k), sp(), ExprKind::Lit(Lit::Int(n)))
}

fn f32_(x: f32) -> Expr {
    Expr::new(Types::float(FloatKind::F32), sp(), ExprKind::Lit(Lit::F32(x)))
}

fn bin(op: BinOp, overflow: Overflow, a: Expr, b: Expr) -> Expr {
    let ty = a.ty;
    Expr::new(ty, sp(), ExprKind::Binary { op, overflow, lhs: Box::new(a), rhs: Box::new(b) })
}

fn prim(p: Prim, ty: CTy, args: Vec<Expr>) -> Expr {
    Expr::new(
        ty,
        sp(),
        ExprKind::Prim { prim: p, args: args.into_iter().map(|e| Arg { mode: Mode::Borrow, expr: e }).collect() },
    )
}

/// Run `e` as the body of a function with no parameters.
fn eval(e: Expr) -> Result<Value, Panic> {
    let m = Module {
        tys: tys(),
        fns: vec![FnDef {
            env: 0,
            wrapper: false,
            name: "f".into(),
            params: Vec::new(),
            ret: e.ty,
            sret: false,
            rt: false,
            locals: Vec::new(),
            body: Some(Block { stmts: Vec::new(), value: Some(Box::new(e)) }),
            span: sp(),
            fp_relaxed: false,
            test: None,
            decl: None,
            hoisted: Vec::new(),
            ret_local: None,
        }],
        ..Default::default()
    };
    let interp = Interp::new(&m);
    interp.call(FnId(0), Vec::new()).map_err(panic_of)
}

/// The panic of a failure that must be one.
fn panic_of(f: Failure) -> Panic {
    match f {
        Failure::Panic(p) => p,
        f => panic!("not a panic: {f:?}"),
    }
}

/// Run a test on the stack of a command: the interpreter runs only there (R-05).
fn on_stack(f: impl FnOnce() + Send) {
    onsa_diag::stack::run(f)
}

fn as_i128(v: Value) -> i128 {
    v.to_i128().expect("integer")
}

#[test]
fn checked_arithmetic_panics_on_overflow() {
    on_stack(|| {
        assert_eq!(
            as_i128(eval(bin(BinOp::Add, Overflow::Checked, int(IntKind::I32, 1), int(IntKind::I32, 2))).unwrap()),
            3
        );
        let e = eval(bin(BinOp::Add, Overflow::Checked, int(IntKind::I32, i32::MAX as i128), int(IntKind::I32, 1)))
            .unwrap_err();
        assert!(e.message.contains("overflow"), "{}", e.message);
        let e = eval(bin(BinOp::Mul, Overflow::Checked, int(IntKind::U8, 16), int(IntKind::U8, 16))).unwrap_err();
        assert!(e.message.contains("overflow"));
        let e = eval(bin(BinOp::Sub, Overflow::Checked, int(IntKind::U32, 0), int(IntKind::U32, 1))).unwrap_err();
        assert!(e.message.contains("overflow"));
    })
}

#[test]
fn wrapping_and_saturating() {
    on_stack(|| {
        assert_eq!(
            as_i128(
                eval(bin(BinOp::Add, Overflow::Wrap, int(IntKind::I32, i32::MAX as i128), int(IntKind::I32, 1)))
                    .unwrap()
            ),
            i32::MIN as i128
        );
        assert_eq!(
            as_i128(
                eval(bin(BinOp::Add, Overflow::Sat, int(IntKind::I32, i32::MAX as i128), int(IntKind::I32, 1)))
                    .unwrap()
            ),
            i32::MAX as i128
        );
        assert_eq!(
            as_i128(eval(bin(BinOp::Sub, Overflow::Wrap, int(IntKind::U8, 0), int(IntKind::U8, 1))).unwrap()),
            255
        );
        assert_eq!(as_i128(eval(bin(BinOp::Sub, Overflow::Sat, int(IntKind::U8, 0), int(IntKind::U8, 1))).unwrap()), 0);
        assert_eq!(
            as_i128(eval(bin(BinOp::Mul, Overflow::Wrap, int(IntKind::I8, 100), int(IntKind::I8, 3))).unwrap()),
            44
        );
        assert_eq!(
            as_i128(eval(bin(BinOp::Mul, Overflow::Sat, int(IntKind::I8, -100), int(IntKind::I8, 3))).unwrap()),
            -128
        );
    })
}

#[test]
fn division_rules() {
    on_stack(|| {
        // §3.4: truncation toward zero, remainder takes the dividend's sign.
        assert_eq!(
            as_i128(eval(bin(BinOp::Div, Overflow::Checked, int(IntKind::I32, -7), int(IntKind::I32, 2))).unwrap()),
            -3
        );
        assert_eq!(
            as_i128(eval(bin(BinOp::Rem, Overflow::Checked, int(IntKind::I32, -7), int(IntKind::I32, 2))).unwrap()),
            -1
        );
        let e = eval(bin(BinOp::Div, Overflow::Checked, int(IntKind::I32, 1), int(IntKind::I32, 0))).unwrap_err();
        assert!(e.message.contains("division by zero"));
        let e = eval(bin(BinOp::Div, Overflow::Checked, int(IntKind::I32, i32::MIN as i128), int(IntKind::I32, -1)))
            .unwrap_err();
        assert!(e.message.contains("overflow"));
        // `div_euclid` / `rem_euclid`.
        let v = eval(prim(
            Prim::RemEuclid(IntKind::I32),
            Types::int(IntKind::I32),
            vec![int(IntKind::I32, -7), int(IntKind::I32, 2)],
        ))
        .unwrap();
        assert_eq!(as_i128(v), 1);
    })
}

#[test]
fn shifts_are_checked_against_the_width() {
    on_stack(|| {
        assert_eq!(
            as_i128(eval(bin(BinOp::Shl, Overflow::Checked, int(IntKind::I32, 1), int(IntKind::U32, 31))).unwrap()),
            i32::MIN as i128
        );
        assert_eq!(
            as_i128(eval(bin(BinOp::Shr, Overflow::Checked, int(IntKind::I32, -8), int(IntKind::U32, 1))).unwrap()),
            -4
        );
        assert_eq!(
            as_i128(eval(bin(BinOp::Shr, Overflow::Checked, int(IntKind::U8, 0x80), int(IntKind::U32, 7))).unwrap()),
            1
        );
        let e = eval(bin(BinOp::Shl, Overflow::Checked, int(IntKind::I32, 1), int(IntKind::U32, 32))).unwrap_err();
        assert!(e.message.contains("shift"));
    })
}

#[test]
fn float_arithmetic_stays_in_f32() {
    on_stack(|| {
        let v = eval(bin(BinOp::Add, Overflow::Checked, f32_(0.1), f32_(0.2))).unwrap();
        assert_eq!(v.as_f32().unwrap(), 0.1f32 + 0.2f32);
        let v = eval(bin(BinOp::Rem, Overflow::Checked, f32_(-7.5), f32_(2.0))).unwrap();
        assert_eq!(v.as_f32().unwrap(), -1.5); // fmod keeps the dividend's sign
    })
}

#[test]
fn trunc_to_int_panics_or_saturates() {
    on_stack(|| {
        let p = |sat: bool, x: f32| {
            eval(prim(
                Prim::TruncToInt { from: FloatKind::F32, to: IntKind::I32, sat },
                Types::int(IntKind::I32),
                vec![f32_(x)],
            ))
        };
        assert_eq!(as_i128(p(false, -3.9).unwrap()), -3);
        assert!(p(false, 1e10).is_err());
        assert!(p(false, f32::NAN).is_err());
        assert_eq!(as_i128(p(true, 1e10).unwrap()), i32::MAX as i128);
        assert_eq!(as_i128(p(true, -1e10).unwrap()), i32::MIN as i128);
        assert_eq!(as_i128(p(true, f32::NAN).unwrap()), 0);
    })
}

#[test]
fn round_is_half_to_even_and_min_max_propagate_nan() {
    on_stack(|| {
        let math = |f: MathFn, x: f32, y: f32| {
            let args = if f.arity() == 2 { vec![f32_(x), f32_(y)] } else { vec![f32_(x)] };
            eval(prim(Prim::Math(f, FloatKind::F32), Types::float(FloatKind::F32), args)).unwrap().as_f32().unwrap()
        };
        assert_eq!(math(MathFn::Round, 0.5, 0.0), 0.0);
        assert_eq!(math(MathFn::Round, 1.5, 0.0), 2.0);
        assert_eq!(math(MathFn::Round, -2.5, 0.0), -2.0);
        assert!(math(MathFn::Min, f32::NAN, 1.0).is_nan());
        assert!(math(MathFn::Max, 1.0, f32::NAN).is_nan());
        assert_eq!(math(MathFn::Min, 1.0, 2.0), 1.0);
        assert!(math(MathFn::Min, -0.0, 0.0).is_sign_negative());
        assert!(math(MathFn::Max, -0.0, 0.0).is_sign_positive());
        assert_eq!(math(MathFn::Fmod, 5.5, 2.0), 1.5);
        assert_eq!(math(MathFn::Sqrt, 16.0, 0.0), 4.0);
    })
}

#[test]
fn int_to_float_rounds_to_nearest_even() {
    on_stack(|| {
        // 16777217 is halfway between two f32 values; nearest-even picks 16777216.
        let v = eval(prim(
            Prim::IntToFloat { from: IntKind::I32, to: FloatKind::F32 },
            Types::float(FloatKind::F32),
            vec![int(IntKind::I32, 16_777_217)],
        ))
        .unwrap();
        assert_eq!(v.as_f32().unwrap(), 16_777_216.0);
    })
}

/// The `(Bool, T)` of the parts of `narrow_from` and `checked_*` (S-71): the
/// value is 0 when it is not defined.
fn parts_of(v: Value) -> (bool, i128) {
    let Value::Tuple(xs) = v else { panic!("{v:?} is no tuple") };
    let [Value::Bool(ok), x] = xs.as_slice() else { panic!("{xs:?}") };
    (*ok, as_i128(x.clone()))
}

fn parts_ty(k: IntKind) -> CTy {
    ty(TyKind::Tuple(Box::new([Types::BOOL, Types::int(k)])))
}

#[test]
fn the_parts_of_narrow_and_checked_say_whether_the_value_is_defined() {
    on_stack(|| {
        let narrow = |from, to, x| {
            parts_of(eval(prim(Prim::NarrowParts { from, to }, parts_ty(to), vec![int(from, x)])).unwrap())
        };
        assert_eq!(narrow(IntKind::I64, IntKind::I32, 1 << 40), (false, 0));
        assert_eq!(narrow(IntKind::I64, IntKind::I32, -5), (true, -5));
        assert_eq!(narrow(IntKind::I32, IntKind::U8, -1), (false, 0));
        let parts =
            |op, k, a, b| parts_of(eval(prim(Prim::Parts(op, k), parts_ty(k), vec![int(k, a), int(k, b)])).unwrap());
        use onsa_core::prim::CheckedOp::*;
        assert_eq!(parts(Add, IntKind::U8, 200, 55), (true, 255));
        assert_eq!(parts(Add, IntKind::U8, 200, 56), (false, 0));
        assert_eq!(parts(Sub, IntKind::U32, 0, 1), (false, 0));
        assert_eq!(parts(Div, IntKind::I8, -128, -1), (false, 0));
        assert_eq!(parts(Div, IntKind::I8, 7, 0), (false, 0));
        assert_eq!(parts(Div, IntKind::I8, -7, 2), (true, -3));
    })
}

#[test]
fn bits_round_trip() {
    on_stack(|| {
        let v = eval(prim(Prim::ToBits(FloatKind::F32), Types::int(IntKind::U32), vec![f32_(1.0)])).unwrap();
        assert_eq!(as_i128(v), 0x3f80_0000);
    })
}

fn u32_() -> CTy {
    Types::int(IntKind::U32)
}

fn u32_local(i: u32) -> Expr {
    Expr::new(u32_(), sp(), ExprKind::Local(LocalId(i)))
}

fn read_const(i: u32) -> Expr {
    Expr::new(u32_(), sp(), ExprKind::Const(ConstId(i)))
}

fn call(f: u32, args: Vec<Expr>) -> Expr {
    Expr::new(
        u32_(),
        sp(),
        ExprKind::Call {
            callee: Callee::Fn(FnId(f)),
            args: args.into_iter().map(|e| Arg { mode: Mode::Borrow, expr: e }).collect(),
        },
    )
}

fn value_block(stmts: Vec<Stmt>, e: Expr) -> Block {
    Block { stmts, value: Some(Box::new(e)) }
}

/// `fn <name>(n: U32) -> U32 { if n == 0 { <zero> } else { <deeper> } }`, with
/// `extra` locals of type `ty` after `n`.
fn recursive_fn(name: &str, zero: Expr, deeper: Expr, extra: Vec<CTy>) -> FnDef {
    let cond = Expr::new(
        Types::BOOL,
        sp(),
        ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(u32_local(0)), rhs: Box::new(int(IntKind::U32, 0)) },
    );
    let body = Expr::new(
        u32_(),
        sp(),
        ExprKind::IfExpr {
            cond: Box::new(cond),
            then: value_block(Vec::new(), zero),
            else_: value_block(Vec::new(), deeper),
        },
    );
    let mut locals = vec![Local::value("n", u32_())];
    locals.extend(extra.into_iter().enumerate().map(|(i, ty)| Local::value(format!("k{i}"), ty)));
    FnDef {
        env: 0,
        wrapper: false,
        name: name.into(),
        params: vec![Param { local: LocalId(0), mode: Mode::Borrow, ty: u32_() }],
        ret: u32_(),
        sret: false,
        rt: false,
        locals,
        body: Some(value_block(Vec::new(), body)),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
    }
}

/// `n - 1`.
fn n_minus_1() -> Expr {
    bin(BinOp::Sub, Overflow::Checked, u32_local(0), int(IntKind::U32, 1))
}

/// The kinds of expression a recursive call is nested in, one level each,
/// the value staying 0: the most expensive kinds of the measurement of
/// [`crate::MAX_CALL_DEPTH`].
#[derive(Clone, Copy, Debug)]
enum Level {
    /// `0 + (x)`.
    Add,
    /// `[x][0]`.
    ArrayIndex,
    /// A primitive argument still on the recursive evaluator.
    Min,
    /// `(x, 0).0`.
    TupleField,
    /// `{ let k = A(x); match k { A(v) => v } }` (an enum `E { A(U32) }`).
    Match,
}

const LEVELS: [Level; 4] = [Level::Add, Level::ArrayIndex, Level::TupleField, Level::Match];

/// `f(n)`: the call `f(n - 1)` under `levels` levels of `level`; `f(n)` makes
/// `n` nested calls.
fn recursion_under(level: Level, levels: usize) -> Module {
    let mut deep = call(0, vec![n_minus_1()]);
    let mut extra = Vec::new();
    let enum_ty = ty(TyKind::Enum(TypeId(0)));
    for i in 0..levels {
        deep = match level {
            Level::Add => bin(BinOp::Add, Overflow::Checked, int(IntKind::U32, 0), deep),
            Level::Min => prim(Prim::IntMin(IntKind::U32), u32_(), vec![deep, int(IntKind::U32, 0)]),
            Level::ArrayIndex => {
                let arr = Expr::new(ty(TyKind::Array(u32_(), 1)), sp(), ExprKind::Array(vec![deep]));
                Expr::new(
                    u32_(),
                    sp(),
                    ExprKind::Index {
                        base: Box::new(arr),
                        index: Box::new(int(IntKind::U32, 0)),
                        bounds: Bounds::Checked,
                    },
                )
            }
            Level::TupleField => {
                let t = Expr::new(
                    ty(TyKind::Tuple(Box::new([u32_(), u32_()]))),
                    sp(),
                    ExprKind::Tuple(vec![deep, int(IntKind::U32, 0)]),
                );
                Expr::new(u32_(), sp(), ExprKind::Field { base: Box::new(t), index: 0 })
            }
            Level::Match => {
                let k = LocalId(1 + i as u32);
                extra.push(enum_ty);
                let v = Expr::new(enum_ty, sp(), ExprKind::Variant { ty: TypeId(0), tag: 0, fields: vec![deep] });
                let local = Expr::new(enum_ty, sp(), ExprKind::Local(k));
                let payload =
                    Expr::new(u32_(), sp(), ExprKind::Payload { base: Box::new(local.clone()), tag: 0, index: 0 });
                let switch = Expr::new(
                    u32_(),
                    sp(),
                    ExprKind::Switch {
                        scrutinee: Box::new(local),
                        arms: vec![(0, value_block(Vec::new(), payload))],
                        default: None,
                    },
                );
                let let_ = Stmt { kind: StmtKind::Let(k, v), span: sp() };
                Expr::new(u32_(), sp(), ExprKind::Block(value_block(vec![let_], switch)))
            }
        };
    }
    Module {
        tys: tys(),
        types: vec![TypeDef {
            name: "E".into(),
            kind: TypeDefKind::Enum { variants: vec![("A".into(), vec![u32_()])] },
        }],
        fns: vec![recursive_fn("f", int(IntKind::U32, 0), deep, extra)],
        ..Default::default()
    }
}

/// `f(n: U32) -> U32 { if n == 0 { 0 } else { 0 + (0 + .. (0 + f(n - 1))) } }`,
/// the call under `levels` additions.
fn recursion_under_additions(levels: usize) -> Module {
    recursion_under(Level::Add, levels)
}

/// The message of the internal error `f` stops with ([`onsa_diag::internal::bug`]).
fn internal_error_of<T: std::fmt::Debug>(f: impl FnOnce() -> T) -> String {
    let payload = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).expect_err("an internal error");
    match payload.downcast::<onsa_diag::internal::InternalBug>() {
        Ok(b) => b.message,
        Err(p) => std::panic::resume_unwind(p),
    }
}

fn limit_message() -> String {
    format!("the call depth reached its limit of {}", crate::MAX_CALL_DEPTH)
}

/// Spec §12.5 (S-222): the body of an entry is at depth 0, calls 1 to 128
/// run and the 129th is a panic of the program, whatever the depth asked
/// for; the depth goes back with each finished call.
#[test]
fn a_call_beyond_the_limit_is_a_panic() {
    on_stack(|| {
        let m = recursion_under_additions(0);
        let interp = Interp::new(&m);
        // f(n) makes n nested calls.
        assert_eq!(as_i128(interp.call(FnId(0), vec![Value::U32(crate::MAX_CALL_DEPTH)]).unwrap()), 0);
        for n in [crate::MAX_CALL_DEPTH + 1, crate::MAX_CALL_DEPTH + 2, 10_000_000] {
            let e = panic_of(interp.call(FnId(0), vec![Value::U32(n)]).unwrap_err());
            assert_eq!(e.message, limit_message(), "f({n})");
        }
        assert_eq!(as_i128(interp.call(FnId(0), vec![Value::U32(crate::MAX_CALL_DEPTH)]).unwrap()), 0);
    })
}

/// R-05, S-183: a recursive call under 256 levels of the most expensive
/// kinds of expression, 128 calls deep, fits the stack the safety net leaves
/// (with the `opt-level` of `Cargo.toml` in a debug build): the limit comes
/// first, in debug and in release.
#[test]
fn the_limit_comes_before_the_net_under_256_levels() {
    on_stack(|| {
        for level in LEVELS {
            let m = recursion_under(level, 256);
            let interp = Interp::new(&m);
            let r = interp.call(FnId(0), vec![Value::U32(crate::MAX_CALL_DEPTH)]);
            assert_eq!(r.map(as_i128), Ok(0), "{level:?}");
            let e = panic_of(interp.call(FnId(0), vec![Value::U32(10_000_000)]).unwrap_err());
            assert_eq!(e.message, limit_message(), "{level:?}");
        }
    })
}

/// The least stack above `STACK_RESERVE` with which `run` finishes without
/// reaching the safety net, to 4 K (a bisection with
/// [`onsa_diag::stack::with_stack_left`]).
fn stack_needed(run: &dyn Fn()) -> usize {
    let top = onsa_diag::stack::remaining().expect("a command thread") - (64 << 10);
    let fits = |left: usize| {
        onsa_diag::stack::with_stack_left(left, || std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).is_ok())
    };
    let (mut lo, mut hi) = (crate::STACK_RESERVE, top);
    assert!(fits(hi), "does not fit the whole stack");
    while hi - lo > 4 << 10 {
        let mid = lo + (hi - lo) / 2;
        if fits(mid) { hi = mid } else { lo = mid }
    }
    hi - crate::STACK_RESERVE
}

/// The numbers behind [`crate::MAX_CALL_DEPTH`] (printed with `--nocapture`):
/// the stack of one call, and of one level of each kind of expression around
/// it, from two depths and two nestings. The rule it holds: 128 calls under
/// 256 levels of any kind use at most half of what the net leaves.
#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_measure_the_stack_of_calls_and_levels() {
    on_stack(|| {
        let budget = onsa_diag::stack::STACK_SIZE - crate::STACK_RESERVE;
        for level in LEVELS {
            let need = |levels: usize, depth: u32| {
                let m = recursion_under(level, levels);
                stack_needed(&|| {
                    let interp = Interp::new(&m);
                    interp.call(FnId(0), vec![Value::U32(depth)]).unwrap();
                })
            };
            let per_call = (need(0, 64) - need(0, 32)) / 32;
            let per_level = ((need(32, 32) - need(16, 32)) / 32) / 16;
            let at_limit = need(256, crate::MAX_CALL_DEPTH);
            println!(
                "{level:?}: {per_call} B a call, {per_level} B a level; 128 calls under 256 levels: {at_limit} B of {budget}"
            );
            assert!(at_limit * 2 <= budget, "{level:?}: {at_limit} of {budget}");
        }
    })
}

/// R-05: a run that uses up the stack before the limit (here: a thread whose
/// stack is nearly used up, `with_stack_left`) reaches the safety net, and
/// stops with an internal error, not a signal.
#[test]
fn the_safety_net_stops_with_an_internal_error() {
    on_stack(|| {
        // Only the recursive evaluator uses the native stack per call.
        let m = recursion_under(Level::Min, 4);
        let interp = Interp::new(&m);
        let message = onsa_diag::stack::with_stack_left(crate::STACK_RESERVE + (16 << 10), || {
            internal_error_of(|| {
                interp.enter(sp(), || {
                    interp.run_body(FnId(0), vec![crate::place::ArgVal::Val(Value::U32(crate::MAX_CALL_DEPTH))])
                })
            })
        });
        assert!(message.contains("the limit does not fit the stack"), "{message}");
    })
}

/// §12.5: r(20) makes 2^21 - 1 calls at depth at most 21, without a loop.
#[test]
fn calls_alone_exceed_the_initializer_step_limit() {
    on_stack(|| {
        let next = call(0, vec![n_minus_1()]);
        let sum = bin(BinOp::Add, Overflow::Checked, next.clone(), next);
        let r = recursive_fn("r", int(IntKind::U32, 1), sum, vec![]);
        let init = call(0, vec![int(IntKind::U32, 20)]);
        let k = ConstDef::new("K".into(), u32_(), sp(), DefId(0), ConstInit::Expr(init));
        let m = Module { tys: tys(), fns: vec![r], consts: vec![k], ..Default::default() };
        let p = panic_of(Interp::new(&m).const_value(ConstId(0)).unwrap_err());
        assert!(p.message.contains("step limit"), "{p:?}");
    })
}

/// `n` constants `C0 = 1`, `C(i) = C(i - 1) + 1`: a chain of `const`s that
/// read `const`s (not calls, S-222).
fn const_chain(n: u32) -> Module {
    let mut consts =
        vec![ConstDef::new("C0".into(), u32_(), sp(), onsa_core::DefId(0), ConstInit::Expr(int(IntKind::U32, 1)))];
    for i in 1..n {
        consts.push(ConstDef::new(
            format!("C{i}"),
            u32_(),
            sp(),
            DefId(i),
            ConstInit::Expr(bin(BinOp::Add, Overflow::Checked, read_const(i - 1), int(IntKind::U32, 1))),
        ));
    }
    Module { tys: tys(), consts, ..Default::default() }
}

/// A read before the dependency has been evaluated is an order error.
/// After the unwind the same interpreter can evaluate in order (P-1).
#[test]
fn reading_a_const_out_of_order_is_an_internal_error() {
    on_stack(|| {
        let m = const_chain(2);
        let interp = Interp::new(&m);
        let message = internal_error_of(|| interp.const_value(ConstId(1)));
        assert!(message.contains("evaluation order"), "{message}");
        assert_eq!(interp.const_value(ConstId(0)).map(as_i128), Ok(1));
        assert_eq!(interp.const_value(ConstId(1)).map(as_i128), Ok(2));
    })
}

/// P-1: unwinding while loading a malformed literal outside evaluation
/// must leave the next literal readable by the same interpreter.
#[test]
fn a_literal_read_after_an_internal_error_stays_outside_evaluation() {
    on_stack(|| {
        let mut m = const_chain(2);
        m.consts[1] = ConstDef::new(
            "C1".into(),
            u32_(),
            sp(),
            DefId(1),
            ConstInit::Expr(Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Int(2)))),
        );
        let interp = Interp::new(&m);
        let message = internal_error_of(|| interp.const_val(ConstId(1), sp()));
        assert!(message.contains("integer literal type"), "{message}");
        assert!(matches!(interp.const_val(ConstId(0), sp()), Ok(Value::U32(1))));
    })
}

/// S-222: even on a nearly used up stack a long chain uses no nested
/// entries and is not counted as calls.
#[test]
fn a_chain_of_consts_is_not_counted() {
    on_stack(|| {
        let m = const_chain(1000);
        let interp = Interp::new(&m);
        onsa_diag::stack::with_stack_left(crate::STACK_RESERVE + (16 << 10), || {
            for id in ItemGraph::of(&m).const_order() {
                assert_eq!(interp.const_value(id).map(as_i128), Ok(i128::from(id.0) + 1));
            }
        });
    })
}

/// `f` of [`recursion_under_additions`]`(0)`, `const D<i> = f(<d>)` for each
/// of `ds` (`f(d)` is call 1 of the initializer and makes `d` more), and `g(n) = if n == 0 { D0 } else { g(n - 1) }`, which reads the
/// first `const` `n` calls deep.
fn consts_of_recursion(ds: &[u32]) -> Module {
    let mut m = recursion_under_additions(0);
    m.consts = ds
        .iter()
        .enumerate()
        .map(|(i, d)| {
            ConstDef::new(
                format!("D{i}"),
                u32_(),
                sp(),
                DefId(i as u32),
                ConstInit::Expr(call(0, vec![int(IntKind::U32, *d as i128)])),
            )
        })
        .collect();
    m.fns.push(recursive_fn("g", read_const(0), call(1, vec![n_minus_1()]), Vec::new()));
    m
}

/// Spec §12.5 (S-222, W2-04/b 1 and 2): the initializer of a `const` is an
/// evaluation of its own, from depth 0, wherever it is read first: deep in a
/// call, at the top of a test, or from outside (a build).
#[test]
fn a_const_counts_from_zero_wherever_it_is_read() {
    on_stack(|| {
        let m = consts_of_recursion(&[crate::MAX_CALL_DEPTH - 1, crate::MAX_CALL_DEPTH]);
        // A read 100 calls deep after the initializer ran at depth zero.
        let interp = Interp::new(&m);
        interp.const_value(ConstId(0)).unwrap();
        assert_eq!(interp.call(FnId(1), vec![Value::U32(100)]).map(as_i128), Ok(0));
        // Read first from outside, as a build does.
        let interp = Interp::new(&m);
        assert_eq!(interp.const_value(ConstId(0)).map(as_i128), Ok(0));
        // One more call: a panic, then a silent failed read.
        assert_eq!(panic_of(interp.const_value(ConstId(1)).unwrap_err()).message, limit_message());
        assert!(matches!(interp.const_value(ConstId(1)), Err(Failure::Upstream(_))));
    })
}

/// P-1: an internal error that unwinds through an evaluation leaves the
/// interpreter as it was: the depth comes back, and the `const` being
/// evaluated is not left "in progress" (a tool, the vectors' runner, goes on
/// with the same interpreter).
#[test]
fn an_internal_error_leaves_the_interpreter_as_it_was() {
    on_stack(|| {
        let mut m = consts_of_recursion(&[crate::MAX_CALL_DEPTH - 1]);
        // Run the initializer on the recursive evaluator to exercise the safety net.
        m.fns[0] = recursion_under(Level::Min, 64).fns.remove(0);
        let interp = Interp::new(&m);
        // Stop in the initializer, then retry on the full stack.
        let message = onsa_diag::stack::with_stack_left(crate::STACK_RESERVE + (512 << 10), || {
            let Some(ConstInit::Expr(e)) = m.const_(ConstId(0)).init() else { unreachable!() };
            internal_error_of(|| {
                interp.enter(sp(), || {
                    interp.steps.set(Some(1 << 20));
                    interp.eval(&mut crate::place::Frame::new(vec![]), e)
                })
            })
        });
        assert!(message.contains("the limit does not fit the stack"), "{message}");
        assert_eq!(interp.const_value(ConstId(0)).map(as_i128), Ok(0));
        assert_eq!(interp.call(FnId(0), vec![Value::U32(crate::MAX_CALL_DEPTH)]).map(as_i128), Ok(0));
        let e = panic_of(interp.call(FnId(0), vec![Value::U32(crate::MAX_CALL_DEPTH + 1)]).unwrap_err());
        assert_eq!(e.message, limit_message());
    })
}

/// R-05: the interpreter runs only on the stack of a command; on any other
/// thread an entry stops with an internal error at once.
#[test]
fn an_entry_off_the_stack_of_a_command_is_an_internal_error() {
    let message = internal_error_of(|| eval(int(IntKind::I32, 1)));
    assert!(message.contains("without the stack of a command"), "{message}");
}

// ------------------------------------------------- W2-03: the numeric edges

fn f64_(x: f64) -> Expr {
    Expr::new(Types::float(FloatKind::F64), sp(), ExprKind::Lit(Lit::F64(x)))
}

/// R-04: the products of two `U64`s whose exact value is beyond `i128`
/// (above 2^127): `*` panics, `*%` wraps modulo 2^64, `*|` saturates, and
/// `checked_mul` gives `None`; the host's arithmetic never overflows.
#[test]
fn u64_products_beyond_i128() {
    on_stack(|| {
        let max = u64::MAX as i128;
        let u = |n: i128| int(IntKind::U64, n);
        let wrap = |a: i128, b: i128| as_i128(eval(bin(BinOp::Mul, Overflow::Wrap, u(a), u(b))).unwrap());
        let sat = |a: i128, b: i128| as_i128(eval(bin(BinOp::Mul, Overflow::Sat, u(a), u(b))).unwrap());
        // (2^64 - 1)^2 = 2^128 - 2^65 + 1 = 1 modulo 2^64.
        assert_eq!(wrap(max, max), 1);
        assert_eq!(sat(max, max), max);
        // 2^63 * 2^63 = 2^126 fits i128; modulo 2^64 it is 0.
        assert_eq!(wrap(1 << 63, 1 << 63), 0);
        // (2^64 - 1) * 2 = 2^65 - 2, modulo 2^64: 2^64 - 2.
        assert_eq!(wrap(max, 2), max - 1);
        assert_eq!(sat(max, 2), max);
        // The exact product 2^64 - 1 = (2^32 - 1)(2^32 + 1) fits.
        let fits = eval(bin(BinOp::Mul, Overflow::Checked, u(4_294_967_295), u(4_294_967_297))).unwrap();
        assert_eq!(as_i128(fits), max);
        let e = eval(bin(BinOp::Mul, Overflow::Checked, u(max), u(max))).unwrap_err();
        assert!(e.message.contains("overflow"), "{}", e.message);
        let checked = |a: i128, b: i128| {
            let mul = Prim::Parts(onsa_core::prim::CheckedOp::Mul, IntKind::U64);
            parts_of(eval(prim(mul, parts_ty(IntKind::U64), vec![u(a), u(b)])).unwrap())
        };
        assert_eq!(checked(max, max), (false, 0));
        assert_eq!(checked(4_294_967_295, 4_294_967_297), (true, max));
        // I64: the most negative product, I64.MIN * I64.MIN = 2^126, saturates to MAX and wraps to 0.
        let i = |n: i128| int(IntKind::I64, n);
        let min = i64::MIN as i128;
        assert_eq!(as_i128(eval(bin(BinOp::Mul, Overflow::Sat, i(min), i(min))).unwrap()), i64::MAX as i128);
        assert_eq!(as_i128(eval(bin(BinOp::Mul, Overflow::Sat, i(min), i(2))).unwrap()), min);
        assert_eq!(as_i128(eval(bin(BinOp::Mul, Overflow::Wrap, i(min), i(min))).unwrap()), 0);
    })
}

/// R-19, spec §3.4: `MIN % -1` and `MIN.rem_euclid(-1)` are 0 at every
/// signed width; `MIN / -1` and `MIN.div_euclid(-1)` panic.
#[test]
fn min_rem_minus_one_is_zero() {
    on_stack(|| {
        for k in [IntKind::I8, IntKind::I16, IntKind::I32, IntKind::I64] {
            let (min, _) = k.range();
            let rem = eval(bin(BinOp::Rem, Overflow::Checked, int(k, min), int(k, -1))).unwrap();
            assert_eq!(as_i128(rem), 0, "{k:?}");
            let e = eval(bin(BinOp::Div, Overflow::Checked, int(k, min), int(k, -1))).unwrap_err();
            assert!(e.message.contains("overflow") && e.message.contains('/'), "{}", e.message);
            let re = eval(prim(Prim::RemEuclid(k), Types::int(k), vec![int(k, min), int(k, -1)])).unwrap();
            assert_eq!(as_i128(re), 0, "{k:?}");
            assert!(eval(prim(Prim::DivEuclid(k), Types::int(k), vec![int(k, min), int(k, -1)])).is_err());
            let e = eval(bin(BinOp::Rem, Overflow::Checked, int(k, min), int(k, 0))).unwrap_err();
            assert!(e.message.contains("division by zero"), "{}", e.message);
        }
    })
}

/// R-19, spec §3.3: the 64-bit `trunc_from` panic at 2^63 (`I64`) and 2^64
/// (`U64`), from `F32` and `F64`, and `_sat` gives the bound; the values
/// just below fit.
#[test]
fn trunc_to_64_bits_at_the_powers_of_two() {
    on_stack(|| {
        let t = |from: FloatKind, x: f64, to: IntKind, sat: bool| {
            let arg = match from {
                FloatKind::F32 => f32_(x as f32),
                FloatKind::F64 => f64_(x),
            };
            eval(prim(Prim::TruncToInt { from, to, sat }, Types::int(to), vec![arg]))
        };
        let p63 = 9_223_372_036_854_775_808.0;
        let p64 = 18_446_744_073_709_551_616.0;
        for from in [FloatKind::F32, FloatKind::F64] {
            assert!(t(from, p63, IntKind::I64, false).is_err(), "{from:?}");
            assert!(t(from, p64, IntKind::U64, false).is_err(), "{from:?}");
            assert_eq!(as_i128(t(from, p63, IntKind::I64, true).unwrap()), i64::MAX as i128);
            assert_eq!(as_i128(t(from, p64, IntKind::U64, true).unwrap()), u64::MAX as i128);
            assert_eq!(as_i128(t(from, -p63, IntKind::I64, false).unwrap()), i64::MIN as i128);
            assert_eq!(as_i128(t(from, p63, IntKind::U64, false).unwrap()), 1 << 63);
            assert!(t(from, -1.0, IntKind::U64, false).is_err());
            assert_eq!(as_i128(t(from, -0.9, IntKind::U64, false).unwrap()), 0);
        }
        // The largest F64 below 2^63 and below 2^64.
        assert_eq!(
            as_i128(t(FloatKind::F64, 9_223_372_036_854_774_784.0, IntKind::I64, false).unwrap()),
            9_223_372_036_854_774_784
        );
        assert_eq!(
            as_i128(t(FloatKind::F64, 18_446_744_073_709_549_568.0, IntKind::U64, false).unwrap()),
            18_446_744_073_709_549_568
        );
        // I32 keeps its bounds.
        assert!(t(FloatKind::F64, 2_147_483_648.0, IntKind::I32, false).is_err());
        assert_eq!(as_i128(t(FloatKind::F64, 2_147_483_647.9, IntKind::I32, false).unwrap()), i32::MAX as i128);
    })
}

/// S-106, spec §3.4: `to_bits()` of every NaN is the positive quiet NaN.
#[test]
fn to_bits_of_a_nan_is_the_positive_quiet_nan() {
    on_stack(|| {
        let b32 = |x: f32| {
            as_i128(eval(prim(Prim::ToBits(FloatKind::F32), Types::int(IntKind::U32), vec![f32_(x)])).unwrap())
        };
        let b64 = |x: f64| {
            as_i128(eval(prim(Prim::ToBits(FloatKind::F64), Types::int(IntKind::U64), vec![f64_(x)])).unwrap())
        };
        for x in [f32::NAN, -f32::NAN, f32::from_bits(0x7F80_0001), f32::from_bits(0xFFC0_1234)] {
            assert_eq!(b32(x), 0x7FC0_0000, "{:#x}", x.to_bits());
        }
        for x in [f64::NAN, -f64::NAN, f64::from_bits(0x7FF0_0000_0000_0001), f64::from_bits(0xFFF8_0000_0000_0042)] {
            assert_eq!(b64(x), 0x7FF8_0000_0000_0000, "{:#x}", x.to_bits());
        }
        assert_eq!(b32(-0.0), 0x8000_0000);
        assert_eq!(b64(f64::INFINITY), 0x7FF0_0000_0000_0000);
    })
}

// ------------------------------------- W2-03: R-92 (1), R-137, S-224

/// R-92 (1), R-137: a value of the wrong type where Core's types promise
/// another is an internal error, never read as 0 and never a panic of the
/// program.
#[test]
fn values_of_the_wrong_type_are_internal_errors() {
    on_stack(|| {
        let i32_ = |n| int(IntKind::I32, n);
        let i64_ = |n| int(IntKind::I64, n);
        let int_ = |k: &str, found: &str| format!("an integer of `{k}` expected, found {found}");
        let i64_found = "an integer of `I64`";
        // An `I64` value under an expression whose type says `I32`.
        let lying = || {
            Expr::new(
                Types::int(IntKind::I32),
                sp(),
                ExprKind::Binary {
                    op: BinOp::Add,
                    overflow: Overflow::Checked,
                    lhs: Box::new(i64_(1)),
                    rhs: Box::new(i64_(2)),
                },
            )
        };
        let block = |e: Expr| Block { stmts: Vec::new(), value: Some(Box::new(e)) };
        // (what, the check that stops it, the expression)
        let cases: Vec<(&str, String, Expr)> = vec![
            ("two integer types", int_("I32", i64_found), bin(BinOp::Add, Overflow::Checked, i32_(1), i64_(1))),
            (
                "a shift by an I32",
                int_("U32", "an integer of `I32`"),
                bin(BinOp::Shl, Overflow::Checked, i32_(1), i32_(1)),
            ),
            ("an integer and a float", int_("I32", "an `F32`"), bin(BinOp::Mul, Overflow::Checked, i32_(1), f32_(1.0))),
            (
                "a negation of a Bool",
                "an integer expected, found a `Bool`".into(),
                Expr::new(
                    Types::BOOL,
                    sp(),
                    ExprKind::Unary(UnOp::Neg, Box::new(Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true))))),
                ),
            ),
            (
                "a comparison of two integer types",
                int_("I32", i64_found),
                Expr::new(
                    Types::BOOL,
                    sp(),
                    ExprKind::Cmp { op: CmpOp::Lt, lhs: Box::new(i32_(1)), rhs: Box::new(i64_(2)) },
                ),
            ),
            (
                "a comparison of two float types",
                "an integer expected, found an `F32`".into(),
                Expr::new(
                    Types::BOOL,
                    sp(),
                    ExprKind::Cmp { op: CmpOp::Lt, lhs: Box::new(f32_(1.0)), rhs: Box::new(f64_(2.0)) },
                ),
            ),
            (
                "a cast of a value of another type than the operand's",
                int_("I32", i64_found),
                Expr::new(Types::float(FloatKind::F64), sp(), ExprKind::Cast(Box::new(lying()))),
            ),
            (
                "a cast that narrows",
                "loses information".into(),
                Expr::new(Types::int(IntKind::I8), sp(), ExprKind::Cast(Box::new(i32_(300)))),
            ),
            (
                "a condition that is not a Bool",
                "a `Bool` expected, found an integer of `I32`".into(),
                Expr::new(
                    Types::int(IntKind::I32),
                    sp(),
                    ExprKind::IfExpr { cond: Box::new(i32_(1)), then: block(i32_(1)), else_: block(i32_(2)) },
                ),
            ),
            (
                "abs of a float",
                int_("I32", "an `F32`"),
                prim(Prim::IntAbs(IntKind::I32), Types::int(IntKind::I32), vec![f32_(1.0)]),
            ),
            (
                "min of another width",
                int_("I32", i64_found),
                prim(Prim::IntMin(IntKind::I32), Types::int(IntKind::I32), vec![i32_(1), i64_(2)]),
            ),
            (
                "narrow from another width",
                int_("I64", "an integer of `I32`"),
                prim(Prim::NarrowParts { from: IntKind::I64, to: IntKind::I8 }, parts_ty(IntKind::I8), vec![i32_(1)]),
            ),
            (
                "is_nan of an integer",
                "an `F32` expected, found an integer of `I32`".into(),
                prim(Prim::IsNan(FloatKind::F32), Types::BOOL, vec![i32_(1)]),
            ),
            (
                "is_nan of the other float",
                "an `F32` expected, found an `F64`".into(),
                prim(Prim::IsNan(FloatKind::F32), Types::BOOL, vec![f64_(1.0)]),
            ),
            (
                "to_bits of the other float",
                "an `F64` expected, found an `F32`".into(),
                prim(Prim::ToBits(FloatKind::F64), Types::int(IntKind::U64), vec![f32_(1.0)]),
            ),
            (
                "trunc of the other float",
                "an `F64` expected, found an `F32`".into(),
                prim(
                    Prim::TruncToInt { from: FloatKind::F64, to: IntKind::I32, sat: false },
                    Types::int(IntKind::I32),
                    vec![f32_(1.0)],
                ),
            ),
            (
                "the second operand of pow",
                "an `F32` expected, found an `F64`".into(),
                prim(Prim::Math(MathFn::Pow, FloatKind::F32), Types::float(FloatKind::F32), vec![f32_(1.0), f64_(1.0)]),
            ),
            (
                "pow with one operand",
                "given 1 operands, not 2".into(),
                prim(Prim::Math(MathFn::Pow, FloatKind::F32), Types::float(FloatKind::F32), vec![f32_(1.0)]),
            ),
            (
                "assert_near of F32s",
                "an `F64` expected, found an `F32`".into(),
                prim(Prim::AssertNear, Types::UNIT, vec![f32_(1.0), f32_(5.0), f32_(0.0)]),
            ),
            (
                "an index of I32",
                int_("U32", "an integer of `I32`"),
                Expr::new(
                    Types::int(IntKind::I32),
                    sp(),
                    ExprKind::Index {
                        base: Box::new(Expr::new(
                            ty(TyKind::Array(Types::int(IntKind::I32), 1)),
                            sp(),
                            ExprKind::Array(vec![i32_(7)]),
                        )),
                        index: Box::new(i32_(0)),
                        bounds: Bounds::Checked,
                    },
                ),
            ),
        ];
        for (what, expected, e) in cases {
            let message = internal_error_of(|| eval(e));
            assert!(message.contains(&expected), "{what}: {message}");
        }
        // The two bounds of a `for` of two integer types.
        let for_ = Stmt {
            kind: StmtKind::for_excluded(LocalId(0), i32_(0), i64_(3), Block { stmts: Vec::new(), value: None }),
            span: sp(),
        };
        let m = Module {
            tys: tys(),
            fns: vec![FnDef {
                env: 0,
                wrapper: false,
                name: "f".into(),
                params: Vec::new(),
                ret: Types::UNIT,
                sret: false,
                rt: false,
                locals: vec![Local::value("i", Types::int(IntKind::I32))],
                body: Some(Block { stmts: vec![for_], value: None }),
                span: sp(),
                fp_relaxed: false,
                test: None,
                decl: None,
                hoisted: Vec::new(),
                ret_local: None,
            }],
            ..Default::default()
        };
        let interp = Interp::new(&m);
        let message = internal_error_of(|| interp.call(FnId(0), Vec::new()));
        assert!(message.contains(&int_("I32", i64_found)), "for: {message}");
    })
}

/// R-137: an internal failure no longer reaches the program as a panic whose
/// message starts with `internal:`.
#[test]
fn an_internal_failure_is_not_a_panic() {
    on_stack(|| {
        // A local read before it is written.
        let read = Expr::new(Types::int(IntKind::I32), sp(), ExprKind::Local(LocalId(0)));
        let m = Module {
            tys: tys(),
            fns: vec![FnDef {
                env: 0,
                wrapper: false,
                name: "f".into(),
                params: Vec::new(),
                ret: Types::int(IntKind::I32),
                sret: false,
                rt: false,
                locals: vec![Local::value("x", Types::int(IntKind::I32))],
                body: Some(Block { stmts: Vec::new(), value: Some(Box::new(read)) }),
                span: sp(),
                fp_relaxed: false,
                test: None,
                decl: None,
                hoisted: Vec::new(),
                ret_local: None,
            }],
            ..Default::default()
        };
        let interp = Interp::new(&m);
        let message = internal_error_of(|| interp.call(FnId(0), Vec::new()));
        assert!(message.contains("before initialization") && !message.starts_with("internal:"), "{message}");
    })
}

/// `[7][1]` with `bounds`, of the array literal or of the local `a` it is
/// bound to first.
fn index_out_of_range(bounds: Bounds, of_local: bool) -> Module {
    let i32t = Types::int(IntKind::I32);
    let arr_ty = ty(TyKind::Array(i32t, 1));
    let arr = Expr::new(arr_ty, sp(), ExprKind::Array(vec![int(IntKind::I32, 7)]));
    let (stmts, base) = match of_local {
        false => (Vec::new(), arr),
        true => {
            let let_ = Stmt { kind: StmtKind::Let(LocalId(0), arr), span: sp() };
            (vec![let_], Expr::new(arr_ty, sp(), ExprKind::Local(LocalId(0))))
        }
    };
    let index = Box::new(int(IntKind::U32, 1));
    let read = Expr::new(i32t, sp(), ExprKind::Index { base: Box::new(base), index, bounds });
    Module {
        tys: tys(),
        fns: vec![FnDef {
            env: 0,
            wrapper: false,
            name: "f".into(),
            params: Vec::new(),
            ret: i32t,
            sret: false,
            rt: false,
            locals: vec![Local::value("a", arr_ty)],
            body: Some(Block { stmts, value: Some(Box::new(read)) }),
            span: sp(),
            fp_relaxed: false,
            test: None,
            decl: None,
            hoisted: Vec::new(),
            ret_local: None,
        }],
        ..Default::default()
    }
}

/// S-196: an index out of range is a panic of the program (§18.1), but one
/// known in range (the sample loop of `process`) is an internal error: the
/// length check before the loop let it through.
#[test]
fn an_index_known_in_range_out_of_range_is_an_internal_error() {
    on_stack(|| {
        for of_local in [false, true] {
            let m = index_out_of_range(Bounds::Checked, of_local);
            let p = Interp::new(&m).call(FnId(0), Vec::new()).map_err(panic_of).expect_err("a panic");
            assert!(p.message.contains("index 1 out of range"), "{of_local}: {}", p.message);
            let m = index_out_of_range(Bounds::Known, of_local);
            let message = internal_error_of(|| Interp::new(&m).call(FnId(0), Vec::new()));
            assert!(message.contains("index 1 out of range") && message.contains("known in range"), "{message}");
        }
    })
}

/// W8-03: a node `effects::own` classifies `Pure` that panics is an internal
/// error, not a panic of the program. Of a literal out of the range of its
/// type (which the verifier refuses), `own` sees a divisor other than 0, the
/// interpreter reads 0; a shift of an amount below the width likewise. The
/// same division by a literal 0 is `Panics`, and a panic.
#[test]
fn a_panic_of_a_node_classified_pure_is_an_internal_error() {
    on_stack(|| {
        let i32_ = |n| int(IntKind::I32, n);
        for op in [BinOp::Div, BinOp::Rem] {
            let pure = bin(op, Overflow::Checked, i32_(7), i32_(1 << 32));
            let message = internal_error_of(|| eval(pure));
            assert!(message.contains("division by zero") && message.contains("classified pure"), "{message}");
            assert!(eval(bin(op, Overflow::Checked, i32_(7), i32_(0))).is_err_and(|p| p.message.contains("division")));
        }
        let shift = bin(BinOp::Shl, Overflow::Checked, i32_(1), int(IntKind::U32, (1 << 32) + 40));
        assert!(eval(shift).is_err(), "an amount the table sees as not below the width panics");
    })
}

/// A call of a function without a body is an internal error (lowering never
/// makes one).
#[test]
fn a_call_of_a_function_without_a_body_is_an_internal_error() {
    on_stack(|| {
        let m = Module {
            tys: tys(),
            fns: vec![FnDef {
                env: 0,
                wrapper: false,
                name: "t".into(),
                params: Vec::new(),
                ret: Types::UNIT,
                sret: false,
                rt: false,
                locals: Vec::new(),
                body: None,
                span: sp(),
                fp_relaxed: false,
                test: None,
                decl: None,
                hoisted: Vec::new(),
                ret_local: None,
            }],
            ..Default::default()
        };
        let interp = Interp::new(&m);
        let message = internal_error_of(|| interp.call(FnId(0), Vec::new()));
        assert!(message.contains("no body"), "{message}");
    })
}

/// S-224, S-242: a `std` function the interpreter does not run is found
/// before the run ([`crate::unsupported`]) where the entries of the run reach
/// it (spec §15.2). Initializers are checked separately (§6.6). A run
/// that reaches it stops with [`Failure::Unsupported`], not a panic.
/// [`crate::prim::supports`] decides both.
#[test]
fn an_unimplemented_std_function_is_unsupported() {
    on_stack(|| {
        let gen_ =
            || prim(Prim::Pending(onsa_core::prim::PendingPrim::GenF32), Types::UNIT, vec![f32_(0.0), f32_(1.0)]);
        let near = prim(Prim::AssertNear, Types::UNIT, vec![f64_(1.0), f64_(1.0), f64_(0.0)]);
        let read_g = Expr::new(Types::UNIT, sp(), ExprKind::Const(ConstId(0)));
        let call =
            |f: u32| Expr::new(Types::UNIT, sp(), ExprKind::Call { callee: Callee::Fn(FnId(f)), args: Vec::new() });
        let fn_ = |name: &str, value: Expr| FnDef {
            env: 0,
            wrapper: false,
            name: name.into(),
            params: Vec::new(),
            ret: Types::UNIT,
            sret: false,
            rt: false,
            locals: Vec::new(),
            body: Some(Block { stmts: Vec::new(), value: Some(Box::new(value)) }),
            span: sp(),
            fp_relaxed: false,
            test: None,
            decl: None,
            hoisted: Vec::new(),
            ret_local: None,
        };
        let mut m = Module {
            tys: tys(),
            fns: vec![
                fn_("f", gen_()),
                fn_("g", near),
                // Reads `G`, whose initializer uses the generator.
                fn_("h", read_g),
                // Calls `h`.
                fn_("k", call(2)),
            ],
            consts: vec![ConstDef::new("G".into(), Types::UNIT, sp(), onsa_core::DefId(0), ConstInit::Expr(gen_()))],
            ..Default::default()
        };
        m.graph = ItemGraph::of(&m);
        let found = |roots: &[u32]| {
            let roots: Vec<FnId> = roots.iter().map(|&f| FnId(f)).collect();
            crate::unsupported(&m, &roots)
        };
        // No root, or a root that reaches only what the interpreter runs.
        assert!(found(&[]).is_empty());
        assert!(found(&[1]).is_empty(), "{:?}", found(&[1]));
        // A read of G is not a use of its initializer in the test.
        assert!(found(&[2, 3]).is_empty());
        let (uses, blocked) = m.graph.unsupported_in(EvalRoots::Consts, crate::prim::supports);
        assert_eq!(uses.len(), 1);
        assert_eq!(blocked, [ConstId(0)]);
        let all = found(&[0, 1, 2, 3]);
        assert_eq!(all.len(), 1, "{all:?}");
        assert!(all.iter().all(|u| u.std_fn == "std.test.gen.f32"));
        let d = all[0].diagnostic();
        assert_eq!(d.code, onsa_diag::Code::E0200);
        assert!(d.message.contains("std.test.gen.f32"), "{}", d.message);
        let interp = Interp::new(&m);
        assert!(
            matches!(interp.call(FnId(0), Vec::new()), Err(Failure::Unsupported(u)) if u.std_fn == "std.test.gen.f32")
        );
        assert!(matches!(interp.const_value(ConstId(0)), Err(Failure::Unsupported(_))));
        assert!(matches!(interp.call(FnId(3), Vec::new()), Err(Failure::Upstream(_))));
        assert!(interp.call(FnId(1), Vec::new()).is_ok());
    })
}

// ------------------------------------------------- W2-10: `onsa test`'s failures

/// Spec §6.3: the `Show` string of a float, which the panic messages use
/// (`spec/tools.md` §4): the shortest decimal that reads back, with a
/// point, in the exponent form at `1.0e21` and above and below `1.0e-7`.
#[test]
fn show_of_floats_is_the_form_of_spec_6_3() {
    let f64s: &[(f64, &str)] = &[
        (0.0, "0.0"),
        (-0.0, "-0.0"),
        (1.0, "1.0"),
        (-2.5, "-2.5"),
        (0.1, "0.1"),
        (0.1 + 0.2, "0.30000000000000004"),
        (123.456, "123.456"),
        (1.0e20, "100000000000000000000.0"),
        (1.0e21, "1.0e21"),
        (1.5e21, "1.5e21"),
        (1.0e308, "1.0e308"),
        (-1.7e308, "-1.7e308"),
        (f64::MAX, "1.7976931348623157e308"),
        (1.0e-7, "0.0000001"),
        (1.5e-8, "1.5e-8"),
        (5e-324, "5.0e-324"),
        (f64::NAN, "NaN"),
        (f64::INFINITY, "inf"),
        (f64::NEG_INFINITY, "-inf"),
    ];
    for &(x, want) in f64s {
        assert_eq!(crate::show(&Value::F64(x)), want, "{x:?}");
    }
    let f32s: &[(f32, &str)] = &[
        (0.1, "0.1"),
        (16777216.0, "16777216.0"),
        (3.4028235e38, "3.4028235e38"),
        (1.0e-7, "0.0000001"),
        (-0.0, "-0.0"),
    ];
    for &(x, want) in f32s {
        assert_eq!(crate::show(&Value::F32(x)), want, "{x:?}");
    }
}

/// Spec §11.8 (S-241): `assert_near(a, b, tol)` passes when `a == b || abs(a -
/// b) <= tol`; a `tol` not finite and at least 0 fails before the comparison;
/// the messages are those of `std/dsp/test.onsa`, with the numbers in `Show`.
#[test]
fn assert_near_follows_spec_11_8() {
    on_stack(|| {
        let near =
            |a: f64, b: f64, tol: f64| eval(prim(Prim::AssertNear, Types::UNIT, vec![f64_(a), f64_(b), f64_(tol)]));
        let inf = f64::INFINITY;
        for (a, b, tol) in [(1.0, 1.0, 0.0), (inf, inf, 0.0), (0.0, -0.0, -0.0), (1.0, 1.25, 0.5), (1.0, 2.0, f64::MAX)]
        {
            assert!(near(a, b, tol).is_ok(), "({a}, {b}, {tol})");
        }
        let failed = |a: f64, b: f64, tol: f64| near(a, b, tol).expect_err("a failure").message;
        assert_eq!(
            failed(1.0e308, -1.0e308, 1.0),
            "assert_near failed: 1.0e308 and -1.0e308 differ by inf, more than 1.0"
        );
        assert_eq!(failed(1.0, 1.5, 0.25), "assert_near failed: 1.0 and 1.5 differ by 0.5, more than 0.25");
        assert_eq!(failed(f64::NAN, f64::NAN, 1.0), "assert_near failed: NaN and NaN differ by NaN, more than 1.0");
        for (tol, shown) in [(-1.0, "-1.0"), (inf, "inf"), (-inf, "-inf"), (f64::NAN, "NaN")] {
            assert_eq!(
                failed(1.0, 1.0, tol),
                format!("assert_near: the tolerance {shown} is not a finite number at least 0"),
                "{tol}"
            );
        }
        // Both failures are those of an assertion (X9-36).
        let origin = |a: f64, b: f64, tol: f64| near(a, b, tol).expect_err("a failure").origin;
        assert_eq!(origin(1.0, 2.0, 0.5), PanicOrigin::Assert);
        assert_eq!(origin(1.0, 1.0, -1.0), PanicOrigin::Assert);
    })
}

/// X9-36: a panic of Core keeps its origin; a check of the interpreter is a
/// panic.
#[test]
fn a_panic_carries_its_origin() {
    on_stack(|| {
        for origin in [PanicOrigin::Assert, PanicOrigin::Panic] {
            let mut m = Module { tys: tys(), messages: vec!["boom".into()], ..Default::default() };
            m.fns.push(FnDef {
                env: 0,
                wrapper: false,
                name: "f".into(),
                params: Vec::new(),
                ret: Types::UNIT,
                sret: false,
                rt: false,
                locals: Vec::new(),
                body: Some(Block {
                    stmts: Vec::new(),
                    value: Some(Box::new(Expr::new(
                        Types::UNIT,
                        sp(),
                        ExprKind::Panic { msg: MsgId(0), origin, shown: Vec::new() },
                    ))),
                }),
                span: sp(),
                fp_relaxed: false,
                test: None,
                decl: None,
                hoisted: Vec::new(),
                ret_local: None,
            });
            let p = panic_of(Interp::new(&m).call(FnId(0), Vec::new()).unwrap_err());
            assert_eq!((p.message.as_str(), p.origin), ("boom", origin));
        }
        let overflow = bin(BinOp::Add, Overflow::Checked, int(IntKind::I32, i32::MAX as i128), int(IntKind::I32, 1));
        assert_eq!(eval(overflow).unwrap_err().origin, PanicOrigin::Panic);
    })
}

/// Spec §18.1 (S-233): a panic keeps the calls it went out of, innermost
/// first, up to the entry; a call beyond the limit has the 128 calls under it.
#[test]
fn a_panic_lists_the_calls_it_went_out_of() {
    on_stack(|| {
        let m = recursion_under_additions(0);
        let interp = Interp::new(&m);
        let e = panic_of(interp.call(FnId(0), vec![Value::U32(10_000)]).unwrap_err());
        assert_eq!(e.calls.len(), crate::MAX_CALL_DEPTH as usize);
        assert!(e.calls.iter().all(|c| c.callee == Some(FnId(0))), "{:?}", e.calls);
        // A panic in the entry itself went out of no call.
        let e =
            eval(prim(Prim::AssertNear, Types::UNIT, vec![f64_(1.0), f64_(2.0), f64_(0.0)])).expect_err("a failure");
        assert!(e.calls.is_empty(), "{:?}", e.calls);
    })
}

/// The zero value of an enum is its first variant with a zeroed payload, of
/// a `Span` an empty view over no element; a tuple shows in parentheses
/// (§6.3).
#[test]
fn the_zero_of_an_enum_and_a_span_and_the_show_of_a_tuple() {
    use crate::value::{show, show_as, zero};
    let mut m = Module::default();
    let variants = vec![("A".into(), vec![Types::U32, Types::BOOL]), ("B".into(), vec![Types::float(FloatKind::F32)])];
    m.types.push(TypeDef { name: "E".into(), kind: TypeDefKind::Enum { variants } });
    let e = m.tys.intern(TyKind::Enum(TypeId(0)));
    let span = m.tys.intern(TyKind::Span(Types::U32));
    let pair = m.tys.intern(TyKind::Tuple(Box::new([Types::U32, Types::BOOL])));
    let Value::Enum { tag, fields } = zero(&m, e, None) else { panic!("the zero of an enum") };
    assert_eq!((tag, fields.iter().map(show).collect::<Vec<_>>()), (0, vec!["0".to_string(), "false".into()]));
    let Value::Span(s) = zero(&m, span, None) else { panic!("the zero of a span") };
    let Value::Array(root) = &*s.root.borrow() else { panic!("the root of a span") };
    assert_eq!((root.len(), s.start, s.len), (0, 0, 0));
    assert_eq!(show_as(&m, pair, &Value::Tuple(vec![Value::U32(1), Value::Bool(true)])), "(1, true)");
    // The payload of a variant shows each value by its own type, in order:
    // `B(X, 3)` of `enum F { B(D, U32) }` and `enum D { X }`.
    let d = m.tys.intern(TyKind::Enum(TypeId(2)));
    let variants = vec![("B".into(), vec![d, Types::U32])];
    m.types.push(TypeDef { name: "F".into(), kind: TypeDefKind::Enum { variants } });
    m.types.push(TypeDef { name: "D".into(), kind: TypeDefKind::Enum { variants: vec![("X".into(), Vec::new())] } });
    let f = m.tys.intern(TyKind::Enum(TypeId(1)));
    let b = Value::Enum { tag: 0, fields: vec![Value::Enum { tag: 0, fields: Vec::new() }, Value::U32(3)] };
    assert_eq!(show_as(&m, f, &b), "B(X, 3)");
}

/// `var t = 0; for i in 0..<3 { t += 1; while <head> { if i == 1 { <jump> }; t += 10; break }; t += 100 }; t`,
/// the head `true` or, of `in_head`, a block that runs the `if` first; of
/// `outer`, the `for` in `for o in 0..<2 { <it>; t += 1000 }`.
fn jumps(jump: StmtKind, in_head: bool, outer: bool) -> u32 {
    let st = |kind| Stmt { span: sp(), kind };
    let t = Place::Local(LocalId(0));
    let add = |n| st(StmtKind::Assign(t.clone(), bin(BinOp::Add, Overflow::Wrap, u32_local(0), int(IntKind::U32, n))));
    let one = Expr::new(
        Types::BOOL,
        sp(),
        ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(u32_local(1)), rhs: Box::new(int(IntKind::U32, 1)) },
    );
    let jumps = st(StmtKind::If(one, Block { stmts: vec![st(jump)], value: None }, Block::default()));
    let yes = Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true)));
    let (head, mut inner) = match in_head {
        true => (Expr::new(Types::BOOL, sp(), ExprKind::Block(value_block(vec![jumps], yes))), vec![]),
        false => (yes, vec![jumps]),
    };
    inner.extend([add(10), st(StmtKind::Break(0))]);
    let body = vec![add(1), st(StmtKind::While(head, Block { stmts: inner, value: None })), add(100)];
    let range = |l, hi, stmts| {
        StmtKind::for_excluded(LocalId(l), int(IntKind::U32, 0), int(IntKind::U32, hi), Block { stmts, value: None })
    };
    let mut looped = range(1, 3, body);
    if outer {
        looped = range(2, 2, vec![st(looped), add(1000)]);
    }
    let stmts = vec![st(StmtKind::Let(LocalId(0), int(IntKind::U32, 0))), st(looped)];
    let m = Module {
        tys: tys(),
        fns: vec![FnDef {
            env: 0,
            wrapper: false,
            name: "f".into(),
            params: Vec::new(),
            ret: u32_(),
            sret: false,
            rt: false,
            locals: vec![Local::value("t", u32_()), Local::value("i", u32_()), Local::value("o", u32_())],
            body: Some(value_block(stmts, u32_local(0))),
            span: sp(),
            fp_relaxed: false,
            test: None,
            decl: None,
            hoisted: Vec::new(),
            ret_local: None,
        }],
        ..Default::default()
    };
    as_i128(Interp::new(&m).call(FnId(0), Vec::new()).expect("no failure")) as u32
}

/// A `break 1` or a `continue 1` in the body of the `while` leaves the `for`
/// around it, or goes on with its next turn; a `break` in the condition of
/// the `while` is of the `for` (§7), as the `break 1` of the normal form.
#[test]
fn a_jump_past_a_body_is_of_the_loop_around() {
    on_stack(|| {
        assert_eq!(jumps(StmtKind::Break(0), false, false), 323);
        assert_eq!(jumps(StmtKind::Break(1), false, false), 112);
        assert_eq!(jumps(StmtKind::Continue(1), false, false), 223);
        assert_eq!(jumps(StmtKind::Break(0), true, false), 112);
        assert_eq!(jumps(StmtKind::Continue(0), true, false), 223);
        // Not past a body in the condition: a `break 1` there is of the `for o`.
        assert_eq!(jumps(StmtKind::Break(1), true, true), 112);
        assert_eq!(jumps(StmtKind::Continue(1), true, true), 224);
    })
}

mod const_chain;
mod drops;
mod exits;
mod fn_values;
mod machine;
mod pick;
mod unset;

/// Run `e` as the value of a function of the locals `locals` (W8-07 U2: a
/// `Build`, of no lowering yet), its statements `stmts` before.
fn eval_with(locals: Vec<Local>, stmts: Vec<Stmt>, e: Expr) -> Result<Value, Panic> {
    let (tys, _) = build_tys();
    let body = Some(Block { stmts, value: Some(Box::new(e)) });
    let (span, name, ret) = (sp(), "f".into(), e_ty(&body));
    let f = FnDef {
        env: 0,
        wrapper: false,
        name,
        params: vec![],
        ret,
        sret: false,
        rt: false,
        locals,
        body,
        span,
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: vec![],
        ret_local: None,
    };
    let m = Module { tys, fns: vec![f], ..Default::default() };
    Interp::new(&m).call(FnId(0), Vec::new()).map_err(panic_of)
}

fn e_ty(b: &Option<Block>) -> CTy {
    b.as_ref().and_then(|b| b.value.as_ref()).map_or(Types::UNIT, |v| v.ty)
}

/// The types of [`tys`] and `[U32; 3]`, `[U32; 0]`, `[F32; 3]`, `(U32, U32)`, `[(U32, U32); 2]`.
fn build_tys() -> (Types, [CTy; 5]) {
    let mut t = tys();
    let pair = t.intern(TyKind::Tuple(Box::new([u32_(), u32_()])));
    let kinds = [
        TyKind::Array(u32_(), 3),
        TyKind::Array(u32_(), 0),
        TyKind::Array(Types::float(FloatKind::F32), 3),
        TyKind::Tuple(Box::new([u32_(), u32_()])),
        TyKind::Array(pair, 2),
    ];
    let ids = kinds.map(|k| t.intern(k));
    (t, ids)
}

/// `build v < n { stmts; value }` of `ty`, of the variable `LocalId(0)`.
fn build(ty: CTy, n: u32, stmts: Vec<Stmt>, value: Expr) -> Expr {
    Expr::new(ty, sp(), ExprKind::Build { var: LocalId(0), n, body: value_block(stmts, value), call: false })
}

/// W8-07 U2: a `Build` evaluates its body for each value of its variable
/// below its length, increasing (`c = c * 10 + v` of each, `12` of 0, 1,
/// 2); of none, never (its body panics); of `F32`, the array of that kind;
/// of a tuple, each element its own value.
#[test]
fn a_build_runs_its_body_for_each_element_in_order() {
    on_stack(|| {
        let [u32s, u32s0, f32a, pair, pairs] = build_tys().1;
        let locals = || vec![Local::value("v", u32_()), Local::value("c", u32_()), Local::value("xs", u32s)];
        let st = |kind| Stmt { span: sp(), kind };
        let step = bin(
            BinOp::Add,
            Overflow::Checked,
            bin(BinOp::Mul, Overflow::Checked, u32_local(1), int(IntKind::U32, 10)),
            u32_local(0),
        );
        let stmts = vec![
            st(StmtKind::Let(LocalId(1), int(IntKind::U32, 0))),
            st(StmtKind::Let(
                LocalId(2),
                build(u32s, 3, vec![st(StmtKind::Assign(Place::Local(LocalId(1)), step))], u32_local(0)),
            )),
        ];
        assert_eq!(as_i128(eval_with(locals(), stmts, u32_local(1)).unwrap()), 12);
        let xs = eval_with(locals(), vec![], build(u32s, 3, vec![], u32_local(0))).unwrap();
        assert!(
            matches!(&xs, Value::Array(crate::value::ArrayData::Any(v)) if v.iter().map(|x| x.to_i128()).eq([0, 1, 2].map(Some))),
            "{xs:?}"
        );
        let boom =
            Expr::new(u32_(), sp(), ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: vec![] });
        let none = eval_with(locals(), vec![], build(u32s0, 0, vec![], boom)).unwrap();
        assert!(matches!(&none, Value::Array(a) if a.is_empty()), "{none:?}");
        let f = eval_with(locals(), vec![], build(f32a, 3, vec![], f32_(1.5))).unwrap();
        assert!(matches!(&f, Value::Array(crate::value::ArrayData::F32(v)) if v == &[1.5; 3]), "{f:?}");
        let tuple = Expr::new(pair, sp(), ExprKind::Tuple(vec![u32_local(0), int(IntKind::U32, 7)]));
        let ps = eval_with(locals(), vec![], build(pairs, 2, vec![], tuple)).unwrap();
        let Value::Array(crate::value::ArrayData::Any(ps)) = ps else { panic!("{ps:?}") };
        let firsts: Vec<_> = ps
            .iter()
            .map(|p| match p {
                Value::Tuple(v) => v.iter().map(|x| x.to_i128()).collect::<Vec<_>>(),
                p => panic!("{p:?}"),
            })
            .collect();
        assert_eq!(firsts, [[Some(0), Some(7)], [Some(1), Some(7)]]);
    })
}

#[test]
fn unbound_math_is_an_internal_error() {
    on_stack(|| {
        let k = FloatKind::F32;
        let e = prim(Prim::Math(MathFn::Sin, k), Types::float(k), vec![f32_(0.5)]);
        assert!(internal_error_of(|| eval(e)).contains("without a soft binding"));
    });
}

#[test]
fn generated_initializer_and_settled_slots() {
    on_stack(|| {
        let mut m = const_chain(1);
        let id = ConstId(0);
        let x = int(IntKind::U32, 7);
        let mut f = recursive_fn("make", x.clone(), x.clone(), vec![]);
        f.params.clear();
        f.body = Some(value_block(vec![], x));
        m.fns.push(f);
        m.consts[0] = ConstDef::new("K".into(), Types::U32, sp(), DefId(0), ConstInit::Fn(FnId(0)));
        assert_eq!(Interp::new(&m).const_value(id).map(as_i128), Ok(7));
        let at = Span::new(FileId(0), 8, 10);
        m.messages.push("deferred".into());
        for outcome in [Outcome::Failed, Outcome::Skipped, Outcome::Deferred(Deferred { msg: MsgId(0), at })] {
            let mut m = m.clone();
            m.settle(id, outcome);
            let i = Interp::new(&m);
            if matches!(outcome, Outcome::Deferred(_)) {
                for _ in 0..2 {
                    let p = panic_of(i.const_value(id).unwrap_err());
                    assert_eq!((p.span, p.message.as_str()), (at, "deferred"));
                }
            } else {
                internal_error_of(|| i.const_value(id));
            }
        }
        let mut values = values::Values::default();
        let v = values.intern(&m, Types::U32, values::ValueNode::Scalar(42));
        m.values = values;
        m.settle(id, Outcome::Value(v));
        let i = Interp::new(&m);
        let a = i.const_slot(id).unwrap();
        assert!(std::rc::Rc::ptr_eq(&a, &i.const_slot(id).unwrap()));
        assert_eq!(i.const_value(id).map(as_i128), Ok(42));
    })
}
