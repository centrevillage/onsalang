//! W8-04 U2: `Move`, `Dup` and `Drop` on hand-built Core. A whole local
//! moved or dropped is gone until assigned, a `Buf` dropped is `Freed`: a
//! read of either and a second drop are internal errors. A drop of parts
//! calls its `__drop`, counted as a call (§12.5, S-1278); `IfLive` drops a
//! place a path left live only. Of the same unit, the place a borrowed
//! aggregate is bound to (R-383).

use onsa_core::prim::Prim;
use onsa_core::*;

use super::{internal_error_of, on_stack, panic_of, sp};
use crate::{Interp, Value, slot};

const F32: CTy = Types::float(FloatKind::F32);

/// A function of the parameters `params` (each `move`), of `locals` more,
/// of the statements `stmts` and the value `value`.
fn func(name: &str, params: &[CTy], locals: &[CTy], stmts: Vec<StmtKind>, value: Option<Expr>) -> FnDef {
    let all = params.iter().chain(locals).enumerate().map(|(i, &t)| Local::value(format!("l{i}"), t)).collect();
    let params = params.iter().enumerate().map(|(i, &ty)| Param { local: LocalId(i as u32), mode: Mode::Move, ty });
    let stmts = stmts.into_iter().map(|kind| Stmt { span: sp(), kind }).collect();
    let ret = value.as_ref().map_or(Types::UNIT, |v| v.ty);
    FnDef {
        env: 0,
        wrapper: false,
        name: name.into(),
        params: params.collect(),
        ret,
        sret: false,
        rt: false,
        locals: all,
        body: Some(Block { stmts, value: value.map(Box::new) }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
    }
}

fn local(l: u32) -> Place {
    Place::Local(LocalId(l))
}

fn drop_(place: Place, when: DropWhen, via: Option<u32>) -> StmtKind {
    StmtKind::Drop { place, when, via: via.map(FnId) }
}

/// `len(l)`, or `len(l.0)` when `field`, of a `Buf` local or field.
fn len(l: u32, field: bool, buf: CTy, of: CTy) -> Expr {
    let mut arg = Expr::new(of, sp(), ExprKind::Local(LocalId(l)));
    if field {
        arg = Expr::new(buf, sp(), ExprKind::Field { base: Box::new(arg), index: 0 });
    }
    Expr::new(Types::U32, sp(), ExprKind::Prim { prim: Prim::Len, args: vec![Arg { mode: Mode::Borrow, expr: arg }] })
}

fn buf(n: usize) -> Value {
    Value::Buf(slot(Value::Array(crate::ArrayData::F32(vec![0.0; n]))))
}

/// The module of `Buf[F32]` and `H { b: Buf[F32], n: U32 }`, its `__drop`
/// first, then `fns`.
fn module(fns: impl FnOnce(CTy, CTy) -> Vec<FnDef>) -> Module {
    let mut m = Module::default();
    let b = m.tys.intern(TyKind::Buf(F32));
    let fields = vec![("b".into(), b), ("n".into(), Types::U32)];
    m.types.push(TypeDef { name: "H".into(), kind: TypeDefKind::Struct { fields } });
    let h = m.tys.intern(TyKind::Struct(TypeId(0)));
    let field = Place::Field(Box::new(local(0)), 0);
    m.fns.push(func("__drop.H", &[h], &[], vec![drop_(field, DropWhen::Sure, None)], None));
    m.fns.extend(fns(b, h));
    m
}

/// The internal error of `f` of `m` called with the values `args` makes.
fn stops(m: &Module, f: u32, args: fn() -> Vec<Value>) -> String {
    let mut message = String::new();
    on_stack(|| message = internal_error_of(|| Interp::new(m).call(FnId(f), args())));
    message
}

/// The value of `f` of `m` called with the values `args` makes, shown.
fn runs(m: &Module, f: u32, args: impl FnOnce() -> Vec<Value> + Send) -> String {
    let mut out = String::new();
    on_stack(|| out = crate::show(&Interp::new(m).call(FnId(f), args()).map_err(panic_of).expect("a value")));
    out
}

/// A whole local moved or dropped is gone: a read of it and a `Sure` drop
/// of it are internal errors, an `IfLive` drop of it nothing, and an
/// assignment defines it again.
#[test]
fn a_local_moved_or_dropped_is_gone_until_assigned() {
    let m = module(|b, _| {
        let moved = Expr::new(b, sp(), ExprKind::Move(local(0)));
        let read = Expr::new(b, sp(), ExprKind::Local(LocalId(0)));
        let sure = drop_(local(0), DropWhen::Sure, None);
        let if_live = drop_(local(0), DropWhen::IfLive, None);
        let fresh = StmtKind::Assign(local(0), Expr::new(b, sp(), ExprKind::Local(LocalId(1))));
        let len_b = || Some(len(0, false, b, b));
        vec![
            // 1: `let c = move b; b`
            func("moved", &[b], &[b], vec![StmtKind::Let(LocalId(1), moved.clone())], Some(read)),
            // 2: `drop b; drop b`
            func("twice", &[b], &[], vec![sure.clone(); 2], None),
            // 3: `drop b; len(b)`
            func("read", &[b], &[], vec![sure.clone()], len_b()),
            // 4: `let c = move b; drop if_live b; len(c)`
            func(
                "gone",
                &[b],
                &[b],
                vec![StmtKind::Let(LocalId(1), moved.clone()), if_live.clone()],
                Some(len(1, false, b, b)),
            ),
            // 5: `drop b; drop if_live b; drop if_live b`
            func("dropped", &[b], &[], vec![sure.clone(), if_live.clone(), if_live], None),
            // 6: `let c = move b; b = b1; len(b)`
            func("moved_again", &[b, b], &[b], vec![StmtKind::Let(LocalId(2), moved), fresh.clone()], len_b()),
            // 7: `drop b; b = b1; len(b)`
            func("dropped_again", &[b, b], &[], vec![sure, fresh], len_b()),
        ]
    });
    let (b, two) = (|| vec![buf(3)], || vec![buf(3), buf(4)]);
    let gone = "local read before initialization";
    assert_eq!(stops(&m, 1, b), gone);
    assert_eq!(stops(&m, 2, b), gone);
    assert_eq!(stops(&m, 3, b), gone);
    assert_eq!(runs(&m, 4, b), "3");
    assert_eq!(runs(&m, 5, b), "()");
    assert_eq!(runs(&m, 6, two), "4");
    assert_eq!(runs(&m, 7, two), "4");
}

/// A `Buf` dropped by a path is `Freed`: a read of it and a second drop are
/// internal errors.
#[test]
fn a_buf_dropped_is_freed() {
    let m = module(|b, h| {
        let sure = drop_(Place::Field(Box::new(local(0)), 0), DropWhen::Sure, None);
        vec![
            // 1: `drop h.b; len(h.b)`
            func("read", &[h], &[], vec![sure.clone()], Some(len(0, true, b, h))),
            // 2: `drop h.b; drop h.b`
            func("twice", &[h], &[], vec![sure; 2], None),
        ]
    });
    let h = || vec![Value::Struct(vec![buf(2), Value::U32(7)])];
    let freed = "the array of a `Buf` expected, found the storage of a `Buf` dropped";
    assert_eq!(stops(&m, 1, h), freed);
    assert_eq!(stops(&m, 2, h), "a `Buf` dropped twice");
}

/// `for i in 0..2 { if i == 0 { let c = move b }; drop if_live c }`: on the
/// second turn `c` is not defined, the one of the first dropped (as the
/// temporary of an arm, `hoisted`, in a loop).
#[test]
fn an_if_live_drop_in_a_loop_finds_the_local_of_the_turn_before_gone() {
    let m = module(|b, _| {
        let u = Types::U32;
        let int = |n| Expr::new(u, sp(), ExprKind::Lit(Lit::Int(n)));
        let i = Expr::new(u, sp(), ExprKind::Local(LocalId(1)));
        let cond =
            Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(i), rhs: Box::new(int(0)) });
        let moved = Expr::new(b, sp(), ExprKind::Move(local(0)));
        let then = Block { stmts: vec![Stmt { span: sp(), kind: StmtKind::Let(LocalId(2), moved) }], value: None };
        let stmts = [StmtKind::If(cond, then, Block::default()), drop_(local(2), DropWhen::IfLive, None)];
        let body = Block { stmts: stmts.into_iter().map(|kind| Stmt { span: sp(), kind }).collect(), value: None };
        vec![func("lp", &[b], &[u, b], vec![StmtKind::for_excluded(LocalId(1), int(0), int(2), body)], None)]
    });
    assert_eq!(runs(&m, 1, || vec![buf(3)]), "()");
}

/// `IfLive` drops a local whole only (W8-04 U4-1, V-11): after a path of
/// it is moved or dropped, nothing (its `__drop` would free the `Buf` moved
/// out again); defined whole again by a `let` or an assignment, it drops
/// it. The `Buf` of `h1` is the one of the parameter `b`, which reads it.
#[test]
fn an_if_live_drop_of_a_local_taken_by_a_path_does_nothing() {
    let m = module(|b, h| {
        let path = || Place::Field(Box::new(local(0)), 0);
        let moved = Expr::new(b, sp(), ExprKind::Move(path()));
        let if_live = drop_(local(0), DropWhen::IfLive, Some(0));
        let h1 = Expr::new(h, sp(), ExprKind::Move(local(1)));
        let read = || Some(len(2, false, b, b));
        vec![
            // 1: `let c = move h.b; drop if_live h via __drop.H; len(c)`
            func(
                "moved",
                &[h, h, b],
                &[b],
                vec![StmtKind::Let(LocalId(3), moved.clone()), if_live.clone()],
                Some(len(3, false, b, b)),
            ),
            // 2: `drop h.b; drop if_live h via __drop.H; len(b)`: the `Buf` is freed once
            func("dropped", &[h, h, b], &[], vec![drop_(path(), DropWhen::Sure, None), if_live.clone()], None),
            // 3: `let c = move h.b; let h = move h1; drop if_live h via __drop.H; len(b)`
            func(
                "let_again",
                &[h, h, b],
                &[b],
                vec![StmtKind::Let(LocalId(3), moved.clone()), StmtKind::Let(LocalId(0), h1.clone()), if_live.clone()],
                read(),
            ),
            // 4: `let c = move h.b; h = move h1; drop if_live h via __drop.H; len(b)`
            func(
                "assigned_again",
                &[h, h, b],
                &[b],
                vec![StmtKind::Let(LocalId(3), moved), StmtKind::Assign(local(0), h1), if_live],
                read(),
            ),
        ]
    });
    // `h` holds a `Buf` of its own, `h1` the `Buf` `b` reads.
    let args = || {
        let b = buf(2);
        vec![Value::Struct(vec![buf(5), Value::U32(7)]), Value::Struct(vec![b.clone(), Value::U32(1)]), b]
    };
    assert_eq!(runs(&m, 1, args), "5");
    assert_eq!(runs(&m, 2, args), "()");
    let freed = "the array of a `Buf` expected, found the storage of a `Buf` dropped";
    assert_eq!(stops(&m, 3, args), freed);
    assert_eq!(stops(&m, 4, args), freed);
}

/// The pair of an overwrite (W8-04 U5-1, `walk::overwritten`): its `Drop`
/// of a path leaves the root whole, so that an `IfLive` drop of it after
/// drops the new value (here the `Buf` of `b` too); a `Drop` of a path not
/// followed by an `Assign` of the same place leaves it partly, which an
/// `IfLive` drop leaves. The whole `Drop` of an `inout` parameter keeps
/// the caller's place, which the `Assign` after writes.
#[test]
fn the_pair_of_an_overwrite_leaves_the_root_whole_and_an_inout_the_place_of_the_caller() {
    let m = module(|b, h| {
        let (path, n) = (|| Place::Field(Box::new(local(0)), 0), Place::Field(Box::new(local(0)), 1));
        let moved = |l| Expr::new(b, sp(), ExprKind::Move(local(l)));
        let if_live = drop_(local(0), DropWhen::IfLive, Some(0));
        let three = Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(3)));
        let mut set = func(
            "set",
            &[b, b],
            &[],
            vec![drop_(local(0), DropWhen::Sure, None), StmtKind::Assign(local(0), moved(1))],
            None,
        );
        set.params[0].mode = Mode::Inout;
        let args = vec![
            Arg { mode: Mode::Inout, expr: Expr::new(b, sp(), ExprKind::Local(LocalId(0))) },
            Arg { mode: Mode::Move, expr: moved(1) },
        ];
        let call = Expr::new(Types::UNIT, sp(), ExprKind::Call { callee: Callee::Fn(FnId(3)), args });
        vec![
            // 1: `drop h.b; h.b = move c; drop if_live h via __drop.H; len(b)`, `c` the `Buf` of `b`
            func(
                "pair",
                &[h, b, b],
                &[],
                vec![drop_(path(), DropWhen::Sure, None), StmtKind::Assign(path(), moved(1)), if_live.clone()],
                Some(len(2, false, b, b)),
            ),
            // 2: `drop h.b; h.n = 3; drop if_live h via __drop.H`
            func(
                "apart",
                &[h],
                &[],
                vec![drop_(path(), DropWhen::Sure, None), StmtKind::Assign(n, three), if_live],
                None,
            ),
            // 3: `fn set(inout b, move c) { drop b; b = move c }`
            set,
            // 4: `set(inout b, move c); len(b)`
            func("caller", &[b, b], &[], vec![StmtKind::Expr(call)], Some(len(0, false, b, b))),
        ]
    });
    let shared = || {
        let b = buf(2);
        vec![Value::Struct(vec![buf(5), Value::U32(7)]), b.clone(), b]
    };
    let freed = "the array of a `Buf` expected, found the storage of a `Buf` dropped";
    assert_eq!(stops(&m, 1, shared), freed);
    assert_eq!(runs(&m, 2, || vec![Value::Struct(vec![buf(5), Value::U32(7)])]), "()");
    assert_eq!(runs(&m, 4, || vec![buf(3), buf(4)]), "4");
}

/// A drop of parts calls its `__drop`, which frees the `Buf` of the value
/// (shared here with the parameter `b`). A `Dup` copies the value of its
/// place.
#[test]
fn a_drop_of_parts_calls_its_drop_and_a_dup_copies() {
    let m = module(|b, h| {
        let n = Expr::new(Types::U32, sp(), ExprKind::Dup(Place::Field(Box::new(local(0)), 1)));
        vec![
            // 1: `drop h via __drop.H; len(b)`
            func("read", &[h, b], &[], vec![drop_(local(0), DropWhen::Sure, Some(0))], Some(len(1, false, b, b))),
            // 2: `dup h.n`
            func("dup", &[h], &[], Vec::new(), Some(n)),
        ]
    });
    let shared = || {
        let b = buf(2);
        vec![Value::Struct(vec![b.clone(), Value::U32(7)]), b]
    };
    let freed = "the array of a `Buf` expected, found the storage of a `Buf` dropped";
    assert_eq!(stops(&m, 1, shared), freed);
    assert_eq!(runs(&m, 2, || vec![Value::Struct(vec![buf(2), Value::U32(7)])]), "7");
}

/// The `__drop` of a value nested `n` deep calls the next one, each a call
/// (§12.5, S-1278): 128 levels of structs over a `Buf` are 128 calls, one
/// more is a panic at the limit.
#[test]
fn a_drop_of_parts_is_counted_in_the_call_depth() {
    let module = |levels: u32| {
        let mut m = Module::default();
        let mut t = m.tys.intern(TyKind::Buf(F32));
        for i in 0..=levels {
            m.types
                .push(TypeDef { name: format!("S{i}"), kind: TypeDefKind::Struct { fields: vec![("x".into(), t)] } });
            t = m.tys.intern(TyKind::Struct(TypeId(i)));
            // `__drop.Si`, of id `i`: its field by the one before.
            let via = i.checked_sub(1);
            let field = Place::Field(Box::new(local(0)), 0);
            m.fns.push(func(&format!("__drop.S{i}"), &[t], &[], vec![drop_(field, DropWhen::Sure, via)], None));
        }
        m.fns.push(func("t", &[t], &[], vec![drop_(local(0), DropWhen::Sure, Some(levels))], None));
        m
    };
    let value = |levels: u32| {
        let mut v = buf(1);
        for _ in 0..=levels {
            v = Value::Struct(vec![v]);
        }
        vec![v]
    };
    assert_eq!(runs(&module(127), 128, || value(127)), "()");
    let (m, mut message) = (module(128), String::new());
    on_stack(|| message = panic_of(Interp::new(&m).call(FnId(129), value(128)).unwrap_err()).message);
    assert_eq!(message, super::limit_message());
}

/// R-383: in the normal form, an aggregate borrowed is bound to the
/// caller's place, not copied; as lowered, copied. `g(borrow h, inout h.n)`
/// (an overlap sema rejects, E0702) shows which: `g` writes `5` to its
/// `inout` and reads the `n` of its borrowed one, `7` before.
#[test]
fn an_aggregate_borrowed_in_the_normal_form_is_the_place_of_the_caller() {
    let module = |form| {
        let mut m = module(|_, h| {
            let u = Types::U32;
            let n_of = |e| Expr::new(u, sp(), ExprKind::Field { base: Box::new(e), index: 1 });
            let h0 = || Expr::new(h, sp(), ExprKind::Local(LocalId(0)));
            let five = Expr::new(u, sp(), ExprKind::Lit(Lit::Int(5)));
            let mut g = func("g", &[h, u], &[], vec![StmtKind::Assign(local(1), five)], Some(n_of(h0())));
            (g.params[0].mode, g.params[1].mode) = (Mode::Borrow, Mode::Inout);
            let args = vec![Arg { mode: Mode::Borrow, expr: h0() }, Arg { mode: Mode::Inout, expr: n_of(h0()) }];
            let call = Expr::new(u, sp(), ExprKind::Call { callee: Callee::Fn(FnId(1)), args });
            vec![g, func("t", &[h], &[], Vec::new(), Some(call))]
        });
        m.form = form;
        m
    };
    let h = || vec![Value::Struct(vec![buf(2), Value::U32(7)])];
    assert_eq!(runs(&module(verify::Form::Normal), 2, h), "5");
    assert_eq!(runs(&module(verify::Form::Lowered), 2, h), "7");
}
