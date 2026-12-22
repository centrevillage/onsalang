//! W8-09 U1a: a call of a function value (`Callee::Value`), in a Core made
//! by hand, as the readers that know no callee read it: the value called is
//! the first child (§3.5) and read as a place (V-31), an `inout` argument is
//! written whole, no atom is of its result, and the verifier checks the
//! arguments and the result against the signature of the type of the value.

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::paths::Step::{self, Field};
use crate::walk::{Child, Eval, Of, Role, expr_children, read_as_place};
use crate::{Rule, verify};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn local(ty: CTy, l: u32) -> Expr {
    Expr::new(ty, sp(), ExprKind::Local(LocalId(l)))
}

fn lit(ty: CTy, l: Lit) -> Expr {
    Expr::new(ty, sp(), ExprKind::Lit(l))
}

fn def(name: &str, params: Vec<Param>, ret: CTy, locals: Vec<Local>, stmts: Vec<Stmt>, value: Expr) -> FnDef {
    FnDef {
        env: 0,
        wrapper: false,
        name: name.into(),
        params,
        ret,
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

/// The parts of a module made by hand, of `pair = (U32, U32)` and of
/// `ptr = fn(inout (U32, U32)) -> U32`.
struct Hand {
    m: Module,
    pair: CTy,
    ptr: CTy,
}

/// `g(inout t) -> U32 { t.1 = 1; 7 }`, `h(f, inout t) -> U32 { (f).(inout t) }`
/// with the call `call` in place of the one of `f`, `k(inout t) -> U32 {
/// g(inout t) }` and `five() -> U32 { 5 }`.
fn hand(call: impl FnOnce(&Hand) -> Expr) -> Hand {
    let mut m = Module::default();
    let pair = m.tys.intern(TyKind::Tuple(vec![Types::U32, Types::U32].into_boxed_slice()));
    let ptr = m.tys.intern(TyKind::FnPtr(Box::new(FnSig { params: vec![(Mode::Inout, pair)], ret: Types::U32 })));
    let t = |l: u32| Param { local: LocalId(l), mode: Mode::Inout, ty: pair };
    let t_local = || Local::value("t", pair);
    let field1 = Place::Field(Box::new(Place::Local(LocalId(0))), 1);
    let g = vec![st(StmtKind::Assign(field1, lit(Types::U32, Lit::Int(1))))];
    m.fns.push(def("g", vec![t(0)], Types::U32, vec![t_local()], g, lit(Types::U32, Lit::Int(7))));
    let mut hd = Hand { m, pair, ptr };
    let value = call(&hd);
    let f = Param { local: LocalId(0), mode: Mode::Borrow, ty: ptr };
    let locals = vec![Local::value("f", ptr), t_local()];
    hd.m.fns.push(def("h", vec![f, t(1)], Types::U32, locals, vec![], value));
    let args = vec![Arg { mode: Mode::Inout, expr: local(pair, 0) }];
    let by_name = Expr::new(Types::U32, sp(), ExprKind::Call { callee: Callee::Fn(FnId(0)), args });
    hd.m.fns.push(def("k", vec![t(0)], Types::U32, vec![t_local()], vec![], by_name));
    hd.m.fns.push(def("five", vec![], Types::U32, vec![], vec![], lit(Types::U32, Lit::Int(5))));
    hd.m.fill_all_facts();
    hd
}

/// `(f).(inout t)` of the locals 0 and 1 of `h`, of the mode `mode`.
fn value_call(hd: &Hand, mode: Mode) -> Expr {
    let args = vec![Arg { mode, expr: local(hd.pair, 1) }];
    let callee = Callee::Value(Box::new(local(hd.ptr, 0)));
    Expr::new(Types::U32, sp(), ExprKind::Call { callee, args })
}

fn the_call(m: &Module) -> &Expr {
    m.fns[1].body.as_ref().and_then(|b| b.value.as_deref()).expect("the value of `h`")
}

#[test]
fn the_value_called_is_the_first_child_and_read_as_a_place() {
    let hd = hand(|hd| value_call(hd, Mode::Inout));
    let e = the_call(&hd.m);
    let mut children = Vec::new();
    expr_children(e, &mut |c| children.push(c));
    let roles: Vec<_> = children
        .iter()
        .map(|c| match c {
            Child::Expr(x, Eval::Always, role) => (x.kind.clone(), *role),
            _ => panic!("a child of an expression evaluated always"),
        })
        .map(|(k, r)| (matches!(k, ExprKind::Local(LocalId(0))), matches!(k, ExprKind::Local(LocalId(1))), r))
        .collect();
    assert_eq!(roles, [(true, false, Role::Read), (false, true, Role::Inout)]);
    let as_place: Vec<_> = children.iter().map(|c| read_as_place(Of::Expr(e), c, &hd.m.tys)).collect();
    assert_eq!(as_place, [true, false]);
    // An argument of the type of the callee, borrowed, is no place read.
    let ptr = hd.ptr;
    let other = hand(|hd| {
        let args = vec![Arg { mode: Mode::Borrow, expr: local(ptr, 0) }];
        Expr::new(Types::U32, sp(), ExprKind::Call { callee: Callee::Value(Box::new(local(hd.ptr, 0))), args })
    });
    let e = the_call(&other.m);
    let mut flags = Vec::new();
    expr_children(e, &mut |c| flags.push(read_as_place(Of::Expr(e), &c, &other.m.tys)));
    assert_eq!(flags, [true, false]);
}

#[test]
fn an_inout_argument_of_a_value_called_is_written_whole() {
    let hd = hand(|hd| value_call(hd, Mode::Inout));
    let w = crate::writes::module(&hd.m);
    assert_eq!(w.of(FnId(1), 1), [Vec::<Step>::new()]);
    assert_eq!(w.of(FnId(2), 0), [vec![Field(1)]]);
    assert_eq!(w.of(FnId(0), 0), [vec![Field(1)]]);
}

#[test]
fn no_atom_is_of_the_result_of_a_value_called() {
    let hd = hand(|hd| value_call(hd, Mode::Inout));
    let tables = crate::bounds::tables(&hd.m);
    let env = crate::bounds::Env::new(Parts { tys: &hd.m.tys, types: &hd.m.types }, &tables, None, None);
    let every = crate::bounds::Iv { lo: 0, hi: u64::from(u32::MAX) };
    assert_eq!(env.interval(the_call(&hd.m)), Some(crate::bounds::Val::Of(every)));
    let five = Expr::new(Types::U32, sp(), ExprKind::Call { callee: Callee::Fn(FnId(3)), args: vec![] });
    assert_eq!(env.interval(&five), Some(crate::bounds::Val::Of(crate::bounds::Iv { lo: 5, hi: 5 })));
}

#[test]
fn a_value_called_is_dumped_before_its_arguments() {
    let hd = hand(|hd| value_call(hd, Mode::Inout));
    let d = crate::dump(&hd.m);
    assert!(d.contains("\n  (f).(inout t)\n"), "{d}");
}

#[test]
fn the_verifier_checks_a_value_called_against_its_signature() {
    let ok = hand(|hd| value_call(hd, Mode::Inout));
    assert!(verify(&ok.m).is_ok(), "{:?}", verify(&ok.m));
    let rejected = |hd: Hand, message: &str| {
        let err = verify(&hd.m).expect_err(message);
        assert!(err.rule == Rule::V01 && err.message.contains(message), "{err}");
    };
    rejected(hand(|hd| value_call(hd, Mode::Borrow)), "argument mode does not match the parameter");
    rejected(
        hand(|hd| {
            let args = vec![Arg { mode: Mode::Inout, expr: local(hd.pair, 1) }];
            let callee = Callee::Value(Box::new(local(hd.ptr, 0)));
            Expr::new(Types::BOOL, sp(), ExprKind::Call { callee, args })
        }),
        "call result: type mismatch",
    );
    rejected(
        hand(|hd| {
            let args = vec![Arg { mode: Mode::Inout, expr: local(hd.pair, 1) }];
            Expr::new(Types::U32, sp(), ExprKind::Call { callee: Callee::Value(Box::new(local(hd.pair, 1))), args })
        }),
        "a call of a value not of a function type",
    );
    rejected(
        hand(|hd| {
            let callee = Callee::Value(Box::new(local(hd.ptr, 0)));
            Expr::new(Types::U32, sp(), ExprKind::Call { callee, args: vec![] })
        }),
        "call with 0 argument(s), expected 1",
    );
}
