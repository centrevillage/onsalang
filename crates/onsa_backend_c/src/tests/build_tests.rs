//! The C of the literals at a destination (W8-05 U5, `emit/fns/build.rs`):
//! which are built a part at a time in their place, and which are one
//! initializer. Each value reads the same: these look at the shape only.

use onsa_core::*;

use super::{body_of_f, e, emit_normal, local, sp, with_g};

fn int(k: IntKind, v: i128) -> Expr {
    e(Types::int(k), ExprKind::Lit(Lit::Int(v)))
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

/// The body of `m.f(x: I32, y: I32) -> I32` of [`with_g`] whose enum
/// `m.E` (`TypeId(0)`) has `variants`, and `m.g(x: (Bool, I32)) -> (Bool,
/// I32)` (`FnId(1)`, its result an aggregate); `make` gives the locals of
/// `m.f` after `x` and `y` (`LocalId(2)` on) and its statements.
fn body(variants: &[&[CTy]], make: impl FnOnce(&mut Types) -> (Vec<Local>, Vec<Stmt>)) -> String {
    let (i32t, pair) = (Types::int(IntKind::I32), super::tys().1[1]);
    let (mut m, _) = with_g(i32t, local(0, i32t));
    let variants = variants.iter().zip(["A", "B"]).map(|(ts, n)| (n.to_string(), ts.to_vec())).collect();
    m.types[0] = TypeDef { name: "m.E".into(), kind: TypeDefKind::Enum { variants } };
    let g = &mut m.fns[1];
    (g.params[0].ty, g.ret, g.sret, g.ret_local) =
        (pair, pair, true, Some(ResultLocal { local: LocalId(1), by: ResultBy::Unnamed }));
    g.locals = vec![Local::value("x", pair), Local::value("r", pair)];
    g.body = Some(Block { stmts: Vec::new(), value: Some(Box::new(local(0, pair))) });
    let (locals, stmts) = make(&mut m.tys);
    m.fns[0].locals.extend(locals);
    m.fns[0].body.as_mut().unwrap().stmts = stmts;
    body_of_f(&emit_normal(m)).to_string()
}

/// The enum `m.E` of the module of [`body`] (of [`super::tys`]).
const E: fn() -> CTy = || super::tys().1[0];

/// `let v: E = <variant tag of fields>` in `m.f`, whose enum has `variants`.
fn let_variant(variants: &[&[CTy]], tag: u32, fields: Vec<Expr>) -> String {
    body(variants, |_| {
        let v = e(E(), ExprKind::Variant { ty: TypeId(0), tag, fields });
        (vec![Local::value("v", E())], vec![st(StmtKind::Let(LocalId(2), v))])
    })
}

/// A variant whose payload covers less than the union is built by its tag
/// first (R-550); the union is as large as its largest payload rounded up
/// to its alignment (`A(U16, U16, U16)` is 6 bytes of an 8-byte union of
/// `B(U32)`). One as large as the union, and one of an enum of one payload,
/// is one initializer.
#[test]
fn a_variant_of_a_short_payload_is_built_by_its_tag_first() {
    let (u8t, u16t, u32t) = (Types::int(IntKind::U8), Types::int(IntKind::U16), Types::U32);
    let built = |c: &str, tag: u32| c.contains(&format!("m__E v = {{ .tag = {tag} }};"));
    let a3 = let_variant(&[&[u16t, u16t, u16t], &[u32t]], 0, (1..4).map(|v| int(IntKind::U16, v)).collect());
    assert!(built(&a3, 0) && a3.contains("v.u.v_A.f2 = ((uint16_t)3);"), "{a3}");
    let b = let_variant(&[&[u16t, u16t, u16t], &[u32t]], 1, vec![int(IntKind::U32, 7)]);
    assert!(built(&b, 1), "{b}");
    // The same size: neither is short.
    let same = let_variant(&[&[u32t], &[u32t]], 0, vec![int(IntKind::U32, 7)]);
    assert!(!built(&same, 0) && same.contains(".tag = 0, .u = { .v_A = { .f0 = UINT32_C(7) } }"), "{same}");
    // Of two sizes: the smaller alone.
    let small = let_variant(&[&[u8t], &[u32t]], 0, vec![int(IntKind::U8, 7)]);
    assert!(built(&small, 0), "{small}");
    let large = let_variant(&[&[u8t], &[u32t]], 1, vec![int(IntKind::U32, 7)]);
    assert!(!built(&large, 1), "{large}");
    // One payload: nothing else is read of the union.
    let one = let_variant(&[&[u8t], &[]], 0, vec![int(IntKind::U8, 7)]);
    assert!(!built(&one, 0), "{one}");
}

/// `let p = <literal>` of `m.f` of [`body`], after `let a = (true, 1)`
/// and `let b = (false, 2)`; `lit` makes the literal from the types and
/// `call` (`call(2)` is `m.g(a)`, `call(3)` `m.g(b)`).
fn let_tuple(lit: impl FnOnce(&mut Types, &dyn Fn(u32) -> Expr) -> Expr) -> String {
    let pair = super::tys().1[1];
    body(&[&[Types::U32], &[Types::int(IntKind::U8)]], |tys| {
        let call = |l: u32| {
            let args = vec![Arg { mode: Mode::Borrow, expr: local(l, pair) }];
            e(pair, ExprKind::Call { callee: Callee::Fn(FnId(1)), args })
        };
        let two = |b: bool, v: i128| {
            e(pair, ExprKind::Tuple(vec![e(Types::BOOL, ExprKind::Lit(Lit::Bool(b))), int(IntKind::I32, v)]))
        };
        let v = lit(tys, &call);
        let locals = vec![Local::value("a", pair), Local::value("b", pair), Local::value("p", v.ty)];
        let lets = [two(true, 1), two(false, 2), v].into_iter().enumerate();
        (locals, lets.map(|(i, x)| st(StmtKind::Let(LocalId(2 + i as u32), x))).collect())
    })
}

fn tuple(tys: &mut Types, xs: Vec<Expr>) -> Expr {
    let ty = tys.intern(TyKind::Tuple(xs.iter().map(|x| x.ty).collect()));
    e(ty, ExprKind::Tuple(xs))
}

/// A literal is built in its parts when, through literals, it holds (i) a
/// call of an aggregate (written in its part, no temporary), (ii) a
/// `Repeat` of more than 8 (a loop in its place) or (iii) a variant of a
/// short payload (its tag first); every literal of those on the way is.
#[test]
fn a_literal_that_holds_one_made_apart_is_built_in_its_parts() {
    let i32t = Types::int(IntKind::I32);
    // (i), in two literals side by side: each call into its part.
    let calls = let_tuple(|tys, call| {
        let (a, b) = (tuple(tys, vec![call(2), int(IntKind::I32, 1)]), tuple(tys, vec![call(3), int(IntKind::I32, 2)]));
        tuple(tys, vec![a, b])
    });
    for line in ["m__g(&p.f0.f0, &a);", "m__g(&p.f1.f0, &b);", "p.f1.f1 = INT32_C(2);"] {
        assert!(calls.contains(line), "{line}\n{calls}");
    }
    // (ii): a loop above 8, an initializer of 8.
    let repeat = |n: u32| {
        let_tuple(|tys, _| {
            let arr = tys.intern(TyKind::Array(i32t, n));
            let r = e(arr, ExprKind::Repeat { elem: Box::new(int(IntKind::I32, 5)), n });
            tuple(tys, vec![int(IntKind::I32, 1), r])
        })
    };
    let (nine, eight) = (repeat(9), repeat(8));
    assert!(nine.contains("p.f1.a[onsa__i] = INT32_C(5);") && nine.contains("p.f0 = INT32_C(1);"), "{nine}");
    assert!(!eight.contains("onsa__i") && eight.contains(&"INT32_C(5), ".repeat(7)), "{eight}");
    // (iii): a short variant in a tuple.
    let short = let_tuple(|tys, _| {
        let v = e(E(), ExprKind::Variant { ty: TypeId(0), tag: 1, fields: vec![int(IntKind::U8, 3)] });
        tuple(tys, vec![int(IntKind::I32, 1), v])
    });
    assert!(
        short.contains("memset(&p.f1, 0, sizeof p.f1);")
            && short.contains("p.f1.tag = 1;")
            && short.contains("p.f1.u.v_B.f0 = ((uint8_t)3);"),
        "{short}"
    );
}

/// A place whose text checks its index is named once before it is written
/// in its parts: the check runs once.
#[test]
fn a_checked_place_built_in_its_parts_checks_once() {
    let u16t = Types::int(IntKind::U16);
    let c = body(&[&[u16t, u16t, u16t], &[Types::U32]], |tys| {
        let arr = tys.intern(TyKind::Array(E(), 4));
        let v =
            e(E(), ExprKind::Variant { ty: TypeId(0), tag: 0, fields: (1..4).map(|v| int(IntKind::U16, v)).collect() });
        let at =
            Place::Index(Box::new(Place::Local(LocalId(2))), Box::new(local(3, Types::U32)), sp(), Bounds::Checked);
        let locals = vec![Local::value("es", arr), Local::value("i", Types::U32)];
        let es = st(StmtKind::Let(LocalId(2), e(arr, ExprKind::Unset)));
        let i = st(StmtKind::Let(LocalId(3), int(IntKind::U32, 2)));
        (locals, vec![es, i, st(StmtKind::Assign(at, v))])
    });
    assert_eq!(c.matches("onsa__idx(").count(), 1, "{c}");
    assert!(c.contains("(*onsa__t1).u.v_A.f2 = ((uint16_t)3);"), "{c}");
}
