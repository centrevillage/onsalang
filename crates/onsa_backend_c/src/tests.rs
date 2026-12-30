//! Unit tests on hand-built Core modules (T4-2 rules that need no source).

use onsa_core::*;
use onsa_diag::{FileId, Span};

use crate::EmitOptions;
use crate::emit::{c_string, f32_lit, f64_lit, int_lit};
use crate::names::{Names, Scope};
use onsa_core::values::{ValueNode::Scalar, Values};

/// Complete the graph and target placement of hand-built modules.
fn emit(
    m: &Module,
    ids: &[u32],
    panic: crate::PanicMode,
    opts: &EmitOptions,
) -> Result<crate::CUnit, Vec<onsa_diag::Diagnostic>> {
    let mut m = m.clone();
    m.written = (0..m.fns.len()).map(|i| (FnId(i as u32), WrittenFn::default())).collect();
    m.graph = ItemGraph::of(&m);
    // The shared table in tys() reserves E even when a test never uses it.
    if m.types.is_empty() && m.tys.kinds().contains(&TyKind::Enum(TypeId(0))) {
        m.types.push(enum_e());
    }
    m.fill_all_facts();
    target::place_module(&mut m, &Default::default());
    // Hand-built Core has no source. Give its exports explicit ids as lowering does.
    m.exports.fns = ids.iter().map(|&i| (DefId(i), FnId(i), m.fns[i as usize].span)).collect();
    crate::emit(&m, &opts.plan(&m, panic, false), opts)
}

mod build_tests;
mod exits_tests;
mod fn_value_tests;
mod names_tests;
mod narrow_tests;
mod pick_tests;
mod relax_tests;

/// The types of these modules, in one table each of them starts from: `E`
/// (`TypeId(0)`), `(Bool, I32)`, `[F32; 4]`, `Buf[F32]`.
fn tys() -> (Types, [CTy; 4]) {
    let mut t = Types::default();
    let f32t = Types::float(FloatKind::F32);
    let kinds = [
        TyKind::Enum(TypeId(0)),
        TyKind::Tuple(Box::new([Types::BOOL, Types::int(IntKind::I32)])),
        TyKind::Array(f32t, 4),
        TyKind::Buf(f32t),
    ];
    let ids = kinds.map(|k| t.intern(k));
    (t, ids)
}

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn e(ty: CTy, kind: ExprKind) -> Expr {
    Expr::new(ty, sp(), kind)
}

fn lit_f32(x: f32) -> Expr {
    e(Types::float(FloatKind::F32), ExprKind::Lit(Lit::F32(x)))
}

fn lit_i32(x: i128) -> Expr {
    e(Types::int(IntKind::I32), ExprKind::Lit(Lit::Int(x)))
}

fn local(l: u32, ty: CTy) -> Expr {
    e(ty, ExprKind::Local(LocalId(l)))
}

fn binary(op: BinOp, overflow: Overflow, ty: CTy, a: Expr, b: Expr) -> Expr {
    e(ty, ExprKind::Binary { op, overflow, lhs: Box::new(a), rhs: Box::new(b) })
}

/// A module with one exported function `m.f(x: T, y: T) -> T { body }`.
fn one_fn(ty: CTy, body: Expr, extra_types: Vec<TypeDef>) -> Module {
    Module {
        tys: tys().0,
        types: extra_types,
        consts: Vec::new(),
        values: Default::default(),
        exports: Default::default(),
        const_ids: Default::default(),
        type_decls: Default::default(),
        probe_start: Default::default(),
        repr_c: Default::default(),
        std_events: Default::default(),
        type_args: Default::default(),
        written: Default::default(),
        field_spans: Default::default(),
        given: Default::default(),
        fns: vec![FnDef {
            env: 0,
            wrapper: false,
            name: "m.f".into(),
            params: vec![
                Param { local: LocalId(0), mode: Mode::Borrow, ty },
                Param { local: LocalId(1), mode: Mode::Borrow, ty },
            ],
            ret: ty,
            sret: false,
            rt: true,
            locals: vec![Local::value("x", ty), Local::value("y", ty)],
            body: Some(Block { stmts: Vec::new(), value: Some(Box::new(body)) }),
            span: sp(),
            fp_relaxed: false,
            test: None,
            decl: None,
            hoisted: Vec::new(),
            ret_local: None,
            reuse: None,
            homes: Vec::new(),
            no_fill: Vec::new(),
        }],
        messages: Vec::new(),
        flows: Vec::new(),
        graph: Default::default(),
        soft: Default::default(),
        moves: Vec::new(),
        move_calls: Vec::new(),
        copy_why: Default::default(),
        old_reads: Default::default(),
        pending_save: false,
        layout: None,
        facts: Default::default(),
        writes: Default::default(),
        form: verify::Form::Normal,
    }
}

fn emit_fn(m: &Module) -> String {
    let opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    emit(m, &[0], Default::default(), &opts).unwrap_or_else(|d| panic!("{d:?}")).source
}

fn names(m: &Module) -> Names<'_> {
    let opts = EmitOptions::default();
    let plan = opts.plan(m, Default::default(), false);
    Names::new(m, &plan, &Reach::default(), &Default::default(), &[])
}

#[test]
fn names_are_mangled() {
    let mut scope = Scope::default();
    let mut ident = |s: &str| scope.local(s, &Scope::default());
    assert_eq!(ident("dsp.voice.State"), "dsp__voice__State");
    assert_eq!(ident("clamp__F32"), "clamp__F32");
    assert_eq!(ident("__eq.Option__U8"), "g__eq__Option__U8");
    assert_eq!(ident("vdelay_0.buf"), "vdelay_0__buf");
    // §11.6: the `.` of the names of the state is `__`, so the paths of
    // the processor and the names of a user stay apart.
    assert_eq!(ident("a.prev_0"), "a__prev_0");
    assert_eq!(ident("a_prev_0"), "a_prev_0");
    assert_eq!(ident("_out.lp_0"), "g_out__lp_0");
    assert_eq!(ident("onsa_x"), "gonsa_x");
    assert_eq!(ident("_poisoned"), "g_poisoned");
    assert_eq!(ident("y1@7"), "y1_7");
    assert_eq!(ident("a._hoist_0"), "a___hoist_0");
    assert_eq!(ident("a_.hoist_0"), "a___hoist_0__1");
    assert_eq!(ident("float"), "float__1");
    assert_eq!(ident("_x"), "g_x");
    assert_eq!(ident("onsa_t1"), "gonsa_t1");
}

#[test]
fn literals_round_trip() {
    assert_eq!(f32_lit(std::f32::consts::PI), "0x1.921fb6p+1f");
    assert_eq!(f32_lit(1.0), "0x1p+0f");
    assert_eq!(f32_lit(1e-7), "0x1.ad7f2ap-24f");
    assert_eq!(f32_lit(f32::from_bits(1)), "0x0.000002p-126f");
    assert_eq!(f32_lit(f32::MAX), "0x1.fffffep+127f");
    assert_eq!(f64_lit(-0.0), "(-0x0p+0)");
    assert_eq!(f64_lit(-f64::from_bits(1)), "(-0x0.0000000000001p-1022)");
    assert_eq!(f64_lit(f64::MIN_POSITIVE), "0x1p-1022");
    assert_eq!(f64_lit(f64::NEG_INFINITY), "(-INFINITY)");
    assert_eq!(f32_lit(f32::NAN), "NAN");
    assert_eq!(f32_lit(f32::INFINITY), "INFINITY");
    assert_eq!(f64_lit(2.5e-3), "0x1.47ae147ae147bp-9");
    assert_eq!(int_lit(IntKind::I32, i32::MIN as i128), "INT32_MIN");
    assert_eq!(int_lit(IntKind::U64, 7), "UINT64_C(7)");
    assert_eq!(int_lit(IntKind::I8, -5), "((int8_t)-5)");
    assert_eq!(c_string("a\"b\n"), "\"a\\\"b\\n\"");
}

/// R-366: no two `?` in a row reach C (`??/` is a trigraph under `-std=c11`),
/// and one alone stays as it is.
#[test]
fn a_string_holds_no_trigraph() {
    assert_eq!(c_string("a?b"), "\"a?b\"");
    assert_eq!(c_string("a ??/ b"), "\"a ?\\?/ b\"");
    assert_eq!(c_string("???"), "\"?\\?\\?\"");
    assert_eq!(c_string("? ?"), "\"? ?\"");
}

#[test]
fn f32_ops_are_wrapped_and_f64_are_not() {
    let f32t = Types::float(FloatKind::F32);
    let body = binary(
        BinOp::Mul,
        Overflow::Checked,
        f32t,
        binary(BinOp::Add, Overflow::Checked, f32t, local(0, f32t), local(1, f32t)),
        lit_f32(2.0),
    );
    let c = emit_fn(&one_fn(f32t, body, vec![]));
    assert!(c.contains("return (float)((float)(x + y) * 0x1p+1f);"), "{c}");
    let f64t = Types::float(FloatKind::F64);
    let body = binary(BinOp::Add, Overflow::Checked, f64t, local(0, f64t), local(1, f64t));
    let c = emit_fn(&one_fn(f64t, body, vec![]));
    assert!(c.contains("return (x + y);"), "{c}");
}

/// §15.5, S-157: check the selectors before the host preprocessor expands them.
#[test]
fn strict_ftz_selects_software_f64_operations() {
    use FloatKind::{F32, F64};
    use onsa_core::prim::Prim;

    let (f, d) = (Types::float(F32), Types::float(F64));
    let (x, y, z) = (|| local(0, d), || local(1, d), || local(2, f));
    let round = |from, to, expr| {
        let args = vec![Arg { mode: Mode::Borrow, expr }];
        e(Types::float(to), ExprKind::Prim { prim: Prim::FloatToFloat { from, to }, args })
    };
    let cmp = |op, a, b| e(Types::BOOL, ExprKind::Cmp { op, lhs: Box::new(a), rhs: Box::new(b) });
    let mut m = one_fn(d, e(d, ExprKind::Cast(Box::new(z()))), vec![]);
    m.fns[0].locals.push(Local::value("z", f));
    let stmts = &mut m.fns[0].body.as_mut().unwrap().stmts;
    let mut push = |kind| stmts.push(Stmt { span: sp(), kind });
    push(StmtKind::Let(LocalId(2), round(F64, F32, x())));
    push(StmtKind::If(cmp(CmpOp::Lt, x(), y()), Block::default(), Block::default()));
    push(StmtKind::Expr(cmp(CmpOp::Lt, z(), lit_f32(1.0))));
    for op in [CmpOp::Le, CmpOp::Gt, CmpOp::Ge, CmpOp::Eq, CmpOp::Ne] {
        push(StmtKind::Expr(cmp(op, x(), y())));
    }
    for op in [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div] {
        push(StmtKind::Expr(binary(op, Overflow::Checked, d, x(), y())));
        push(StmtKind::Expr(binary(op, Overflow::Checked, f, z(), z())));
    }
    for v in [round(F32, F64, z()), round(F32, F32, z()), round(F64, F64, y())] {
        push(StmtKind::Expr(v));
    }

    let strict = emit_fn(&m);
    for name in ["ONSA__F64_", "ONSA__D2F"] {
        assert!(!strict.contains(name), "{strict}");
    }
    let opts = EmitOptions { prefix: Some("t_".into()), fp_ftz: true, ..Default::default() };
    let c = emit(&m, &[0], Default::default(), &opts).unwrap().source;
    for op in ["ADD", "SUB", "MUL", "DIV"] {
        assert!(c.contains(&format!("ONSA__F64_{op}(x, y)")), "{c}");
    }
    for op in ["<", "<=", ">", ">=", "==", "!="] {
        assert!(c.contains(&format!("x {op} y")), "{c}");
    }
    // F32 to F64 stays plain C, as in strict (§15.5: the inputs are not zeroed).
    let widen =
        |s: &str| s.lines().filter(|l| l.contains("(double)z")).map(|l| l.trim().to_string()).collect::<Vec<_>>();
    assert_eq!(widen(&c), widen(&strict), "{c}");
    assert_eq!(widen(&c).len(), 2, "{c}");
    assert_eq!(c.matches("ONSA__F64_").count(), 4, "{c}");
    assert_eq!(c.matches("ONSA__D2F(").count(), 1, "{c}");
}

#[test]
fn deep_c_expressions_stay_within_bracket_limits() {
    use onsa_core::prim::{MathFn, Prim};

    fn check(name: &str, arg: CTy, body: Expr) {
        let ret = body.ty;
        let mut m = one_fn(arg, body, vec![]);
        m.fns[0].ret = ret;
        let c = emit_fn(&m);
        let (mut all, mut peak) = (0, 0);
        for line in c.lines() {
            let mut parens = 0;
            for ch in line.bytes() {
                match ch {
                    b'(' => parens += 1,
                    b')' => parens -= 1,
                    b'[' | b'{' => all += 1,
                    b']' | b'}' => all -= 1,
                    _ => continue,
                }
                peak = peak.max(parens);
                assert!(parens <= 32 + 3 && all + parens <= 200, "{name}: {line}");
            }
        }
        assert!(peak > 0 && c.contains("onsa__t"), "{name}: {c}");
    }

    onsa_diag::stack::run(|| {
        let (f, d, u) = (Types::float(FloatKind::F32), Types::float(FloatKind::F64), Types::U32);
        let x = || local(0, f);
        let bin = |op, a: Expr, b| binary(op, Overflow::Checked, a.ty, a, b);
        let cmp = |op, a, b| e(Types::BOOL, ExprKind::Cmp { op, lhs: Box::new(a), rhs: Box::new(b) });
        let lt = |v| cmp(CmpOp::Lt, x(), lit_f32(v));
        let cast = |v| e(d, ExprKind::Cast(Box::new(v)));
        let (mut neg, mut bits, mut sqrt, mut equal) = (x(), local(0, u), x(), lt(0.5));
        let (mut sum, mut right, mut casts) = (cast(x()), x(), x());
        for i in 0..100 {
            neg = e(f, ExprKind::Unary(UnOp::Neg, Box::new(bin(BinOp::Add, neg, x()))));
            let mask = bin(BinOp::BitXor, local(0, u), e(u, ExprKind::Lit(Lit::Int(i))));
            bits = bin(BinOp::BitAnd, mask, bits);
            let args = vec![Arg { mode: Mode::Borrow, expr: bin(BinOp::Add, sqrt, lit_f32(1.0)) }];
            sqrt = e(f, ExprKind::Prim { prim: Prim::Math(MathFn::Sqrt, FloatKind::F32), args });
            equal = cmp(CmpOp::Eq, equal, lt(i as f32 + 0.5));
            sum = bin(BinOp::Add, sum, cast(x()));
            right = bin(BinOp::Add, lit_f32(0.5), bin(BinOp::Mul, x(), right));
            casts = cast(casts);
        }
        check("neg", f, neg);
        check("bits", u, bits);
        check("sqrt", f, sqrt);
        check("cmp", f, equal);
        check("sum", f, sum);
        check("right", f, right);
        check("cast", f, casts);
    });
}

#[test]
fn deep_operands_stay_in_the_short_circuit_arm() {
    onsa_diag::stack::run(|| {
        let b = Types::BOOL;
        for (op, test) in [(LogicOp::And, "if (onsa__t2) {"), (LogicOp::Or, "if (!onsa__t2) {")] {
            let rhs = (0..33).fold(local(1, b), |v, _| e(b, ExprKind::Unary(UnOp::Not, Box::new(v))));
            let body = e(b, ExprKind::Logic { op, lhs: Box::new(local(0, b)), rhs: Box::new(rhs) });
            let c = emit_fn(&one_fn(b, body, vec![]));
            let (_, arm) = c.split_once(test).unwrap_or_else(|| panic!("{c}"));
            assert!(arm.trim_start().starts_with("const bool onsa__t1 = "), "{c}");
            assert_eq!(arm.matches("(!").count(), 33, "{c}");
        }
    });
}

#[test]
fn integer_overflow_modes_pick_helpers() {
    let i32t = Types::int(IntKind::I32);
    for (ov, helper) in [
        (Overflow::Checked, "onsa__add_i32(x, y, \"\", 0)"),
        (Overflow::Known, "onsa__wadd_i32(x, y)"),
        (Overflow::Wrap, "onsa__wadd_i32(x, y)"),
        (Overflow::Sat, "onsa__sadd_i32(x, y)"),
    ] {
        let body = binary(BinOp::Add, ov, i32t, local(0, i32t), local(1, i32t));
        let c = emit_fn(&one_fn(i32t, body, vec![]));
        assert!(c.contains(helper), "{ov:?}: {c}");
    }
    let body = binary(BinOp::Shl, Overflow::Checked, i32t, local(0, i32t), e(Types::U32, ExprKind::Lit(Lit::Int(3))));
    let c = emit_fn(&one_fn(i32t, body, vec![]));
    assert!(c.contains("onsa__shl_i32(x, UINT32_C(3), \"\", 0)"), "{c}");
    let body = binary(BinOp::Div, Overflow::Checked, i32t, local(0, i32t), lit_i32(2));
    let c = emit_fn(&one_fn(i32t, body, vec![]));
    assert!(c.contains("onsa__div_i32(x, INT32_C(2), \"\", 0)"), "{c}");
}

#[test]
fn array_wrappers_are_shared_and_enums_switch() {
    // enum E { A, B(I32) }; fn f(x: E, y: E) -> E { switch x { A => y, B => E.B(payload) } }
    let et = TypeDef {
        name: "m.E".into(),
        kind: TypeDefKind::Enum { variants: vec![("A".into(), vec![]), ("B".into(), vec![Types::int(IntKind::I32)])] },
    };
    let ety = tys().1[0];
    let payload = e(Types::int(IntKind::I32), ExprKind::Payload { base: Box::new(local(0, ety)), tag: 1, index: 0 });
    let body = e(
        ety,
        ExprKind::Switch {
            scrutinee: Box::new(local(0, ety)),
            arms: vec![
                (0, Block { stmts: vec![], value: Some(Box::new(local(1, ety))) }),
                (
                    1,
                    Block {
                        stmts: vec![],
                        value: Some(Box::new(e(
                            ety,
                            ExprKind::Variant { ty: TypeId(0), tag: 1, fields: vec![payload] },
                        ))),
                    },
                ),
            ],
            default: None,
        },
    );
    let m = one_fn(ety, body, vec![et]);
    // Exporting an enum-returning fn is unsupported; emit through a reachable internal fn instead.
    let opts = EmitOptions::default();
    let c = emit(&m, &[], Default::default(), &opts).unwrap().source;
    // Nothing reachable: no function emitted.
    assert!(!c.contains("m__f"), "{c}");
    // Reach it via an export of a scalar function that calls it.
    let mut m2 = m.clone();
    m2.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "m.g".into(),
        params: vec![],
        ret: Types::int(IntKind::I32),
        sret: false,
        rt: true,
        // The borrowed literals in a `let` each (N6).
        locals: ["v", "a", "b"].map(|n| Local::value(n, tys().1[0])).to_vec(),
        body: Some(Block {
            stmts: [
                (1, ExprKind::Variant { ty: TypeId(0), tag: 0, fields: vec![] }),
                (2, ExprKind::Variant { ty: TypeId(0), tag: 1, fields: vec![lit_i32(4)] }),
                (
                    0,
                    ExprKind::Call {
                        callee: Callee::Fn(FnId(0)),
                        args: [1, 2].map(|l| Arg { mode: Mode::Borrow, expr: local(l, tys().1[0]) }).to_vec(),
                    },
                ),
            ]
            .map(|(l, x)| Stmt { span: sp(), kind: StmtKind::Let(LocalId(l), e(tys().1[0], x)) })
            .to_vec(),
            value: Some(Box::new(e(Types::int(IntKind::I32), ExprKind::Tag(Box::new(local(0, tys().1[0])))))),
        }),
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
    let opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    let c = emit(&m2, &[1], Default::default(), &opts).unwrap_or_else(|d| panic!("{d:?}")).source;
    assert!(c.contains("typedef struct m__E { uint8_t tag; union { struct { int32_t f0; } v_B; } u; } m__E;"), "{c}");
    assert!(c.contains("if ((*x).tag == 0) {"), "{c}");
    // Every tag is covered: the last arm is the `else` (R-145, no `-Wsometimes-uninitialized`).
    assert!(c.contains("} else {\n    onsa__t1 = ((m__E){ .tag = 1,"), "{c}");
    assert!(!c.contains("else if ((*x).tag"), "{c}");
    assert!(c.contains(".u = { .v_B = { .f0 = (*x).u.v_B.f0 } }"), "{c}");
}

/// The API of an exported function is recorded as the header declares it
/// (`CUnit::fns`, plan D-15): the tools that call it read the names here.
#[test]
fn exported_functions_are_recorded() {
    let m = one_fn(Types::int(IntKind::I32), local(0, Types::int(IntKind::I32)), Vec::new());
    let opts = EmitOptions { package: "pk".into(), prefix: Some("vc_".into()), ..Default::default() };
    let unit = emit(&m, &[0], crate::PanicMode::Poison, &opts).unwrap_or_else(|d| panic!("{d:?}"));
    assert!(unit.source.contains("if (ONSA__SETJMP(onsa__jb))"), "{}", unit.source);
    assert_eq!(unit.fns.len(), 1);
    let f = &unit.fns[0];
    assert_eq!((f.fn_.as_str(), f.symbol.as_str(), f.header.as_str()), ("m.f", "vc_f", "vc_pk.h"));
    assert_eq!(f.ret.as_deref(), Some("int32_t"));
    let params: Vec<(&str, &str, &str, crate::FnParamKind)> = f
        .params
        .iter()
        .map(|p| (p.field.name.as_str(), p.field.c_name.as_str(), p.field.c_type.as_str(), p.kind))
        .collect();
    assert_eq!(
        params,
        [("x", "x", "int32_t", crate::FnParamKind::Scalar), ("y", "y", "int32_t", crate::FnParamKind::Scalar)]
    );
    let header = &unit.headers.iter().find(|(n, _)| n == "vc_pk.h").expect("the header").1;
    assert!(header.contains("int vc_f(int32_t x, int32_t y, int32_t* out);"), "{header}");
    assert!(!header.contains("take_panic"), "{header}");
    let trap = emit(&m, &[0], crate::PanicMode::Trap, &opts).unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(trap.headers, unit.headers);
}

/// R-121 (1), S-95: a unit without exports reads no prefix (it has none):
/// no header of an export and no `<prefix>take_panic`, under `poison` too.
#[test]
fn a_unit_without_exports_reads_no_prefix() {
    let m = one_fn(Types::int(IntKind::I32), local(0, Types::int(IntKind::I32)), Vec::new());
    let opts = EmitOptions::default();
    assert_eq!(opts.prefix, None);
    let unit = emit(&m, &[], crate::PanicMode::Poison, &opts).unwrap_or_else(|d| panic!("{d:?}"));
    assert!(unit.headers.is_empty(), "{:?}", unit.headers);
    assert!(!unit.source.contains("take_panic"), "{}", unit.source);
}

/// Each mode has one value of `panic`, the one its `#define` spells (K6 of
/// W4-18): the names and the modes of the table are paired right.
#[test]
fn each_panic_mode_has_one_name() {
    use crate::PanicMode;
    let modes: Vec<PanicMode> = PanicMode::NAMES.iter().map(|n| PanicMode::parse(n).unwrap()).collect();
    for (n, m) in PanicMode::NAMES.iter().zip(&modes) {
        assert_eq!(crate::panic_define(*m), format!("ONSA__PANIC_{}", n.to_uppercase()));
    }
    for m in [PanicMode::Poison, PanicMode::Trap, PanicMode::Reset, PanicMode::Halt] {
        // Exhaustive: a new mode is a compile error here until it is listed.
        match m {
            PanicMode::Poison | PanicMode::Trap | PanicMode::Reset | PanicMode::Halt => {}
        }
        assert_eq!(modes.iter().filter(|&&x| x == m).count(), 1, "{m:?}");
    }
    assert_eq!(PanicMode::parse("Poison"), None);
}

/// §9.2, R-107: disabling panic messages must also erase the runtime's literals.
#[test]
fn runtime_panic_literals_use_the_message_macro() {
    let header = crate::internal_header();
    let mut literals = header
        .split("onsa__panic(")
        .skip(1)
        .map(|args| args.split_once(',').unwrap().0.trim())
        .filter(|arg| arg.contains('"'))
        .peekable();
    assert!(literals.peek().is_some());
    for arg in literals {
        assert!(arg.starts_with("ONSA__MSG("), "unwrapped panic message: {arg}");
    }
}

/// The `onsa__panic` of `mode` in the runtime header: the text of its branch
/// of the `#if defined(ONSA__PANIC_POISON)` chain.
fn panic_branch(header: &str, mode: crate::PanicMode) -> &str {
    let start = |marker: &str| header.find(marker).unwrap_or_else(|| panic!("`{marker}` is not in onsa.h"));
    let (from, to) = match mode {
        crate::PanicMode::Poison => ("#if defined(ONSA__PANIC_POISON)", "#elif defined(ONSA__PANIC_RESET)"),
        crate::PanicMode::Reset => ("#elif defined(ONSA__PANIC_RESET)", "#elif defined(ONSA__PANIC_HALT)"),
        crate::PanicMode::Halt => ("#elif defined(ONSA__PANIC_HALT)", "#else /* ONSA__PANIC_TRAP (default) */"),
        crate::PanicMode::Trap => ("#else /* ONSA__PANIC_TRAP (default) */", "/* ---- bounds checks"),
    };
    let (a, b) = (start(from), start(to));
    assert!(a < b, "the branches of onsa__panic are out of order in onsa.h");
    &header[a..b]
}

/// R-10 (plan decision; the spec does not word it, W2-05/t): under
/// `panic = "trap"` / `"reset"` a checked operation is a comparison and a
/// branch to the trap or the reset hook. The generated C has no `setjmp`
/// machinery, the panic is the trap / the hook alone, and the checks of
/// `+ - *` are the compiler's overflow builtins followed by that branch.
#[test]
fn checks_under_trap_and_reset_are_a_compare_and_a_branch() {
    let i32t = Types::int(IntKind::I32);
    let body = binary(
        BinOp::Mul,
        Overflow::Checked,
        i32t,
        binary(BinOp::Add, Overflow::Checked, i32t, local(0, i32t), local(1, i32t)),
        local(1, i32t),
    );
    let m = one_fn(i32t, body, vec![]);
    let header = crate::internal_header();
    for (mode, define, panic_body) in [
        (crate::PanicMode::Trap, "#define ONSA__PANIC_TRAP", "__builtin_trap();"),
        (crate::PanicMode::Reset, "#define ONSA__PANIC_RESET", "onsa_reset_hook();"),
    ] {
        let opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
        let unit = emit(&m, &[0], mode, &opts).unwrap_or_else(|d| panic!("{d:?}"));
        assert!(unit.source.contains(define), "{mode:?}: {}", unit.source);
        assert!(unit.source.contains("onsa__mul_i32(onsa__add_i32(x, y, \"\", 0), y, \"\", 0)"), "{}", unit.source);
        for (name, text) in std::iter::once(("the source", unit.source.as_str()))
            .chain(unit.headers.iter().map(|(n, t)| (n.as_str(), t.as_str())))
        {
            for word in ["setjmp", "longjmp", "ONSA__SETJMP", "ONSA__LONGJMP", "jmp_buf", "onsa__current_jmp"] {
                assert!(!text.contains(word), "{mode:?}: `{word}` in {name}:\n{text}");
            }
        }
        assert_eq!(unit.internal_header, header);
        assert_eq!(unit.runtime_header, crate::PUBLIC_HEADER);
        let branch = panic_branch(&header, mode);
        assert!(branch.contains(panic_body), "{mode:?}:\n{branch}");
        for word in ["setjmp", "longjmp", "ONSA__SETJMP", "ONSA__LONGJMP", "onsa__current_jmp"] {
            assert!(!branch.contains(word), "{mode:?}: `{word}` in its onsa__panic:\n{branch}");
        }
    }
    // The setjmp machinery is the poison branch's alone.
    let poison = panic_branch(&header, crate::PanicMode::Poison);
    assert_eq!(header.matches("#include <setjmp.h>").count(), 1);
    assert!(poison.contains("#include <setjmp.h>"), "{poison}");
    assert_eq!(header.matches("#include <pthread.h>").count(), 1);
    assert!(poison.contains("#include <pthread.h>"), "{poison}");
    assert!(poison.contains("jmp_buf* onsa__target = onsa__jmp_get();"), "{poison}");
    assert_eq!(header.matches("ONSA__LONGJMP(").count(), 1);
    assert!(poison.contains("ONSA__LONGJMP(*onsa__target, 1)"), "{poison}");
    // The checks: the builtins, and a branch to onsa__panic on their result.
    for (op, builtin) in [("cadd", "add"), ("csub", "sub"), ("cmul", "mul")] {
        let check = format!(
            "ONSA__INLINE bool onsa__{op}_##N(T a, T b, T* r) {{ return !__builtin_{builtin}_overflow(a, b, r); }}"
        );
        assert!(header.contains(&check), "no `{check}` in onsa__runtime.h");
        assert!(header.contains(&format!("if (!onsa__{op}_##N(a, b, &r)) onsa__panic(")), "the panic of {op}");
    }
    // Every integer type takes the builtins when the compiler has them: the
    // branch defines the checks once, for every width.
    let builtins = &header[header.find("#if ONSA__HAS_BUILTIN_OVERFLOW").expect("the builtin branch")..];
    let builtins = &builtins[..builtins.find("#else").expect("its end")];
    assert!(builtins.contains("#define ONSA__INT_CHECKED(N, T, UT, BITS, MIN, MAX, SIGNED, MAXP1)"), "{builtins}");
    assert!(!builtins.contains("ONSA__INT_CHECKED_"), "{builtins}");
    assert!(header.contains("ONSA__INT_TYPES(ONSA__INT_CHECKED)"), "every type of the table");
}

/// Plan D-15, S-106: the bits `to_bits()` gives for a NaN are written into
/// `onsa__runtime.h` from onsa_core's constants, the ones the interpreter reads.
#[test]
fn the_runtime_header_takes_the_nan_bits_from_core() {
    use onsa_core::prim::{NAN_BITS_F32, NAN_BITS_F64};
    assert_eq!(crate::INTERNAL_HEADER_SOURCE.matches(crate::CONSTANTS_MARKER).count(), 1);
    assert_eq!(crate::occurrences(crate::INTERNAL_HEADER_SOURCE, crate::CONSTANTS_MARKER), 1);
    assert_eq!(crate::occurrences("ab ab aab", "ab"), 3);
    assert_eq!(crate::occurrences("aaa", "aa"), 1);
    let header = crate::internal_header();
    assert!(!header.contains(crate::CONSTANTS_MARKER), "the marker is left in onsa__runtime.h");
    assert!(!crate::PUBLIC_HEADER.contains("ONSA__NAN_BITS"), "the constants are the runtime's, not the host's");
    let value = |name: &str, wrap: &str| -> u64 {
        let line = header
            .lines()
            .find(|l| l.starts_with(&format!("#define {name} ")))
            .unwrap_or_else(|| panic!("no `#define {name}` in onsa.h"));
        let v = line[format!("#define {name} ").len()..].trim();
        let hex = v.strip_prefix(&format!("{wrap}(0x")).and_then(|h| h.strip_suffix(')')).unwrap_or(v);
        u64::from_str_radix(hex, 16).unwrap_or_else(|e| panic!("`{line}`: {e}"))
    };
    assert_eq!(value("ONSA__NAN_BITS_F32", "UINT32_C"), u64::from(NAN_BITS_F32));
    assert_eq!(value("ONSA__NAN_BITS_F64", "UINT64_C"), NAN_BITS_F64);
    // The definitions come before onsa.h's check of them and its use of them.
    let defined = header.find("#define ONSA__NAN_BITS_F32").expect("the definition");
    assert!(defined < header.find("#if !defined(ONSA__NAN_BITS_F32)").expect("the check"));
    assert!(defined < header.find("return ONSA__NAN_BITS_F32;").expect("the use"));
}

/// R-11, R-145: `narrow_parts` is the runtime's check for the pair of types, with
/// the signs of both (a signed lower bound converted to unsigned made every
/// value fall outside, R-11); the generated function compares no limit itself
/// (no `-Wsign-compare` or `-Wtype-limits`, R-145).
#[test]
fn narrow_unsigned_compares_the_upper_bound_alone() {
    let parts = tys().1[1];
    for (from, fits, define) in [
        (
            IntKind::U32,
            "bool onsa__t2 = onsa__narrow_u32_i32(x, &onsa__t1);",
            "ONSA__DEFINE_NARROW(u32, uint32_t, 0, i32, int32_t, 1)",
        ),
        (
            IntKind::U64,
            "bool onsa__t2 = onsa__narrow_u64_i32(x, &onsa__t1);",
            "ONSA__DEFINE_NARROW(u64, uint64_t, 0, i32, int32_t, 1)",
        ),
        (
            IntKind::I64,
            "bool onsa__t2 = onsa__narrow_i64_i32(x, &onsa__t1);",
            "ONSA__DEFINE_NARROW(i64, int64_t, 1, i32, int32_t, 1)",
        ),
    ] {
        let narrow = e(
            parts,
            ExprKind::Prim {
                prim: onsa_core::prim::Prim::NarrowParts { from, to: IntKind::I32 },
                args: vec![Arg { mode: Mode::Borrow, expr: local(0, Types::int(from)) }],
            },
        );
        let m = Module {
            tys: tys().0,
            types: Vec::new(),
            consts: Vec::new(),
            values: Default::default(),
            exports: Default::default(),
            const_ids: Default::default(),
            type_decls: Default::default(),
            probe_start: Default::default(),
            repr_c: Default::default(),
            std_events: Default::default(),
            type_args: Default::default(),
            written: Default::default(),
            field_spans: Default::default(),
            given: Default::default(),
            fns: vec![FnDef {
                env: 0,
                wrapper: false,
                name: "m.f".into(),
                params: vec![Param { local: LocalId(0), mode: Mode::Borrow, ty: Types::int(from) }],
                ret: Types::int(IntKind::I32),
                sret: false,
                rt: true,
                locals: vec![Local::value("x", Types::int(from)), Local::value("v", parts)],
                body: Some(Block {
                    stmts: vec![Stmt { span: sp(), kind: StmtKind::Let(LocalId(1), narrow) }],
                    value: Some(Box::new(e(
                        Types::int(IntKind::I32),
                        ExprKind::Field { base: Box::new(local(1, parts)), index: 1 },
                    ))),
                }),
                span: sp(),
                fp_relaxed: false,
                test: None,
                decl: None,
                hoisted: Vec::new(),
                ret_local: None,
                reuse: None,
                homes: Vec::new(),
                no_fill: Vec::new(),
            }],
            messages: Vec::new(),
            flows: Vec::new(),
            graph: Default::default(),
            soft: Default::default(),
            moves: Vec::new(),
            move_calls: Vec::new(),
            copy_why: Default::default(),
            old_reads: Default::default(),
            pending_save: false,
            layout: None,
            facts: Default::default(),
            writes: Default::default(),
            form: verify::Form::Normal,
        };
        let c = emit_fn(&m);
        assert!(c.contains(fits), "{from:?}: {c}");
        assert_eq!(c.matches(define).count(), 1, "{from:?}: {c}");
        assert!(!c.contains("INT32_MIN") && !c.contains("INT32_MAX"), "{from:?}: {c}");
    }
    // The runtime's test of an unsigned value for a signed type is below 2^(bits - 1): no signed limit.
    let h = crate::internal_header();
    let test = h.lines().find(|l| l.starts_with("#define ONSA__NARROW_TEST_01")).expect("the test of the pair");
    assert!(!test.contains("MIN") && !test.contains("MAX"), "{test}");
}

/// A hoisted local (R-481, `FnDef::hoisted`) is declared after the parameters
/// with no value, and its `let` in the arm assigns it; the NRVO local of the
/// same function is still built in `*out`.
#[test]
fn a_hoisted_local_is_declared_at_the_head_and_its_let_assigns_it() {
    let f32t = Types::float(FloatKind::F32);
    let arr = tys().1[2];
    let st = |kind: StmtKind| Stmt { span: sp(), kind };
    // g(c, y) -> [F32; 4] { let r = [y; 4]; if c { let t = y; r[0] = t }; r }
    let first = Place::Index(
        Box::new(Place::Local(LocalId(2))),
        Box::new(e(Types::U32, ExprKind::Lit(Lit::Int(0)))),
        sp(),
        Bounds::Checked,
    );
    let arm = Block {
        stmts: vec![st(StmtKind::Let(LocalId(3), local(1, f32t))), st(StmtKind::Assign(first, local(3, f32t)))],
        value: None,
    };
    let g = FnDef {
        env: 0,
        wrapper: false,
        name: "m.g".into(),
        params: vec![
            Param { local: LocalId(0), mode: Mode::Borrow, ty: Types::BOOL },
            Param { local: LocalId(1), mode: Mode::Borrow, ty: f32t },
        ],
        ret: arr,
        sret: true,
        rt: true,
        locals: vec![
            Local::value("c", Types::BOOL),
            Local::value("y", f32t),
            Local::value("r", arr),
            Local::value("t", f32t),
        ],
        body: Some(Block {
            stmts: vec![
                st(StmtKind::Let(LocalId(2), e(arr, ExprKind::Repeat { elem: Box::new(local(1, f32t)), n: 4 }))),
                st(StmtKind::If(local(0, Types::BOOL), arm, Block::default())),
            ],
            value: Some(Box::new(local(2, arr))),
        }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: vec![LocalId(3)],
        ret_local: Some(ResultLocal { local: LocalId(2), by: ResultBy::Let }),
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    };
    // f(c, y) -> F32 { let a = g(c, y); a[0] }
    let call = ExprKind::Call {
        callee: Callee::Fn(FnId(1)),
        args: vec![
            Arg { mode: Mode::Borrow, expr: local(0, Types::BOOL) },
            Arg { mode: Mode::Borrow, expr: local(1, f32t) },
        ],
    };
    let index = ExprKind::Index {
        base: Box::new(local(2, arr)),
        index: Box::new(e(Types::U32, ExprKind::Lit(Lit::Int(0)))),
        bounds: Bounds::Checked,
    };
    let mut f = g.clone();
    f.name = "m.f".into();
    f.ret = f32t;
    (f.sret, f.ret_local) = (false, None);
    f.locals.truncate(2);
    f.locals.push(Local::value("a", arr));
    f.body =
        Some(Block { stmts: vec![st(StmtKind::Let(LocalId(2), e(arr, call)))], value: Some(Box::new(e(f32t, index))) });
    f.hoisted = Vec::new();
    let m = Module { tys: tys().0, fns: vec![f, g], form: verify::Form::Normal, ..Module::default() };
    let c = emit_fn(&m);
    let head = c.lines().find(|l| l.contains("void m__g(") && l.ends_with('{')).expect("g");
    let body = &c[c.find(head).unwrap() + head.len() - 1..];
    let body = &body[..body.find("\n}\n").unwrap()];
    assert!(body.starts_with("{\n  float t;\n"), "{body}");
    assert!(body.contains("if (c) {\n    t = y;\n"), "{body}");
    assert!(!body.contains("float t ="), "{body}");
    assert!(body.contains("(*out).a[") && !body.contains("onsa__arr_f32_4 r"), "the NRVO local is `*out`: {body}");
    // A tail that moves the local is the same NRVO (W8-04 U3-1, `Expr::read_place`).
    let mut moved = m.clone();
    let tail = e(arr, ExprKind::Move(Place::Local(LocalId(2))));
    moved.fns[1].body.as_mut().expect("g").value = Some(Box::new(tail));
    let c = emit_fn(&moved);
    assert!(c.contains("(*out).a[") && !c.contains("onsa__arr_f32_4 r"), "the NRVO of a `Move`: {c}");
    // A hoisted `Buf` is not supported at the head either (D-08).
    let mut m = m;
    m.fns[1].locals[3].ty = tys().1[3];
    let opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    let Err(d) = emit(&m, &[0], Default::default(), &opts) else { panic!("a hoisted Buf is unsupported") };
    assert!(d.iter().any(|d| d.code == onsa_diag::Code::E0200), "{d:?}");
}

/// The C name of a local is not one already used, a parameter `t__1` too: the
/// second hoisted `t` (local 3) is not `t__1`.
#[test]
fn a_renamed_local_does_not_take_the_name_of_a_parameter() {
    let f32t = Types::float(FloatKind::F32);
    let st = |kind: StmtKind| Stmt { span: sp(), kind };
    let arm = |l: u32| Block { stmts: vec![st(StmtKind::Let(LocalId(l), local(0, f32t)))], value: None };
    let names = ["t__1", "c", "t", "t"];
    let tys = [f32t, Types::BOOL, f32t, f32t];
    let mut m = one_fn(f32t, local(0, f32t), Vec::new());
    let f = &mut m.fns[0];
    f.params[1] = Param { local: LocalId(1), mode: Mode::Borrow, ty: Types::BOOL };
    f.locals = names.iter().zip(&tys).map(|(n, t)| Local::value(*n, *t)).collect();
    f.body.as_mut().unwrap().stmts = vec![st(StmtKind::If(local(1, Types::BOOL), arm(2), arm(3)))];
    f.hoisted = vec![LocalId(2), LocalId(3)];
    let c = emit_fn(&m);
    assert!(c.contains("(float t__1, bool c) {\n  float t;\n  float t__2;\n"), "{c}");
    assert!(c.contains("t = t__1;") && c.contains("t__2 = t__1;"), "{c}");
}

#[test]
fn value_init_requires_a_recorded_value() {
    let ty = Types::int(IntKind::I32);
    let mut m = one_fn(ty, e(ty, ExprKind::Const(ConstId(0))), vec![]);
    let at = Span::new(FileId(0), 7, 9);
    let init = Expr::new(ty, at, ExprKind::Lit(Lit::Int(5)));
    m.consts.push(ConstDef::new("m.C".into(), ty, at, DefId(0), ConstInit::Expr(init)));
    let err = std::panic::catch_unwind(|| emit_fn(&m)).expect_err("an internal error");
    let bug = err.downcast::<onsa_diag::internal::InternalBug>().expect("an internal error");
    assert_eq!(bug.span, Some(at));
}

/// A literal tree different from the recorded value must have no effect.
#[test]
fn value_init_negative_integer() {
    let ty = Types::int(IntKind::I32);
    let mut m = one_fn(ty, e(ty, ExprKind::Const(ConstId(0))), vec![]);
    let mut values = Values::default();
    let value = values.intern(&m, ty, Scalar((-5i32) as u32 as u64));
    m.values = values;
    m.consts.push(ConstDef::new("m.C".into(), ty, sp(), DefId(0), ConstInit::Expr(lit_i32(5))));
    m.settle(ConstId(0), Outcome::Value(value));
    let c = emit_fn(&m);
    assert!(c.contains("static const int32_t m__C = INT32_C(-5);"), "{c}");
}

/// §12.4: only a selected section separates equal values, and only for aggregates.
#[test]
fn hot_section_groups_by_placement() {
    let f = Types::float(FloatKind::F32);
    let array = tys().1[2];
    let mut m = one_fn(f, local(0, f), vec![]);
    let mut values = Values::default();
    let x = values.intern(&m, f, Scalar(0));
    let table = values.intern(&m, array, values::ValueNode::Repeat(x, 4));
    for (i, (ty, v)) in [(array, table), (array, table), (array, table), (f, x), (f, x)].into_iter().enumerate() {
        let id = ConstId(i as u32);
        let mut def = ConstDef::new(format!("m.K{i}"), ty, sp(), DefId(id.0), ConstInit::Expr(lit_f32(0.0)));
        def.hot = i != 1 && i != 4;
        m.consts.push(def);
        m.settle(id, Outcome::Value(v));
        let fun = &mut m.fns[0];
        let l = LocalId(fun.locals.len() as u32);
        fun.locals.push(Local::value(format!("v{i}"), ty));
        let kind = StmtKind::Let(l, e(ty, ExprKind::Const(id)));
        fun.body.as_mut().unwrap().stmts.push(Stmt { span: sp(), kind });
    }
    m.values = values;
    let mut opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    let default = emit(&m, &[0], Default::default(), &opts).unwrap();
    assert!(!default.source.contains("m__K1"));
    opts.hot_section = Some(".data".into());
    let c = emit(&m, &[0], Default::default(), &opts).unwrap().source;
    assert_eq!(c.matches("static __attribute__((section(\".data\")))").count(), 1);
    assert!(c.lines().any(|l| l.starts_with("static const ") && l.contains(" m__K1 = ")));
    assert!(c.contains("static const float m__K3 = 0;"));
    assert!(!c.contains("m__K2") && !c.contains("m__K4"));
    assert_eq!(body_of_f(&c).matches("m__K0").count(), 2);
    assert_eq!(body_of_f(&c).matches("m__K1").count(), 1);
    m.consts.iter_mut().for_each(|d| d.hot = false);
    assert_eq!(emit(&m, &[0], Default::default(), &opts).unwrap(), default);
}

#[test]
fn value_init_groups_only_written_names_by_typed_root() {
    let f = Types::float(FloatKind::F32);
    let mut m = one_fn(f, local(0, f), vec![]);
    let mut values = Values::default();
    let mut stmts = vec![];
    for (i, (ty, bits)) in [(f, 0), (f, 0), (f, 0), (f, 1 << 31), (Types::U32, 0)].into_iter().enumerate() {
        let value = values.intern(&m, ty, Scalar(bits));
        let init = e(ty, ExprKind::Lit(Lit::Int(0)));
        m.consts.push(ConstDef::new(format!("m.K{i}"), ty, sp(), DefId(i as u32), ConstInit::Expr(init)));
        m.settle(ConstId(i as u32), Outcome::Value(value));
        let read = e(ty, ExprKind::Const(ConstId(i as u32)));
        let kind = if i == 0 {
            // Reachable but never named by the emitted body (R-596).
            StmtKind::Expr(read)
        } else {
            let l = LocalId(m.fns[0].locals.len() as u32);
            m.fns[0].locals.push(Local::value(format!("v{i}"), ty));
            StmtKind::Let(l, read)
        };
        stmts.push(Stmt { span: sp(), kind });
    }
    stmts.reverse();
    m.fns[0].body.as_mut().unwrap().stmts = stmts;
    m.values = values;
    let c = emit_fn(&m);
    assert_eq!(
        c.lines().filter(|l| l.starts_with("static const ")).collect::<Vec<_>>(),
        ["static const float m__K1 = 0;", "static const float m__K3 = (-0x0p+0f);", "static const uint32_t m__K4 = 0;",]
    );
    assert_eq!(body_of_f(&c).matches("m__K1").count(), 2);
    assert!(!c.contains("m__K2") && !c.contains("m__K0"));
}

/// The reads are of each declaration (R-523): of one local bound in two
/// arms, as the lowering binds the local of a pattern in each arm, the arm
/// that reads it gets no `(void)`, the other does (`f(x, y) { if x < y { let
/// z = x; return z } else { let z = y }; let w = x; w }`).
#[test]
fn each_declaration_of_a_local_is_judged_read_or_not() {
    let i32t = Types::int(IntKind::I32);
    let st = |kind: StmtKind| Stmt { span: sp(), kind };
    let let_ = |l: u32, from: u32| st(StmtKind::Let(LocalId(l), local(from, i32t)));
    let then = Block { stmts: vec![let_(2, 0), st(StmtKind::Return(Some(local(2, i32t))))], value: None };
    let else_ = Block { stmts: vec![let_(2, 1)], value: None };
    let lt =
        e(Types::BOOL, ExprKind::Cmp { op: CmpOp::Lt, lhs: Box::new(local(0, i32t)), rhs: Box::new(local(1, i32t)) });
    let mut m = one_fn(i32t, local(3, i32t), Vec::new());
    let f = &mut m.fns[0];
    f.locals.extend([Local::value("z", i32t), Local::value("w", i32t)]);
    f.body.as_mut().unwrap().stmts = vec![st(StmtKind::If(lt, then, else_)), let_(3, 0)];
    let c = emit_fn(&m);
    assert!(c.contains("int32_t z = x;\n    return z;"), "{c}");
    assert!(c.contains("int32_t z__1 = y;\n    (void)z__1;"), "{c}");
    assert!(c.contains("int32_t w = x;") && !c.contains("(void)w;"), "{c}");
}

/// The root of the place an alias names is read (W8-04 U1): of `let z =
/// x; alias a = z; a`, `z` gets no `(void)`.
#[test]
fn the_root_of_the_place_of_an_alias_is_read() {
    let i32t = Types::int(IntKind::I32);
    let st = |kind: StmtKind| Stmt { span: sp(), kind };
    let mut m = one_fn(i32t, local(3, i32t), Vec::new());
    let f = &mut m.fns[0];
    let a = Local { kind: LocalKind::Alias { write: false }, ..Local::value("a", i32t) };
    f.locals.extend([Local::value("z", i32t), a]);
    let stmts =
        vec![st(StmtKind::Let(LocalId(2), local(0, i32t))), st(StmtKind::Alias(LocalId(3), Place::Local(LocalId(2))))];
    f.body.as_mut().unwrap().stmts = stmts;
    let c = emit_fn(&m);
    assert!(c.contains("int32_t z = x;") && !c.contains("(void)z;"), "{c}");
}

/// An assignment whose value is a form gives the place to each value of
/// the form, and where that value is the place itself it is read, not
/// written to itself (R-539, S-288): `x = if x < y { y } else { x }`.
#[test]
fn an_arm_that_is_the_place_assigned_is_read_only() {
    let i32t = Types::int(IntKind::I32);
    let arm = |l: u32| Block { stmts: Vec::new(), value: Some(Box::new(local(l, i32t))) };
    let lt =
        e(Types::BOOL, ExprKind::Cmp { op: CmpOp::Lt, lhs: Box::new(local(0, i32t)), rhs: Box::new(local(1, i32t)) });
    let value = e(i32t, ExprKind::IfExpr { cond: Box::new(lt), then: arm(1), else_: arm(0) });
    let mut m = one_fn(i32t, local(0, i32t), Vec::new());
    let f = &mut m.fns[0];
    f.body.as_mut().unwrap().stmts = vec![Stmt { span: sp(), kind: StmtKind::Assign(Place::Local(LocalId(0)), value) }];
    let c = emit_fn(&m);
    assert!(c.contains("x = y;\n  } else {\n    (void)x;\n  }"), "{c}");
    assert!(!c.contains("x = x;"), "{c}");
}

/// A block of a value at a root (the value of a `let`, of an assignment, of
/// a statement) is an internal error at its span: the normal form has none
/// (V-09), and the backend has no arm of it.
#[test]
fn a_block_at_a_root_is_an_internal_error() {
    let i32t = Types::int(IntKind::I32);
    let st = |kind: StmtKind| Stmt { span: sp(), kind };
    let at = Span::new(FileId(0), 7, 9);
    let block = || {
        let b = Block { stmts: vec![st(StmtKind::Expr(local(1, i32t)))], value: Some(Box::new(local(0, i32t))) };
        Expr::new(i32t, at, ExprKind::Block(b))
    };
    let roots = [
        StmtKind::Assign(Place::Local(LocalId(0)), block()),
        StmtKind::Let(LocalId(2), block()),
        StmtKind::Expr(block()),
    ];
    for root in roots {
        let mut m = one_fn(i32t, local(0, i32t), Vec::new());
        let f = &mut m.fns[0];
        f.locals.push(Local::value("z", i32t));
        f.body.as_mut().unwrap().stmts = vec![st(root)];
        let payload = std::panic::catch_unwind(|| emit_fn(&m)).expect_err("an internal error");
        let bug =
            payload.downcast::<onsa_diag::internal::InternalBug>().unwrap_or_else(|p| std::panic::resume_unwind(p));
        assert_eq!(bug.span, Some(at));
    }
}

/// An end of a `for` that is a local is written as it is (V-24: the body
/// does not write it), but an `inout` parameter, read through its pointer,
/// which a write of the body may alias for C, is read once into a
/// temporary (W8-03 U7b2/b M1: `i < (*n)` read it again each turn).
#[test]
fn an_end_of_a_for_is_a_local_as_it_is_and_an_inout_once() {
    let u32t = Types::U32;
    let lit0 = || e(u32t, ExprKind::Lit(Lit::Int(0)));
    let for_to = |hi: Expr| Stmt {
        span: sp(),
        kind: StmtKind::ForRange {
            local: LocalId(2),
            lo: lit0(),
            hi,
            body: Block { stmts: Vec::new(), value: None },
            inclusive: false,
        },
    };
    let c_of = |mode: Mode| {
        let mut m = one_fn(u32t, local(1, u32t), Vec::new());
        let f = &mut m.fns[0];
        f.params[0].mode = mode;
        f.locals.push(Local::value("i", u32t));
        f.body.as_mut().unwrap().stmts = vec![for_to(local(0, u32t))];
        emit_fn(&m)
    };
    let by_value = c_of(Mode::Borrow);
    assert!(by_value.contains("i < x;"), "{by_value}");
    let inout = c_of(Mode::Inout);
    assert!(inout.contains("uint32_t onsa__t1 = (*x);") && inout.contains("i < onsa__t1;"), "{inout}");
}

/// `m.f` of [`one_fn`] with `m.g(x: ty) -> ty { x }` beside it (`FnId(1)`),
/// and `call(a)` the call `m.g(a)`.
fn with_g(ty: CTy, body: Expr) -> (Module, impl Fn(Expr) -> Expr) {
    let mut m = one_fn(ty, body, vec![enum_e()]);
    let mut g = m.fns[0].clone();
    g.name = "m.g".into();
    g.params.truncate(1);
    g.locals.truncate(1);
    g.body = Some(Block { stmts: Vec::new(), value: Some(Box::new(local(0, ty))) });
    m.fns.push(g);
    let call = move |a: Expr| {
        e(ty, ExprKind::Call { callee: Callee::Fn(FnId(1)), args: vec![Arg { mode: Mode::Borrow, expr: a }] })
    };
    (m, call)
}

/// `enum E { A }`, the `TypeId(0)` of [`tys`], for a module the verifier reads.
fn enum_e() -> TypeDef {
    TypeDef { name: "m.E".into(), kind: TypeDefKind::Enum { variants: vec![("A".into(), vec![])] } }
}

/// The C of `m`, a Core of the normal form (checked first).
fn emit_normal(mut m: Module) -> String {
    m.facts = layout::Facts::default();
    m.fill_all_facts();
    verify::verify_form(&m, verify::Form::Normal).unwrap_or_else(|e| panic!("{e:?}"));
    emit_fn(&m)
}

/// The C of the body of `m.f` alone.
fn body_of_f(c: &str) -> &str {
    let head = |&(i, _): &(usize, &str)| c[i..].lines().next().is_some_and(|l| l.ends_with(") {"));
    let open = c.match_indices("m__f(").find(head).unwrap_or_else(|| panic!("{c}")).0;
    &c[open..open + c[open..].find("\n}\n").unwrap_or_else(|| panic!("{c}"))]
}

/// A call at a root is written there as it is (A1): the value of a `let`,
/// of an assignment to a local, to an element at a known index and to a
/// field, of a `return` and of the body, with no temporary.
#[test]
fn a_call_at_a_root_is_written_as_it_is() {
    let i32t = Types::int(IntKind::I32);
    let (mut m, call) = with_g(i32t, e(i32t, ExprKind::Lit(Lit::Int(0))));
    let arr = m.tys.intern(TyKind::Array(i32t, 4));
    let tup = tys().1[1];
    let st = |kind: StmtKind| Stmt { span: sp(), kind };
    let at = |l: u32| Box::new(Place::Local(LocalId(l)));
    let f = &mut m.fns[0];
    f.locals.extend([Local::value("a", i32t), Local::value("xs", arr), Local::value("p", tup)]);
    let back = Block { stmts: vec![st(StmtKind::Return(Some(call(local(1, i32t)))))], value: None };
    let lt = e(Types::BOOL, ExprKind::Cmp { op: CmpOp::Lt, lhs: Box::new(local(0, i32t)), rhs: Box::new(lit_i32(0)) });
    let body = f.body.as_mut().unwrap();
    body.stmts = vec![
        st(StmtKind::Let(LocalId(2), call(local(0, i32t)))),
        st(StmtKind::Assign(Place::Local(LocalId(2)), call(local(1, i32t)))),
        st(StmtKind::Let(LocalId(3), e(arr, ExprKind::Repeat { elem: Box::new(lit_i32(0)), n: 4 }))),
        st(StmtKind::Assign(
            Place::Index(at(3), Box::new(e(Types::U32, ExprKind::Lit(Lit::Int(2)))), sp(), Bounds::Known),
            call(local(2, i32t)),
        )),
        st(StmtKind::Let(
            LocalId(4),
            e(tup, ExprKind::Tuple(vec![e(Types::BOOL, ExprKind::Lit(Lit::Bool(false))), lit_i32(0)])),
        )),
        st(StmtKind::Assign(Place::Field(at(4), 1), call(local(2, i32t)))),
        st(StmtKind::If(lt, back, Block { stmts: Vec::new(), value: None })),
    ];
    body.value = Some(Box::new(call(local(2, i32t))));
    let c = emit_normal(m);
    let f = body_of_f(&c);
    for line in ["int32_t a = m__g(x);", "a = m__g(y);", "xs.a[UINT32_C(2)] = m__g(a);", "p.f1 = m__g(a);"] {
        assert!(f.contains(line), "{line}\n{c}");
    }
    assert!(f.contains("return m__g(y);") && f.contains("return m__g(a);"), "{c}");
    assert!(!f.contains("onsa__t1"), "{c}");
}

/// A `Let` of an `Unset` (V-27) declares its local with no initializer and
/// no `memset`, a scalar and an array alike.
#[test]
fn a_let_of_an_unset_declares_its_local_alone() {
    let i32t = Types::int(IntKind::I32);
    let (mut m, _) = with_g(i32t, lit_i32(0));
    let arr = m.tys.intern(TyKind::Array(i32t, 4));
    let st = |kind: StmtKind| Stmt { span: sp(), kind };
    let f = &mut m.fns[0];
    f.locals.extend([Local::value("a", i32t), Local::value("xs", arr)]);
    let two = || Box::new(e(Types::U32, ExprKind::Lit(Lit::Int(2))));
    let xs2 = Place::Index(Box::new(Place::Local(LocalId(3))), two(), sp(), Bounds::Known);
    let body = f.body.as_mut().unwrap();
    body.stmts = vec![
        st(StmtKind::Let(LocalId(2), e(i32t, ExprKind::Unset))),
        st(StmtKind::Assign(Place::Local(LocalId(2)), local(0, i32t))),
        st(StmtKind::Let(LocalId(3), e(arr, ExprKind::Unset))),
        st(StmtKind::Assign(xs2, local(2, i32t))),
    ];
    body.value =
        Some(Box::new(e(i32t, ExprKind::Index { base: Box::new(local(3, arr)), index: two(), bounds: Bounds::Known })));
    let c = emit_normal(m);
    let f = body_of_f(&c);
    let decls: Vec<_> =
        f.lines().map(str::trim).filter(|l| ["int32_t a;", "onsa__arr_i32_4 xs;"].contains(l)).collect();
    assert_eq!(decls.len(), 2, "{c}");
    assert!(!f.contains("memset") && !f.contains("a = 0") && f.contains("a = x;"), "{c}");
}

/// The element of a `Repeat` is evaluated once (§3.5): a local is written
/// as it is for each element, a call once into a temporary the elements read.
#[test]
fn the_element_of_a_repeat_is_evaluated_once() {
    let i32t = Types::int(IntKind::I32);
    let c_of = |n: u32, call_it: bool| {
        let (mut m, call) = with_g(i32t, lit_i32(0));
        let arr = m.tys.intern(TyKind::Array(i32t, n));
        let elem = if call_it { call(local(0, i32t)) } else { local(0, i32t) };
        let f = &mut m.fns[0];
        f.locals.push(Local::value("xs", arr));
        let repeat = e(arr, ExprKind::Repeat { elem: Box::new(elem), n });
        f.body.as_mut().unwrap().stmts = vec![Stmt { span: sp(), kind: StmtKind::Let(LocalId(2), repeat) }];
        let c = emit_normal(m);
        body_of_f(&c).to_string()
    };
    let loop_of_local = c_of(12, false);
    assert!(loop_of_local.contains("xs.a[onsa__i] = x;"), "{loop_of_local}");
    for n in [3, 12] {
        let f = c_of(n, true);
        assert_eq!(f.matches("m__g(").count(), 1, "{f}");
        assert!(f.contains("int32_t onsa__t1 = m__g(x);"), "{f}");
    }
    assert!(c_of(3, true).contains("{ onsa__t1, onsa__t1, onsa__t1 }"));
}

/// A short repeat uses a compound literal up to 4 KiB in total (R-708).
#[test]
fn a_short_repeat_over_the_byte_limit_fills_its_destination() {
    let c_of = |n| {
        let f32t = Types::float(FloatKind::F32);
        let mut m = one_fn(f32t, local(0, f32t), vec![enum_e()]);
        let row = m.tys.intern(TyKind::Array(f32t, n));
        let grid = m.tys.intern(TyKind::Array(row, 4));
        let elem = e(row, ExprKind::Repeat { elem: Box::new(local(0, f32t)), n });
        let repeat = e(grid, ExprKind::Repeat { elem: Box::new(elem), n: 4 });
        let f = &mut m.fns[0];
        f.locals.push(Local::value("g", grid));
        f.body.as_mut().unwrap().stmts = vec![Stmt { span: sp(), kind: StmtKind::Let(LocalId(2), repeat) }];
        body_of_f(&emit_normal(m)).to_string()
    };
    let large = c_of(1024);
    assert!(!large.contains("((onsa__arr_arr_f32_1024_4)") && large.contains("g.a[onsa__i] = onsa__t1;"), "{large}");
    let limit = c_of(256);
    assert!(limit.contains("((onsa__arr_arr_f32_256_4){ { onsa__t1, onsa__t1, onsa__t1, onsa__t1 } })"), "{limit}");
}

/// A primitive of `()` evaluated for its effects writes its own statement,
/// and nothing after it; one of a value is `(void)` of it.
#[test]
fn a_primitive_statement_of_unit_is_its_statement_alone() {
    let i32t = Types::int(IntKind::I32);
    let mut m = one_fn(i32t, local(1, i32t), vec![enum_e()]);
    let span = m.tys.intern(TyKind::Span(i32t));
    let f = &mut m.fns[0];
    f.params[0] = Param { local: LocalId(0), mode: Mode::Inout, ty: span };
    f.locals[0] = Local::value("s", span);
    let arg = |mode: Mode, expr: Expr| Arg { mode, expr };
    let fill = e(
        Types::UNIT,
        ExprKind::Prim {
            prim: prim::Prim::Fill,
            args: vec![arg(Mode::Inout, local(0, span)), arg(Mode::Borrow, local(1, i32t))],
        },
    );
    let abs = e(
        i32t,
        ExprKind::Prim { prim: prim::Prim::IntAbs(IntKind::I32), args: vec![arg(Mode::Borrow, local(1, i32t))] },
    );
    let st = |x: Expr| Stmt { span: sp(), kind: StmtKind::Expr(x) };
    f.body.as_mut().unwrap().stmts = vec![st(fill), st(abs)];
    let c = emit_normal(m);
    let f = body_of_f(&c);
    assert!(f.contains("onsa__fill_i32(s, y);") && !f.contains("onsa__unit"), "{c}");
    assert!(f.contains("(void)(onsa__abs_i32(y, "), "{c}");
}

/// A form or a block in a tree is an internal error at its span: the
/// normal form has them at a root only (V-09).
#[test]
fn a_form_in_a_tree_is_an_internal_error() {
    let i32t = Types::int(IntKind::I32);
    let arm = |x: Expr| Block { stmts: Vec::new(), value: Some(Box::new(x)) };
    let lt =
        || e(Types::BOOL, ExprKind::Cmp { op: CmpOp::Lt, lhs: Box::new(local(0, i32t)), rhs: Box::new(lit_i32(0)) });
    let at = Span::new(FileId(0), 7, 9);
    let forms = [
        (i32t, ExprKind::IfExpr { cond: Box::new(lt()), then: arm(local(0, i32t)), else_: arm(local(1, i32t)) }),
        (
            i32t,
            ExprKind::Switch {
                scrutinee: Box::new(local(0, i32t)),
                arms: vec![(0, arm(lit_i32(1)))],
                default: Some(arm(lit_i32(2))),
            },
        ),
        (i32t, ExprKind::Block(arm(local(1, i32t)))),
    ];
    for (ty, form) in forms {
        let tree = binary(BinOp::Add, Overflow::Wrap, i32t, local(0, i32t), Expr::new(ty, at, form));
        let m = one_fn(i32t, tree, Vec::new());
        let payload = std::panic::catch_unwind(|| emit_fn(&m)).expect_err("an internal error");
        let bug =
            payload.downcast::<onsa_diag::internal::InternalBug>().unwrap_or_else(|p| std::panic::resume_unwind(p));
        assert_eq!(bug.span, Some(at));
        assert!(bug.message.contains("a form in a tree (V-09)"), "{}", bug.message);
    }
}

/// A condition of an `if` has no parentheses around the whole of it
/// (R-142: `if ((a == b))` is clang's `-Wparentheses-equality`), and the
/// same form as a value has them: a comparison, a `&&`, a `!`, `is_nan`,
/// and a `Bool` read through the pointer of an `inout` parameter.
#[test]
fn a_condition_is_written_without_the_parentheses_of_its_value() {
    let i32t = Types::int(IntKind::I32);
    let f32t = Types::float(FloatKind::F32);
    let b = || local(2, Types::BOOL);
    let lt = || {
        e(Types::BOOL, ExprKind::Cmp { op: CmpOp::Lt, lhs: Box::new(local(0, i32t)), rhs: Box::new(local(1, i32t)) })
    };
    let and = e(Types::BOOL, ExprKind::Logic { op: LogicOp::And, lhs: Box::new(lt()), rhs: Box::new(b()) });
    let not = e(Types::BOOL, ExprKind::Unary(UnOp::Not, Box::new(b())));
    let nan = e(
        Types::BOOL,
        ExprKind::Prim {
            prim: prim::Prim::IsNan(FloatKind::F32),
            args: vec![Arg { mode: Mode::Borrow, expr: local(3, f32t) }],
        },
    );
    let cases = [(lt(), "x < y"), (and, "(x < y) && (*b)"), (not, "!(*b)"), (nan, "(bool)isnan(f)"), (b(), "*b")];
    for (cond, text) in cases {
        let mut m = one_fn(i32t, local(0, i32t), Vec::new());
        let f = &mut m.fns[0];
        f.params.push(Param { local: LocalId(2), mode: Mode::Inout, ty: Types::BOOL });
        f.params.push(Param { local: LocalId(3), mode: Mode::Borrow, ty: f32t });
        f.locals.extend([Local::value("b", Types::BOOL), Local::value("f", f32t), Local::value("c", Types::BOOL)]);
        let st = |kind: StmtKind| Stmt { span: sp(), kind };
        let back = Block { stmts: vec![st(StmtKind::Return(Some(local(1, i32t))))], value: None };
        let none = Block { stmts: Vec::new(), value: None };
        f.body.as_mut().unwrap().stmts =
            vec![st(StmtKind::Let(LocalId(4), cond.clone())), st(StmtKind::If(cond, back, none))];
        let c = emit_fn(&m);
        let body = body_of_f(&c);
        assert!(body.contains(&format!("if ({text}) {{")), "{text}\n{c}");
        assert!(body.contains(&format!("bool c = ({text});")), "{text}\n{c}");
    }
}

/// A field of a local reached through a pointer (an `inout` or a borrowed
/// parameter) is `p->f`, read and written; of a local of a value, `p.f`.
#[test]
fn a_field_through_the_pointer_of_a_local_is_an_arrow() {
    let i32t = Types::int(IntKind::I32);
    let tup = tys().1[1];
    let field = |l: u32| e(i32t, ExprKind::Field { base: Box::new(local(l, tup)), index: 1 });
    let st = |kind: StmtKind| Stmt { span: sp(), kind };
    let (mut m, _) = with_g(i32t, lit_i32(0));
    // `m.g(inout p: (Bool, I32), q: (Bool, I32)) -> I32 { p.1 = 3; p.1 +% q.1 }`.
    let g = &mut m.fns[1];
    g.params = vec![
        Param { local: LocalId(0), mode: Mode::Inout, ty: tup },
        Param { local: LocalId(1), mode: Mode::Move, ty: tup },
    ];
    g.locals = vec![Local::value("p", tup), Local::value("q", tup)];
    let assign = StmtKind::Assign(Place::Field(Box::new(Place::Local(LocalId(0))), 1), lit_i32(3));
    let sum = binary(BinOp::Add, Overflow::Wrap, i32t, field(0), field(1));
    g.body = Some(Block { stmts: vec![st(assign)], value: Some(Box::new(sum)) });
    // `m.f(x, y) { let t = (true, x); g(inout t, t) }`.
    let pair = e(tup, ExprKind::Tuple(vec![e(Types::BOOL, ExprKind::Lit(Lit::Bool(true))), local(0, i32t)]));
    let arg = |mode: Mode| Arg { mode, expr: local(2, tup) };
    let f = &mut m.fns[0];
    f.locals.push(Local::value("t", tup));
    let body = f.body.as_mut().unwrap();
    body.stmts = vec![st(StmtKind::Let(LocalId(2), pair))];
    body.value = Some(Box::new(e(
        i32t,
        ExprKind::Call { callee: Callee::Fn(FnId(1)), args: vec![arg(Mode::Inout), arg(Mode::Move)] },
    )));
    let c = emit_fn(&m);
    assert!(c.contains("p->f1 = INT32_C(3);"), "{c}");
    assert!(c.contains("onsa__wadd_i32(p->f1, q.f1)"), "{c}");
}

/// A comparison the types decide, left by the fold because an operand may
/// panic (R-541: `0 <= x + 1` of a `U32`), evaluates that operand and gives
/// the value the types decide, with no comparison a C compiler warns about
/// (`-Wtype-limits`): as a value, and as a condition.
#[test]
fn a_comparison_the_types_decide_evaluates_its_operands_alone() {
    let u32t = Types::U32;
    let lit = |v: i128| e(u32t, ExprKind::Lit(Lit::Int(v)));
    let plus1 = || binary(BinOp::Add, Overflow::Checked, u32t, local(0, u32t), lit(1));
    let cmp =
        |op: CmpOp, lhs: Expr, rhs: Expr| e(Types::BOOL, ExprKind::Cmp { op, lhs: Box::new(lhs), rhs: Box::new(rhs) });
    let add = "(void)(onsa__add_u32(x, UINT32_C(1), ";
    for (c, value) in [(cmp(CmpOp::Le, lit(0), plus1()), "true"), (cmp(CmpOp::Lt, plus1(), lit(0)), "false")] {
        let mut m = one_fn(u32t, c.clone(), Vec::new());
        let f = &mut m.fns[0];
        f.ret = Types::BOOL;
        let none = || Block { stmts: Vec::new(), value: None };
        f.body.as_mut().unwrap().stmts = vec![Stmt { span: sp(), kind: StmtKind::If(c, none(), none()) }];
        let out = emit_fn(&m);
        let body = body_of_f(&out);
        assert!(!body.contains("<"), "{out}");
        assert_eq!(body.matches(add).count(), 2, "{out}");
        assert!(body.contains(&format!("return ({add}")) && body.contains(&format!("), {value});")), "{out}");
        assert!(body.contains(&format!("if (({add}")), "{out}");
    }
}

/// A `switch` that writes no `if` of the tag (a default alone, one arm
/// and no default) evaluates its scrutinee once (R-559: a name of it is
/// used, its checks are made, §3.5); one of two arms reads it in its `if`.
#[test]
fn a_switch_of_no_comparison_evaluates_its_scrutinee() {
    let i32t = Types::int(IntKind::I32);
    let ety = tys().1[0];
    let arm = |n: i128| Block { stmts: Vec::new(), value: Some(Box::new(lit_i32(n))) };
    let forms =
        [(vec![], Some(arm(2)), true), (vec![(0, arm(1))], None, true), (vec![(0, arm(1))], Some(arm(2)), false)];
    for (arms, default, void) in forms {
        let switch = ExprKind::Switch { scrutinee: Box::new(local(2, ety)), arms, default };
        let mut m = one_fn(i32t, e(i32t, switch), vec![enum_e()]);
        let f = &mut m.fns[0];
        f.locals.push(Local::value("v", ety));
        let a = e(ety, ExprKind::Variant { ty: TypeId(0), tag: 0, fields: vec![] });
        f.body.as_mut().unwrap().stmts = vec![Stmt { span: sp(), kind: StmtKind::Let(LocalId(2), a) }];
        let c = emit_fn(&m);
        assert_eq!(body_of_f(&c).contains("(void)(v);"), void, "{c}");
    }
}

/// W8-07 U2: a `Build` (V-36), of no lowering yet, made by hand in the body
/// of `m.f` of `()`: a C loop of its variable whose element is assigned with
/// no check; of none, the initializer of an array of none; at a statement,
/// in a temporary; of an element of an aggregate by a call of `sret`, the
/// call writes it through its address.
#[test]
fn a_build_is_a_loop_that_makes_each_element_in_place() {
    let (_, [_, tup, arr4, _]) = tys();
    let f32t = Types::float(FloatKind::F32);
    let i32t = Types::int(IntKind::I32);
    let (mut m, _) = with_g(i32t, lit_i32(0));
    let (arr0, tups) = (m.tys.intern(TyKind::Array(f32t, 0)), m.tys.intern(TyKind::Array(tup, 2)));
    let pair = e(tup, ExprKind::Tuple(vec![e(Types::BOOL, ExprKind::Lit(Lit::Bool(true))), local(0, i32t)]));
    let g = &mut m.fns[1];
    (g.ret, g.sret, g.ret_local) = (tup, true, Some(ResultLocal { local: LocalId(1), by: ResultBy::Let }));
    g.locals.push(Local::value("__ret", tup));
    g.body = Some(Block {
        stmts: vec![Stmt { span: sp(), kind: StmtKind::Let(LocalId(1), pair) }],
        value: Some(Box::new(local(1, tup))),
    });
    let call =
        |a| e(tup, ExprKind::Call { callee: Callee::Fn(FnId(1)), args: vec![Arg { mode: Mode::Borrow, expr: a }] });
    let build = |ty, var: u32, n, value| {
        e(
            ty,
            ExprKind::Build {
                var: LocalId(var),
                n,
                body: Block { stmts: vec![], value: Some(Box::new(value)) },
                call: false,
            },
        )
    };
    let st = |kind: StmtKind| Stmt { span: sp(), kind };
    let f = &mut m.fns[0];
    f.ret = Types::UNIT;
    f.locals.extend((2..6).map(|i| Local::value(format!("v{i}"), Types::U32)));
    f.locals.extend([Local::value("xs", arr4), Local::value("zs", arr0), Local::value("ps", tups)]);
    f.body = Some(Block {
        stmts: vec![
            st(StmtKind::Let(LocalId(6), build(arr4, 2, 4, lit_f32(1.5)))),
            st(StmtKind::Let(LocalId(7), build(arr0, 3, 0, lit_f32(2.5)))),
            st(StmtKind::Expr(build(arr4, 4, 4, lit_f32(3.5)))),
            st(StmtKind::Let(LocalId(8), build(tups, 5, 2, call(local(0, i32t))))),
        ],
        value: Some(Box::new(e(Types::UNIT, ExprKind::Lit(Lit::Unit)))),
    });
    let c = emit_normal(m);
    let f = body_of_f(&c);
    for line in [
        "for (uint32_t v2 = UINT32_C(0); v2 < UINT32_C(4); v2++) {",
        "xs.a[v2] = 0x1.8p+0f;",
        "zs = (onsa__arr_f32_0){ { 0 } };",
        "onsa__t1.a[v4] = 0x1.cp+1f;",
        "(void)onsa__t1;",
        "m__g(&ps.a[v5], x);",
    ] {
        assert!(f.contains(line), "{line}\n{c}");
    }
    assert!(!f.contains("0x1.4p+1f") && !f.contains("onsa__idx("), "{c}");
}

/// The obligation of a backend the stage of the intervals reads (W8-20 U4,
/// `design/04-core.md`): the result of an `init` of a flow, made field by
/// field (`ResultBy::Fields`), starts at 0 in all its fields, those its body
/// does not write too. Of `m.f() -> S` writing `s.1` alone: all of `out` is
/// 0 at the head, before the write, and `s.0` is not written.
#[test]
fn init_result_starts_at_zero() {
    let u32t = Types::U32;
    let fields = vec![("a".into(), u32t), ("b".into(), u32t)];
    let mut m =
        one_fn(u32t, lit_i32(0), vec![enum_e(), TypeDef { name: "m.S".into(), kind: TypeDefKind::Struct { fields } }]);
    let st = m.tys.intern(TyKind::Struct(TypeId(1)));
    let f = &mut m.fns[0];
    (f.params, f.locals, f.ret, f.sret) = (Vec::new(), vec![Local::value("s", st)], st, true);
    f.ret_local = Some(ResultLocal { local: LocalId(0), by: ResultBy::Fields });
    let b = e(u32t, ExprKind::Field { base: Box::new(local(0, st)), index: 1 }).as_place().expect("a place");
    let write = Stmt { span: sp(), kind: StmtKind::Assign(b, e(u32t, ExprKind::Lit(Lit::Int(7)))) };
    f.body = Some(Block { stmts: vec![write], value: Some(Box::new(local(0, st))) });
    // `m.g() -> U32 { let t = m.f(); t.0 }`, exported.
    let mut g = m.fns[0].clone();
    let call = e(st, ExprKind::Call { callee: Callee::Fn(FnId(0)), args: Vec::new() });
    let t0 = e(u32t, ExprKind::Field { base: Box::new(local(0, st)), index: 0 });
    (g.name, g.ret, g.sret, g.ret_local) = ("m.g".into(), u32t, false, None);
    g.body = Some(Block {
        stmts: vec![Stmt { span: sp(), kind: StmtKind::Let(LocalId(0), call) }],
        value: Some(Box::new(t0)),
    });
    m.fns.push(g);
    (m.facts, m.form) = (layout::Facts::default(), verify::Form::Normal);
    m.fill_all_facts();
    verify::verify_form(&m, verify::Form::Normal).unwrap_or_else(|e| panic!("{e:?}"));
    let opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    let c = emit(&m, &[1], Default::default(), &opts).unwrap_or_else(|d| panic!("{d:?}")).source;
    let f = body_of_f(&c);
    let (zero, b) = (
        f.find("memset(").unwrap_or_else(|| panic!("{c}")),
        f.find("b = UINT32_C(7);").unwrap_or_else(|| panic!("{c}")),
    );
    assert!(zero < b && f.contains("sizeof") && !f.contains(".a ="), "{c}");
}

/// The E0200 of the `Buf` type a function's local has is at that function,
/// the item that needs the type (W8-09), not at the start of a file.
#[test]
fn the_e0200_of_a_buf_type_is_at_the_item_that_needs_it() {
    let at = Span::new(FileId(0), 20, 30);
    assert_eq!(buf_e0200s(&[("m.f", at)], &[0]), [at]);
}

/// Each written function needs its own diagnostic (S-1339).
#[test]
fn two_functions_needing_the_same_buf_each_report_it() {
    let (first, second) = (Span::new(FileId(0), 20, 30), Span::new(FileId(0), 40, 50));
    assert_eq!(buf_e0200s(&[("m.f", first), ("m.g", second)], &[1, 0]), [first, second]);
}

/// S-1339: only the innermost generated function needs a Buf. Report it
/// at the written call through the generated wrapper.
#[test]
fn buf_in_generated_callee_reaches_the_written_call() {
    let ty = Types::U32;
    let at = Span::new(FileId(0), 20, 30);
    let args = vec![Arg { mode: Mode::Borrow, expr: local(0, ty) }];
    let (mut m, call_g) = with_g(ty, Expr::new(ty, at, ExprKind::Call { callee: Callee::Fn(FnId(2)), args }));
    let mut wrapper = m.fns[1].clone();
    wrapper.name = "wrapper".into();
    wrapper.body.as_mut().unwrap().value = Some(Box::new(call_g(local(0, ty))));
    m.fns.push(wrapper);
    m.fns[1].locals.push(Local::value("b", tys().1[3]));
    m.written.insert(FnId(0), WrittenFn::default());
    m.graph = ItemGraph::of(&m);

    let ds = crate::prims::check(&m, &[FnId(0)], crate::prims::supports, crate::prims::unsupported_type);
    assert_eq!(ds.len(), 1);
    assert_eq!((ds[0].code, ds[0].span), (onsa_diag::Code::E0200, at));
}

/// The places of the E0200s of [`emit`] of the functions `fns` (a name and
/// a place each) of [`one_fn`] with a local of a `Buf` type, `exports`
/// exported.
fn buf_e0200s(fns: &[(&str, Span)], exports: &[u32]) -> Vec<Span> {
    let f32t = Types::float(FloatKind::F32);
    let mut m = one_fn(f32t, local(0, f32t), Vec::new());
    m.fns[0].locals.push(Local::value("b", tys().1[3]));
    let f = m.fns.remove(0);
    m.fns = fns.iter().map(|&(name, span)| FnDef { name: name.into(), span, ..f.clone() }).collect();
    let opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    let Err(d) = emit(&m, exports, Default::default(), &opts) else { panic!("a Buf is unsupported") };
    d.iter().filter(|d| d.code == onsa_diag::Code::E0200).map(|d| d.span).collect()
}
