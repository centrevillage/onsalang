//! The C names of the types (`names.rs`) and the types read through them:
//! definitions in the order of their dependencies, registered on a stack of
//! their own (R-319), the tags of the synthetic types, the type of the tag
//! of an enum, and the type of an element of a tuple place.

use std::collections::HashSet;

use onsa_core::*;

use super::emit;
use super::{e, lit_f32, lit_i32, local, sp};
use crate::EmitOptions;
use crate::emit::Cx;
use crate::names::Entry;

fn module(tys: Types, types: Vec<TypeDef>) -> Module {
    Module { tys, types, form: verify::Form::Normal, ..Module::default() }
}

fn cx<'m>(m: &'m Module, opts: &'m EmitOptions, plan: &'m export::ExportPlan) -> Cx<'m> {
    Cx {
        m,
        opts,
        names: super::names(m),
        short: HashSet::new(),
        consts_named: Default::default(),
        long_strings: Default::default(),
        facts: m.values.facts(),
        plan,
    }
}

/// `m.S<i> { a: S<i+1>, t: ([F32; 2], S<i+1>) }` down to a last `{ x: U32 }`:
/// each definition after the types of its fields, an array before the tuple
/// that holds it.
fn chain(n: u32) -> Module {
    let mut tys = Types::default();
    let arr = tys.intern(TyKind::Array(Types::float(FloatKind::F32), 2));
    let mut types = Vec::new();
    for i in 0..n {
        let kind = if i + 1 == n {
            TypeDefKind::Struct { fields: vec![("x".into(), Types::U32)] }
        } else {
            let next = tys.intern(TyKind::Struct(TypeId(i + 1)));
            let pair = tys.intern(TyKind::Tuple(Box::new([arr, next])));
            TypeDefKind::Struct { fields: vec![("a".into(), next), ("t".into(), pair)] }
        };
        types.push(TypeDef { name: format!("m.S{i}"), kind });
    }
    module(tys, types)
}

#[test]
fn definitions_come_after_the_types_of_their_fields() {
    let m = chain(3);
    let mut names = super::names(&m);
    assert_eq!(names.def(TypeId(0)), "m__S0");
    let order: Vec<String> = names
        .order
        .iter()
        .map(|e| match e {
            Entry::Def(id) => m.ty(*id).name.clone(),
            Entry::Synth(_, n) => n.clone(),
        })
        .collect();
    let want =
        ["m.S2", "onsa__arr_f32_2", "onsa__tup2_arr_f32_2_n5_m__S2", "m.S1", "onsa__tup2_arr_f32_2_n5_m__S1", "m.S0"];
    assert_eq!(order, want);
}

/// The registration of a chain of 10000 definitions takes no stack of Rust:
/// on the thread of a command, as `onsa build` runs it.
#[test]
fn a_chain_of_ten_thousand_definitions_is_registered() {
    let len = onsa_diag::stack::spawn("chain", || {
        let m = chain(10000);
        let mut names = super::names(&m);
        names.def(TypeId(0));
        names.order.len()
    });
    assert_eq!(len.unwrap().join().unwrap(), 10000 + 1 + 9999);
}

/// The members of the tag of a tuple are apart: `(I32, U8)` and `(I32U8)`
/// would be one name.
#[test]
fn the_tag_of_a_tuple_separates_its_members() {
    let mut tys = Types::default();
    let t = tys.intern(TyKind::Tuple(Box::new([Types::int(IntKind::I32), Types::int(IntKind::U8)])));
    let m = module(tys, Vec::new());
    assert_eq!(super::names(&m).tag(t), "tup2_i32_u8");
}

/// The tag of an enum is the smallest type of its count of variants: 256
/// fit a `uint8_t`.
#[test]
fn the_tag_of_an_enum_of_256_variants_is_a_byte() {
    let of = |n: u32| TypeDef {
        name: format!("m.E{n}"),
        kind: TypeDefKind::Enum { variants: (0..n).map(|i| (format!("V{i}"), Vec::new())).collect() },
    };
    let m = module(Types::default(), vec![of(256), of(257), of(65536), of(65537)]);
    let opts = EmitOptions::default();
    let plan = opts.plan(&m, Default::default(), false);
    let cx = cx(&m, &opts, &plan);
    let tags: Vec<&str> = (0..4).map(|i| cx.tag_c(TypeId(i))).collect();
    assert_eq!(tags, ["uint8_t", "uint16_t", "uint16_t", "uint32_t"]);
}

/// The type of a place `t.1[0]` is of the second element of `t`: an array,
/// which is indexed, not the `I32` of the first.
#[test]
fn the_place_of_an_element_of_a_tuple_has_its_type() {
    let mut tys = Types::default();
    let (i32t, f32t) = (Types::int(IntKind::I32), Types::float(FloatKind::F32));
    let arr = tys.intern(TyKind::Array(f32t, 4));
    let pair = tys.intern(TyKind::Tuple(Box::new([i32t, arr])));
    let init =
        e(pair, ExprKind::Tuple(vec![lit_i32(1), e(arr, ExprKind::Repeat { elem: Box::new(lit_f32(0.0)), n: 4 })]));
    let zero = e(Types::U32, ExprKind::Lit(Lit::Int(0)));
    let at = Place::Index(
        Box::new(Place::Field(Box::new(Place::Local(LocalId(0))), 1)),
        Box::new(zero),
        sp(),
        Bounds::Checked,
    );
    let stmts = vec![
        Stmt { span: sp(), kind: StmtKind::Let(LocalId(0), init) },
        Stmt { span: sp(), kind: StmtKind::Assign(at, lit_f32(1.0)) },
    ];
    let first = e(i32t, ExprKind::Field { base: Box::new(local(0, pair)), index: 0 });
    let f = FnDef {
        env: 0,
        wrapper: false,
        name: "m.f".into(),
        params: Vec::new(),
        ret: i32t,
        sret: false,
        rt: true,
        locals: vec![Local::value("t", pair)],
        body: Some(Block { stmts, value: Some(Box::new(first)) }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    };
    let m = Module { fns: vec![f], ..module(tys, Vec::new()) };
    let opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    let c = emit(&m, &[0], Default::default(), &opts).unwrap_or_else(|d| panic!("{d:?}")).source;
    assert!(c.contains(".f1.a["), "{c}");
}

/// The members of a tuple are registered in their order, each new struct
/// before the next: `(m.A, m.B)` defines `m.A`, `m.B`, then the tuple.
#[test]
fn the_new_members_of_a_tuple_are_defined_in_their_order() {
    let mut tys = Types::default();
    let (a, b) = (tys.intern(TyKind::Struct(TypeId(0))), tys.intern(TyKind::Struct(TypeId(1))));
    let pair = tys.intern(TyKind::Tuple(Box::new([a, b])));
    let field = |n: &str| TypeDefKind::Struct { fields: vec![(n.into(), Types::U32)] };
    let types =
        vec![TypeDef { name: "m.A".into(), kind: field("x") }, TypeDef { name: "m.B".into(), kind: field("y") }];
    let m = module(tys, types);
    let mut names = super::names(&m);
    names.name(pair);
    let order: Vec<String> = names
        .order
        .iter()
        .map(|e| match e {
            Entry::Def(id) => m.ty(*id).name.clone(),
            Entry::Synth(_, n) => n.clone(),
        })
        .collect();
    assert_eq!(order, ["m.A", "m.B", "onsa__tup2_n4_m__A_n4_m__B"]);
}

/// A `Span` and a `Buf` of one element have two tags, in one unit.
#[test]
fn a_span_and_a_buf_of_one_element_have_two_tags() {
    let mut tys = Types::default();
    let span = tys.intern(TyKind::Span(Types::int(IntKind::U8)));
    let buf = tys.intern(TyKind::Buf(Types::int(IntKind::U8)));
    let m = module(tys, Vec::new());
    let mut names = super::names(&m);
    assert_eq!([names.tag(span), names.tag(buf)], ["span_u8", "buf_u8"]);
}

#[test]
fn value_init_nested_and_packed() {
    use onsa_core::values::{ScalarBits, ValueNode::*, Values};
    let mut m = Module::default();
    let mut t = Values::default();
    let f = Types::float(FloatKind::F64);
    let i = Types::int(IntKind::I64);
    let small = Types::int(IntKind::I8);
    let row = m.tys.intern(TyKind::Array(small, 2));
    let grid = m.tys.intern(TyKind::Array(row, 2));
    let floats = m.tys.intern(TyKind::Array(f, 2));
    let ptr = m.tys.intern(TyKind::FnPtr(Box::new(FnSig { params: vec![], ret: Types::UNIT })));
    let q = m.tys.intern(TyKind::Struct(TypeId(0)));
    let en = m.tys.intern(TyKind::Enum(TypeId(1)));
    m.types.push(TypeDef {
        name: "Q".into(),
        kind: TypeDefKind::Struct { fields: vec![("u".into(), Types::UNIT), ("g".into(), ptr)] },
    });
    m.types.push(TypeDef {
        name: "E".into(),
        kind: TypeDefKind::Enum { variants: vec![("A".into(), vec![]), ("B".into(), vec![q, i])] },
    });
    let a = t.intern(&m, row, Scalars(ScalarBits::B32(Box::new([128, 255]))));
    let b = t.intern(&m, grid, Repeat(a, 2));
    let z = t.intern(&m, small, Scalar(0));
    let zs = t.intern(&m, row, Repeat(z, 2));
    let zero = t.intern(&m, grid, Repeat(zs, 2));
    let fs = t.intern(&m, floats, Scalars(ScalarBits::B64(Box::new([f64::NAN.to_bits(), (-0.0f64).to_bits()]))));
    let unit = t.intern(&m, Types::UNIT, Scalar(0));
    let g = t.intern(&m, ptr, Fn(FnId(0)));
    let rec = t.intern(&m, q, Parts(Box::new([unit, g])));
    let min = t.intern(&m, i, Scalar(1 << 63));
    let v = t.intern(&m, en, Variant(1, Box::new([rec, min])));
    m.values = t;
    let opts = EmitOptions::default();
    let plan = opts.plan(&m, Default::default(), false);
    let mut cx = cx(&m, &opts, &plan);
    cx.names.fn_names.insert(FnId(0), "m__g".into());
    let init = |v| crate::emit::value_init(&cx, v);
    assert_eq!(init(b), "{ { { { ((int8_t)-128), ((int8_t)-1) } }, { { ((int8_t)-128), ((int8_t)-1) } } } }");
    assert_eq!(init(zero), "{ { { { 0 } } } }");
    assert_eq!(init(fs), "{ { NAN, (-0x0p+0) } }");
    assert_eq!(init(v), "{ .tag = 1, .u = { .v_B = { .f0 = { .u = { 0 }, .g = m__g }, .f1 = INT64_MIN } } }");
}

/// C words outside comments and strings (e.g. references to Rust crates).
fn c_words(mut code: &str) -> Vec<&str> {
    let mut words = Vec::new();
    while !code.is_empty() {
        if let Some(comment) = code.strip_prefix("/*") {
            code = comment.split_once("*/").unwrap().1;
        } else if let Some(comment) = code.strip_prefix("//") {
            code = comment.split_once('\n').map_or("", |(_, rest)| rest);
        } else if let Some(string) = code.strip_prefix('"') {
            // The #error for an ARM FPU quotes the value of `fp` inside the string.
            let mut chars = string.chars();
            loop {
                match chars.next().unwrap() {
                    '"' => break,
                    '\\' => {
                        chars.next().unwrap();
                    }
                    _ => {}
                }
            }
            code = chars.as_str();
        } else {
            let n = code.bytes().take_while(|b| b.is_ascii_alphanumeric() || *b == b'_').count();
            if n == 0 {
                code = &code[code.chars().next().unwrap().len_utf8()..];
                continue;
            }
            let (word, rest) = code.split_at(n);
            code = rest;
            words.push(word);
        }
    }
    words
}

/// §14.2 reserves single underscores for the public runtime names.
#[test]
fn internal_runtime_names_have_two_underscores() {
    let public: HashSet<_> = c_words(crate::PUBLIC_HEADER).into_iter().chain(crate::HOST_MACROS).collect();
    let check = |file: &str, source: &str| {
        let mut seen = false;
        for word in c_words(source) {
            if crate::names::runtime_prefix(word) {
                seen = true;
                assert!(
                    word.starts_with("onsa__") || word.starts_with("ONSA__") || public.contains(word),
                    "{file}: {word}"
                );
            }
        }
        assert!(seen, "no runtime names in {file}");
    };
    check(crate::INTERNAL_HEADER_NAME, crate::INTERNAL_HEADER_SOURCE);
    check("generated header", &crate::internal_header());
    let ty = Types::int(IntKind::I32);
    let sum = super::binary(BinOp::Add, Overflow::Checked, ty, local(0, ty), local(1, ty));
    check("generated C", &super::emit_fn(&super::one_fn(ty, sum, vec![])));

    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/golden/c");
    let mut sources = 0;
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let ext = path.extension().and_then(|s| s.to_str());
        if matches!(ext, Some("c" | "h")) {
            check(path.to_str().unwrap(), &std::fs::read_to_string(&path).unwrap());
            sources += usize::from(ext == Some("c"));
        }
    }
    assert!(sources > 0);
}

/// A host switch misspelled with two underscores would silently disable its branch.
#[test]
fn internal_macro_conditions_have_definitions() {
    use crate::PanicMode;
    let ty = Types::int(IntKind::I32);
    let m = super::one_fn(ty, local(0, ty), vec![]);
    let opts = EmitOptions { prefix: Some("t_".into()), fp_ftz: true, ..Default::default() };
    // The generated header includes the definitions inserted at the marker in the source.
    let mut sources = vec![crate::INTERNAL_HEADER_SOURCE.to_owned(), crate::internal_header()];
    for name in PanicMode::NAMES {
        sources.push(emit(&m, &[0], PanicMode::parse(name).unwrap(), &opts).unwrap().source);
    }
    let mut defined = HashSet::new();
    let mut tested = HashSet::new();
    for line in sources.iter().flat_map(|s| s.lines()) {
        let Some(directive) = line.trim_start().strip_prefix('#') else { continue };
        match c_words(directive).as_slice() {
            ["define", name, ..] => {
                defined.insert(*name);
            }
            ["if" | "ifdef" | "ifndef" | "elif", rest @ ..] => {
                tested.extend(rest.iter().copied().filter(|w| w.starts_with("ONSA__")));
            }
            _ => {}
        }
    }
    assert!(!tested.is_empty());
    for name in tested {
        assert!(defined.contains(name), "no #define for {name}");
    }
}

/// Every lowercase token in the runtime code must be accounted for. Names
/// local to the header (e.g. parameters and members) do not hide calls in C.
#[test]
fn runtime_external_names_are_reserved() {
    let local = "a an b bn cond d def f f32 f64 file fpcr fpsr prev from group hi i i16 i32 i64 i8 id kind l label len line lo max min msg n
        name number offset p pa pb ptr q r s scale step t to u16 u32 u64 u8 unit v values w x";
    let directives = "constructor define defined destructor elif endif error fp_contract h ifdef ifndef include fenv intrin xmmintrin math noinline noreturn off
        optimize pragma pthread stdbool stddef stdint string thread unused";
    let known: HashSet<_> = local.split_whitespace().chain(directives.split_whitespace()).collect();
    for header in [crate::PUBLIC_HEADER, crate::INTERNAL_HEADER_SOURCE] {
        let mut external = 0;
        for word in c_words(header) {
            if word.as_bytes()[0].is_ascii_lowercase() && !word.starts_with("onsa_") && !known.contains(word) {
                assert!(crate::names::reserved(word), "unreserved header identifier: {word}");
                external += 1;
            }
        }
        assert!(external > 0);
    }
}

#[test]
fn opaque_type_diagnostic_uses_the_core_name() {
    let f = Types::float(FloatKind::F32);
    let opaque = TypeDef { name: "m.Handle".into(), kind: TypeDefKind::Opaque };
    let mut m = super::one_fn(f, local(0, f), vec![super::enum_e(), opaque]);
    let t = m.tys.intern(TyKind::Struct(TypeId(1)));
    m.fns[0].locals.push(Local::value("h", t));
    let opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    let Err(ds) = emit(&m, &[0], Default::default(), &opts) else { panic!("opaque type accepted") };
    assert!(ds.iter().any(|d| d.message.contains("opaque type `m.Handle`")), "{ds:?}");
}
