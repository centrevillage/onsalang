//! The names lowering makes (W8-11): the code of a type in a name
//! ([`crate::mangle`]) is read back to the type it is of, from a seeded grid
//! of types, so distinct types have distinct codes; the pairs that had one
//! name before (R-48) have two; a module of two items of one name in a
//! table is rejected by V-33.

use std::collections::HashMap;

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::{Rule, mangle, verify};

/// Names of types, with `.`, `_`, the `__` of their own arguments, a
/// trailing `_`, codes in them, and the pairs whose codes were one.
const NAMES: [&str; 13] = [
    "a_b.P",
    "a.b.P",
    "a.b_.P",
    "a_.b.P",
    "std.core.Option__U8",
    "std.core.Option__N5_a_b.P",
    "main.f.State",
    "main_f.State",
    "main.f.a.par_0.State",
    "m.S_",
    "m.S__U8",
    "m.S",
    "x.T2_U8_I32",
];

const SCALARS: [(&str, CTy); 13] = [
    ("I8", Types::int(IntKind::I8)),
    ("I16", Types::int(IntKind::I16)),
    ("I32", Types::int(IntKind::I32)),
    ("I64", Types::int(IntKind::I64)),
    ("U8", Types::int(IntKind::U8)),
    ("U16", Types::int(IntKind::U16)),
    ("U32", Types::U32),
    ("U64", Types::int(IntKind::U64)),
    ("F32", Types::float(FloatKind::F32)),
    ("F64", Types::float(FloatKind::F64)),
    ("Bool", Types::BOOL),
    ("Char", Types::CHAR),
    ("Unit", Types::UNIT),
];

/// A module of the types of [`NAMES`], the even ones structs, the odd ones enums.
fn named() -> Module {
    let mut m = Module::default();
    for (i, name) in NAMES.iter().enumerate() {
        let kind = match i % 2 {
            0 => TypeDefKind::Struct { fields: Vec::new() },
            _ => TypeDefKind::Enum { variants: Vec::new() },
        };
        m.types.push(TypeDef { name: (*name).into(), kind });
        named_ty(&mut m, i);
    }
    m
}

/// A reader of a code, independent of `mangle`: each step reads the
/// characters the table of `crate::names` gives, and finds the type the
/// code is of in the table of `m`, which has every type a code is made of.
struct Reader<'a> {
    m: &'a Module,
    s: &'a str,
    at: usize,
}

impl Reader<'_> {
    fn eat(&mut self, w: &str) -> bool {
        let ok = self.s[self.at..].starts_with(w);
        self.at += if ok { w.len() } else { 0 };
        ok
    }

    fn num(&mut self) -> usize {
        let n = self.s[self.at..].bytes().take_while(u8::is_ascii_digit).count();
        let v =
            self.s[self.at..self.at + n].parse().unwrap_or_else(|_| panic!("a number at {} of {}", self.at, self.s));
        self.at += n;
        v
    }

    fn sep(&mut self) {
        assert!(self.eat("_"), "`_` at {} of {}", self.at, self.s);
    }

    fn find(&self, k: TyKind) -> CTy {
        self.m.tys.find(&k).unwrap_or_else(|| panic!("no type {k:?} for {}", self.s))
    }

    fn ty(&mut self) -> CTy {
        if let Some(&(w, t)) =
            SCALARS.iter().filter(|(w, _)| self.s[self.at..].starts_with(w)).max_by_key(|(w, _)| w.len())
        {
            // `U16` is not `U1` and `6`; `Unit` is no `U` and a number.
            let next = self.s[self.at + w.len()..].bytes().next();
            if !next.is_some_and(|c| c.is_ascii_digit()) {
                self.at += w.len();
                return t;
            }
        }
        if self.eat("Span_") {
            let e = self.ty();
            return self.find(TyKind::Span(e));
        }
        if self.eat("Buf_") {
            let e = self.ty();
            return self.find(TyKind::Buf(e));
        }
        let head = self.s.as_bytes()[self.at];
        self.at += 1;
        let n = self.num();
        self.sep();
        match head {
            b'A' => {
                let e = self.ty();
                self.find(TyKind::Array(e, n as u32))
            }
            b'T' => {
                let parts: Box<[CTy]> = (0..n).map(|i| self.part(i)).collect();
                self.find(TyKind::Tuple(parts))
            }
            b'N' => {
                let name = &self.s[self.at..self.at + n];
                self.at += n;
                let id = self.m.types.iter().position(|d| d.name == name).expect("a named type");
                let id = TypeId(id as u32);
                match self.m.ty(id).kind {
                    TypeDefKind::Enum { .. } => self.find(TyKind::Enum(id)),
                    _ => self.find(TyKind::Struct(id)),
                }
            }
            b'P' | b'K' => {
                let params = (0..n).map(|i| self.param(i)).collect();
                if n > 0 {
                    self.sep();
                }
                let sig = Box::new(FnSig { params, ret: self.ty() });
                self.find(if head == b'P' { TyKind::FnPtr(sig) } else { TyKind::Closure(sig) })
            }
            _ => panic!("no code at {} of {}", self.at, self.s),
        }
    }

    fn part(&mut self, i: usize) -> CTy {
        if i > 0 {
            self.sep();
        }
        self.ty()
    }

    fn param(&mut self, i: usize) -> (Mode, CTy) {
        if i > 0 {
            self.sep();
        }
        let mode = if self.eat("i") {
            Mode::Inout
        } else if self.eat("m") {
            Mode::Move
        } else {
            Mode::Borrow
        };
        (mode, self.ty())
    }
}

/// The type the whole of `s` is the code of.
fn read_back(m: &Module, s: &str) -> CTy {
    let mut r = Reader { m, s, at: 0 };
    let t = r.ty();
    assert_eq!(r.at, s.len(), "the rest of {s}");
    t
}

/// A seeded generator of types (a linear congruential one).
struct Gen(u64);

impl Gen {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }

    fn ty(&mut self, m: &mut Module, depth: u32) -> CTy {
        if depth == 0 || self.below(10) < 3 {
            return match self.below(10) < 3 {
                true => named_ty(m, self.below(NAMES.len())),
                false => SCALARS[self.below(SCALARS.len())].1,
            };
        }
        let k = match self.below(7) {
            0 => TyKind::Array(self.ty(m, depth - 1), [0, 1, 2, 4, 10, 32][self.below(6)]),
            1 => TyKind::Tuple((0..self.below(4)).map(|_| self.ty(m, depth - 1)).collect()),
            2 => TyKind::Span(self.ty(m, depth - 1)),
            3 => TyKind::Buf(self.ty(m, depth - 1)),
            4 => return named_ty(m, self.below(NAMES.len())),
            k => {
                let n = if self.below(10) == 0 { [0, 1, 2, 3, 32][self.below(5)] } else { self.below(3) };
                let modes = [Mode::Borrow, Mode::Inout, Mode::Move];
                let params = (0..n).map(|_| (modes[self.below(3)], self.ty(m, depth - 1))).collect();
                let sig = Box::new(FnSig { params, ret: self.ty(m, depth - 1) });
                if k == 5 { TyKind::FnPtr(sig) } else { TyKind::Closure(sig) }
            }
        };
        m.tys.intern(k)
    }
}

/// The type of the `i`th name of [`named`].
fn named_ty(m: &mut Module, i: usize) -> CTy {
    let id = TypeId(i as u32);
    m.tys.intern(if i % 2 == 0 { TyKind::Struct(id) } else { TyKind::Enum(id) })
}

#[test]
fn a_code_is_read_back_to_its_type_and_two_types_have_two_codes() {
    let mut m = named();
    let mut gen_ = Gen(811);
    let tys: Vec<CTy> = (0..20000).map(|_| gen_.ty(&mut m, 5)).collect();
    let mut seen: HashMap<String, CTy> = HashMap::new();
    for t in tys {
        let s = mangle(&m, t);
        assert!(s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'.'), "{s}");
        assert_eq!(read_back(&m, &s), t, "{s}");
        assert_eq!(*seen.entry(s.clone()).or_insert(t), t, "two types of {s}");
    }
    // The grid reaches each kind of code, and many types.
    for head in ["A", "T", "Span_", "Buf_", "N", "P", "K", "I", "U", "F", "Bool", "Char"] {
        assert!(seen.keys().any(|s| s.starts_with(head)), "no code of {head}");
    }
    assert!(seen.len() > 5000, "{}", seen.len());
}

#[test]
fn the_pairs_of_one_name_have_two() {
    let mut m = named();
    let fn_of = |m: &mut Module, mode, t, closure| {
        let sig = Box::new(FnSig { params: vec![(mode, t)], ret: t });
        m.tys.intern(if closure { TyKind::Closure(sig) } else { TyKind::FnPtr(sig) })
    };
    let (f32_, i32_) = (Types::float(FloatKind::F32), Types::int(IntKind::I32));
    let pairs =
        [(TyKind::Struct(TypeId(0)), TyKind::Enum(TypeId(1))), (TyKind::Struct(TypeId(6)), TyKind::Enum(TypeId(7)))];
    let mut codes: Vec<String> =
        pairs.iter().flat_map(|(a, b)| [a, b]).map(|k| mangle(&m, m.tys.find(k).expect("named"))).collect();
    for (mode, t, closure) in [
        (Mode::Borrow, f32_, false),
        (Mode::Borrow, i32_, false),
        (Mode::Inout, f32_, false),
        (Mode::Borrow, f32_, true),
    ] {
        let t = fn_of(&mut m, mode, t, closure);
        codes.push(mangle(&m, t));
    }
    let want = ["N5_a_b.P", "N5_a.b.P", "N12_main.f.State", "N12_main_f.State"];
    assert_eq!(codes[..4], want);
    assert_eq!(codes[4..], ["P1_F32_F32", "P1_I32_I32", "P1_iF32_F32", "K1_F32_F32"]);
    // A built-in type keeps its name, and a function type of 32 parameters is no `F32`.
    let wide = Box::new(FnSig { params: vec![(Mode::Move, i32_); 32], ret: Types::UNIT });
    let wide = m.tys.intern(TyKind::FnPtr(wide));
    assert!(mangle(&m, wide).starts_with("P32_mI32_mI32_"), "{}", mangle(&m, wide));
    let built = m.tys.intern(TyKind::Tuple([Types::U32, Types::BOOL].into()));
    let arr = m.tys.intern(TyKind::Array(built, 4));
    assert_eq!(mangle(&m, arr), "A4_T2_U32_Bool");
}

/// The function types of one shape and of another type or mode, in a
/// generic type, are of instances of two names: the module verifies (V-33).
#[test]
fn option_instances_of_function_types_are_of_their_own_names() {
    let src = "struct A { f: Option[fn(F32) -> F32] }\n\
               struct B { g: Option[fn(I32) -> I32] }\n\
               struct E { m: Option[fn(inout F32) -> F32] }\n\
               fn none_a(a: A) -> Bool { match a.f { Some(_) => false, None => true } }\n\
               fn none_b(b: B) -> Bool { match b.g { Some(_) => false, None => true } }\n\
               fn none_e(e: E) -> Bool { match e.m { Some(_) => false, None => true } }\n";
    let m = super::core(src);
    let mut names: Vec<&str> = m.types.iter().map(|d| d.name.as_str()).filter(|n| n.contains("Option")).collect();
    names.sort_unstable();
    assert_eq!(names, ["std.core.Option__P1_F32_F32", "std.core.Option__P1_I32_I32", "std.core.Option__P1_iF32_F32"]);
}

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn unit_fn(name: &str) -> FnDef {
    let value = Expr::new(Types::UNIT, sp(), ExprKind::Lit(Lit::Unit));
    FnDef {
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
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    }
}

/// A module of two of each item, named `a` and `b`, which verifies, and
/// the same with `name` of the second of the table `table` set to `a`.
fn two_of_one_name(table: usize) -> Module {
    let mut m = Module::default();
    for name in ["a", "b"] {
        m.types.push(TypeDef { name: name.into(), kind: TypeDefKind::Struct { fields: Vec::new() } });
        m.fns.push(unit_fn(name));
        let init = Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(1)));
        m.consts.push(ConstDef::new(name.into(), Types::U32, init.span, onsa_sema::DefId(0), ConstInit::Expr(init)));
    }
    m.fill_all_facts();
    verify(&m).unwrap_or_else(|e| panic!("{e}"));
    match table {
        0 => m.types[1].name = "a".into(),
        1 => m.fns[1].name = "a".into(),
        _ => m.consts[1].name = "a".into(),
    }
    m
}

#[test]
fn v33_two_types_two_functions_or_two_constants_of_one_name_are_rejected() {
    for (table, what) in [(0, "types"), (1, "functions"), (2, "constants")] {
        let err = verify(&two_of_one_name(table)).expect_err("V-33");
        assert_eq!(err.rule, Rule::V33, "{err}");
        assert_eq!(err.fn_name, "a", "{err}");
        assert!(err.message.contains(what), "{err}");
    }
}

/// The note of a V-33 failure has the Core of the items of the name, of
/// every table (W8-11 L4): two types, two constants or two functions.
#[test]
fn v33_the_note_has_the_core_of_the_items_of_the_name() {
    for (table, item) in [(0, "type a = struct {}"), (1, "fn a() -> ()"), (2, "const a: U32 = 1")] {
        let (err, core) = crate::verify::with_item(&two_of_one_name(table)).expect_err("V-33");
        assert_eq!(err.rule, Rule::V33, "{err}");
        assert_eq!(core.matches(item).count(), 2, "{core}");
    }
}
