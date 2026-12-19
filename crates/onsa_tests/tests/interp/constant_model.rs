//! §6.6. Generate the source and the expected bits, shapes and Core text
//! together, before running the driver. Compare even unreferenced constants.

use onsa_core::{
    ConstId, Module, TyKind,
    values::{ValueId, ValueNode},
};
use onsa_interp::{Interp, Value};

#[derive(Clone)]
enum Ty {
    Scalar(&'static str),
    Array(Box<Ty>, usize),
    Tuple(Vec<Ty>),
    Struct(String, Vec<Ty>),
    Enum(String, Vec<Vec<Ty>>),
    Option(&'static str),
    Function,
}

fn joined<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    xs.iter().map(f).collect::<Vec<_>>().join(", ")
}

impl Ty {
    fn name(&self) -> String {
        self.render(false)
    }

    fn render(&self, core: bool) -> String {
        match self {
            Ty::Scalar(s) => s.to_string(),
            Ty::Array(e, n) => format!("[{}; {n}]", e.render(core)),
            Ty::Tuple(ts) => format!("({})", joined(ts, |t| t.render(core))),
            Ty::Struct(s, _) | Ty::Enum(s, _) if core => format!("t.{s}"),
            Ty::Struct(s, _) | Ty::Enum(s, _) => s.clone(),
            Ty::Option(t) if core => format!("std.core.Option__{t}"),
            Ty::Option(t) => format!("Option[{t}]"),
            Ty::Function => "fn(U32) -> U32".into(),
        }
    }

    fn size(&self) -> usize {
        let fields = |ts: &[Ty]| 1 + ts.iter().map(Ty::size).sum::<usize>();
        match self {
            Ty::Array(e, n) => e.size().saturating_mul((*n).max(1)),
            Ty::Tuple(ts) | Ty::Struct(_, ts) => fields(ts),
            Ty::Enum(_, vs) => vs.iter().map(|ts| fields(ts)).max().unwrap(),
            _ => 1,
        }
    }
}

#[derive(Clone, PartialEq, Debug)]
enum Expected {
    Bits(&'static str, u64),
    Function(&'static str),
    Array(Vec<Expected>),
    Tuple(Vec<Expected>),
    Struct(Vec<Expected>),
    Variant(u32, Vec<Expected>),
}

#[derive(Clone)]
struct Sample {
    source: String,
    text: String,
    value: Expected,
}

fn bits(t: &'static str, source: String, text: String, x: u64) -> Sample {
    Sample { source, text, value: Expected::Bits(t, x) }
}

struct Gen(u64);

const INTS: [&str; 8] = ["I8", "I16", "I32", "I64", "U8", "U16", "U32", "U64"];

impl Gen {
    // SplitMix64
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        self.next() as usize % n
    }
    fn pick<T: Clone>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())].clone()
    }
    fn scalar(&mut self) -> &'static str {
        match self.below(100) {
            0..55 => self.pick(&INTS),
            55..70 => "F32",
            70..80 => "F64",
            80..87 => "Bool",
            87..93 => "Char",
            _ => "()",
        }
    }
    fn ty(&mut self, depth: usize, named: &[Ty]) -> Ty {
        if depth == 0 {
            return Ty::Scalar(self.scalar());
        }
        match self.below(100) {
            0..40 => Ty::Scalar(self.scalar()),
            40..60 => {
                Ty::Array(Box::new(self.ty(depth - 1, named)), self.pick(&[0, 1, 1, 2, 2, 3, 5, 8, 64, 300, 1500]))
            }
            60..70 => Ty::Tuple((0..self.pick(&[2, 2, 3])).map(|_| self.ty(depth - 1, named)).collect()),
            70..90 if !named.is_empty() => self.pick(named),
            90..96 => Ty::Option(self.pick(&INTS)),
            _ => Ty::Function,
        }
    }
    fn declarations(&mut self, src: &mut String) -> Vec<Ty> {
        let mut named = Vec::new();
        for i in 0..7 {
            if (3..6).contains(&i) {
                let name = format!("E{i}");
                let mut vs = Vec::new();
                *src += &format!("enum {name} {{\n");
                for j in 0..1 + self.below(4) {
                    let ts: Vec<_> = (0..self.pick(&[0, 0, 1, 2, 3])).map(|_| self.ty(1, &named)).collect();
                    *src += &format!("  V{j}{},\n", payload(joined(&ts, Ty::name)));
                    vs.push(ts);
                }
                named.push(Ty::Enum(name, vs));
            } else {
                let name = format!("S{i}");
                let ts: Vec<_> =
                    (0..self.pick(&[0, 1, 2, 2, 3, 4])).map(|_| self.ty(if i == 6 { 2 } else { 1 }, &named)).collect();
                *src += &format!("struct {name} {{\n");
                for (j, t) in ts.iter().enumerate() {
                    *src += &format!("  f{j}: {},\n", t.name());
                }
                named.push(Ty::Struct(name, ts));
            }
            *src += "}\n";
        }
        named
    }
    fn scalar_value(&mut self, t: &'static str, zero: bool) -> Sample {
        match t {
            "()" => bits(t, "()".into(), "()".into(), 0),
            "Bool" => {
                let x = !zero && self.below(2) == 1;
                bits(t, x.to_string(), x.to_string(), x as u64)
            }
            "Char" => {
                let x = self.pick(&['a', 'z', '0', '\n', 'あ', '\u{10ffff}', '\0']);
                bits(t, format!("'\\u{{{:x}}}'", x as u32), format!("{x:?}"), x as u64)
            }
            "F32" | "F64" => {
                let mut x = if zero {
                    self.pick(&[0., 0., 0., -0.])
                } else {
                    self.pick(&[0., -0., 1., -1.5, 0.5, 0.1, 100.25, f64::NAN, f64::INFINITY, f64::NEG_INFINITY])
                };
                if !zero && self.below(10) < 4 {
                    let b = self.next();
                    x = if t == "F32" { f32::from_bits(b as u32) as f64 } else { f64::from_bits(b) };
                }
                if x.is_nan() {
                    x = f64::NAN;
                }
                let (s, b) = if t == "F32" {
                    (format!("{:?}", x as f32), (x as f32).to_bits() as u64)
                } else {
                    (format!("{x:?}"), x.to_bits())
                };
                let source = match s.as_str() {
                    "NaN" => format!("{t}.NAN"),
                    "inf" => format!("{t}.INFINITY"),
                    "-inf" => format!("-{t}.INFINITY"),
                    _ => s.clone(),
                };
                bits(t, source, format!("{s}:{t}"), b)
            }
            _ => {
                let width = t[1..].parse::<u32>().unwrap();
                let mask = (1i128 << width) - 1;
                let min = if t.starts_with('I') { -(1i128 << (width - 1)) } else { 0 };
                let max = min + mask;
                let random = min + (self.next() as i128 & mask);
                let x = if zero { 0 } else { self.pick(&[min, min, max, max, 1, 2, 100, random, random, random]) };
                let source = if x == min && x < 0 {
                    format!("{t}.MIN")
                } else if x == max {
                    format!("{t}.MAX")
                } else {
                    x.to_string()
                };
                bits(t, source, format!("{x}:{t}"), (x & mask) as u64)
            }
        }
    }
    fn sample(&mut self, t: &Ty, zero: bool) -> Sample {
        let (head, core, tag, ts) = match t {
            Ty::Scalar(t) => return self.scalar_value(t, zero),
            Ty::Function => {
                let (src, f) = self.pick(&[("inc", "inc"), ("dbl", "dbl"), ("pick(1)", "dbl"), ("pick(0)", "inc")]);
                return Sample { source: src.into(), text: format!("fn t.{f}"), value: Expected::Function(f) };
            }
            Ty::Array(e, n) => {
                let repeat = *n > 8 || (*n > 0 && self.below(100) < 35);
                let mut xs: Vec<_> = (0..if repeat { 1 } else { *n }).map(|_| self.sample(e, zero)).collect();
                if !repeat && zero && *n > 1 && self.below(10) < 6 {
                    xs[n - 1] = self.sample(e, false);
                }
                let source = if repeat {
                    format!("[{}; {n}]", xs[0].source)
                } else {
                    format!("[{}]", joined(&xs, |x| x.source.clone()))
                };
                let text = if *n >= 2 && xs.iter().all(|x| x.value == xs[0].value) {
                    format!("[{}; {n}]", xs[0].text)
                } else {
                    format!("[{}]", joined(&xs, |x| x.text.clone()))
                };
                let mut values: Vec<_> = xs.into_iter().map(|x| x.value).collect();
                if repeat {
                    values.resize(*n, values[0].clone());
                }
                return Sample { source, text, value: Expected::Array(values) };
            }
            Ty::Tuple(ts) => ("".into(), "".into(), None, ts),
            Ty::Struct(s, ts) => (s.clone(), format!("t.{s}"), None, ts),
            Ty::Enum(s, vs) => {
                let i = if zero && self.below(10) < 6 { 0 } else { self.below(vs.len()) };
                (format!("{s}.V{i}"), format!("t.{s}.V{i}"), Some(i as u32), &vs[i])
            }
            Ty::Option(e) => {
                let some = self.below(10) >= 3;
                let name = if some { "Some" } else { "None" };
                let x = some.then(|| self.scalar_value(e, zero));
                let source = format!("{name}{}", payload(x.as_ref().map(|x| x.source.clone()).unwrap_or_default()));
                let text = format!(
                    "std.core.Option__{e}.{name}{}",
                    payload(x.as_ref().map(|x| x.text.clone()).unwrap_or_default())
                );
                return Sample {
                    source,
                    text,
                    value: Expected::Variant(some as u32, x.into_iter().map(|x| x.value).collect()),
                };
            }
        };
        let xs: Vec<_> = ts.iter().map(|t| self.sample(t, zero)).collect();
        let render = |prefix: String, f: fn(&Sample) -> &str| {
            if matches!(t, Ty::Struct(..)) {
                let fs: Vec<_> = xs.iter().enumerate().map(|(i, x)| format!("f{i}: {}", f(x))).collect();
                if fs.is_empty() { format!("{prefix} {{}}") } else { format!("{prefix} {{ {} }}", fs.join(", ")) }
            } else {
                prefix + &payload(joined(&xs, |x| f(x).into()))
            }
        };
        let source = render(head, |x| &x.source);
        let text = render(core, |x| &x.text);
        let fields = xs.into_iter().map(|x| x.value).collect();
        let value = match tag {
            Some(k) => Expected::Variant(k, fields),
            None if matches!(t, Ty::Tuple(_)) => Expected::Tuple(fields),
            None => Expected::Struct(fields),
        };
        Sample { source, text, value }
    }
}

fn payload(s: String) -> String {
    if s.is_empty() { s } else { format!("({s})") }
}

fn function(m: &Module, g: onsa_core::FnId) -> Expected {
    Expected::Function(match m.fn_(g).name.as_str() {
        "t.inc" => "inc",
        "t.dbl" => "dbl",
        name => panic!("{name}"),
    })
}

fn scalar_name(m: &Module, ty: onsa_core::CTy) -> &'static str {
    match m.tys.kind(ty) {
        TyKind::Int(k) => k.name(),
        TyKind::Float(k) => k.name(),
        TyKind::Bool => "Bool",
        TyKind::Char => "Char",
        TyKind::Unit => "()",
        _ => panic!("not a scalar"),
    }
}

fn recorded(m: &Module, v: ValueId) -> Expected {
    use ValueNode::*;
    let fields = |xs: &[ValueId]| xs.iter().map(|&x| recorded(m, x)).collect();
    match *m.values.node(v) {
        Scalar(b) => Expected::Bits(scalar_name(m, m.values.ty(v)), b),
        Fn(g) => function(m, g),
        Scalars(_) => {
            let TyKind::Array(e, n) = *m.tys.kind(m.values.ty(v)) else { panic!() };
            Expected::Array((0..n as usize).map(|i| Expected::Bits(scalar_name(m, e), m.values.scalar(v, i))).collect())
        }
        Repeat(x, n) => Expected::Array(vec![recorded(m, x); n as usize]),
        Variant(k, ref xs) => Expected::Variant(k, fields(xs)),
        Event { .. } => panic!("the constant model generates no event types"),
        Parts(ref xs) => match m.tys.kind(m.values.ty(v)) {
            TyKind::Array(..) => Expected::Array(fields(xs)),
            TyKind::Tuple(_) => Expected::Tuple(fields(xs)),
            TyKind::Struct(_) => Expected::Struct(fields(xs)),
            _ => panic!(),
        },
    }
}

fn interpreted(m: &Module, x: &Value) -> Expected {
    let parts = |xs: &[Value]| xs.iter().map(|x| interpreted(m, x)).collect();
    match x {
        Value::Array(xs) => Expected::Array((0..xs.len()).map(|i| interpreted(m, &xs.get(i))).collect()),
        Value::Struct(xs) => Expected::Struct(parts(xs)),
        Value::Tuple(xs) => Expected::Tuple(parts(xs)),
        Value::Enum { tag, fields } => Expected::Variant(*tag, parts(fields)),
        Value::Fn(g) => function(m, *g),
        Value::F32(x) => Expected::Bits("F32", x.to_bits() as u64),
        Value::F64(x) => Expected::Bits("F64", x.to_bits()),
        Value::Bool(x) => Expected::Bits("Bool", *x as u64),
        Value::Char(x) => Expected::Bits("Char", *x as u64),
        Value::Unit => Expected::Bits("()", 0),
        Value::I8(x) => Expected::Bits("I8", *x as u8 as u64),
        Value::I16(x) => Expected::Bits("I16", *x as u16 as u64),
        Value::I32(x) => Expected::Bits("I32", *x as u32 as u64),
        _ => Expected::Bits(x.int_kind().unwrap().name(), x.to_i128().unwrap() as u64),
    }
}

fn check(seed: u64) {
    let mut g = Gen(seed);
    let mut src = String::from(
        "fn inc(x: U32) -> U32 { x + 1 }\nfn dbl(x: U32) -> U32 { x * 2 }\nfn pick(n: U32) -> fn(U32) -> U32 { if n == 1 { dbl } else { inc } }\n",
    );
    let named = g.declarations(&mut src);
    let mut samples: Vec<(Ty, Sample)> = Vec::new();
    for i in 0..40 {
        let (ty, x) = if i > 0 && g.below(4) == 0 {
            let j = g.below(i);
            let (t, mut x) = samples[j].clone();
            if g.below(2) == 0 {
                x.source = format!("C{j}");
            }
            (t, x)
        } else if i > 0 && g.below(8) == 0 {
            // Equal numbers at different widths and signedness.
            let t = g.pick(&INTS);
            let x = g.scalar_value(t, true);
            (Ty::Scalar(t), x)
        } else {
            let depth = if g.below(10) < 3 { 3 } else { 2 };
            let mut t = g.ty(depth, &named);
            while t.size() > 60000 {
                t = g.ty(2, &named);
            }
            let zero = g.below(100) < 45;
            let x = g.sample(&t, zero);
            (t, x)
        };
        src += &format!("const C{i}: {} = {}\n", ty.name(), x.source);
        samples.push((ty, x));
    }
    let (loaded, a) = super::load(&src);
    assert!(a.diagnostics.is_empty(), "seed {seed}\n{src}\n{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
    let m = onsa_driver::lower_evaluated(&a, onsa_driver::Purpose::Test)
        .unwrap_or_else(|e| panic!("seed {seed}\n{src}\n{}", e.render(&loaded.sources)));
    let interp = Interp::new(&m);
    let dump = onsa_core::dump(&m);
    assert_eq!(samples.len(), 40);
    for (i, (ty, sample)) in samples.into_iter().enumerate() {
        let name = format!("t.C{i}");
        let id = ConstId(m.consts.iter().position(|c| c.name == name).unwrap() as u32);
        let v = m.const_value(id).unwrap();
        assert_eq!(m.values.ty(v), m.const_(id).ty);
        assert_eq!(recorded(&m, v), sample.value, "table seed {seed} {name}");
        let actual = interp.const_value(id).unwrap();
        assert_eq!(interpreted(&m, &actual), sample.value, "interpreter seed {seed} {name}");
        let prefix = format!("const {name}: ");
        let line = dump.lines().find(|l| l.starts_with(&prefix)).unwrap();
        assert_eq!(line, format!("{prefix}{} = {}", ty.render(true), sample.text), "dump seed {seed} {name}");
    }
}

fn run(seeds: std::ops::Range<u64>) {
    assert!(!seeds.is_empty());
    onsa_diag::stack::spawn("constant model", move || seeds.for_each(check)).unwrap().join().unwrap();
}

#[test]
fn constant_model_seed() {
    run(319..320);
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_constant_model() {
    run(0..200);
}
