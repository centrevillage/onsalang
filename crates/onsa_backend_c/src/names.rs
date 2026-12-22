//! C identifiers and type names (D-10).

use std::collections::{BTreeSet, HashMap, HashSet};

use onsa_core::export::{ApiName::*, ExportPlan};
use onsa_core::prim::{FLOATS, MathFn};
use onsa_core::{CTy, ConstId, FloatKind, FnId, IntKind, Module, Reach, TyKind, TypeDefKind, TypeId};

// External names of the unit and runtime (§14.2).
#[rustfmt::skip]
const C_RESERVED: &[&str] = &[
    "main", "NULL", "NAN", "INFINITY",
    "math_errhandling", "errno", "size_t", "offsetof", "uintptr_t", "int8_t", "int16_t", "int32_t", "int64_t",
    "uint8_t", "uint16_t", "uint32_t", "uint64_t", "malloc", "free", "memcpy", "memmove", "memset",
    "fenv_t", "feholdexcept", "fegetround", "fesetround", "fesetenv", "FE_TONEAREST",
    "pthread_key_t", "pthread_key_create", "pthread_key_delete", "pthread_getspecific", "pthread_setspecific",
    "longjmp", "setjmp", "_longjmp", "_setjmp", "jmp_buf", "isfinite", "isnan", "signbit", "abs",
    "INT8_C", "INT16_C", "INT32_C", "INT64_C", "UINT8_C", "UINT16_C", "UINT32_C", "UINT64_C",
    "INT8_MIN", "INT16_MIN", "INT32_MIN", "INT64_MIN", "INT8_MAX", "INT16_MAX", "INT32_MAX", "INT64_MAX",
    "UINT8_MAX", "UINT16_MAX", "UINT32_MAX", "UINT64_MAX", "FLT_EVAL_METHOD",
];

pub fn math_name(f: MathFn, k: FloatKind) -> String {
    let base = match f {
        MathFn::Round | MathFn::Fmod => return format!("onsa__{}_{}", f.name(), float_tag(k)),
        MathFn::Min | MathFn::Max => return format!("onsa__f{}_{}", f.name(), float_tag(k)),
        MathFn::Abs => "fabs",
        _ => f.name(),
    };
    libm_name(base, k)
}

fn libm_name(base: &str, k: FloatKind) -> String {
    match k {
        FloatKind::F32 => format!("{base}f"),
        FloatKind::F64 => base.into(),
    }
}

pub fn runtime_prefix(s: &str) -> bool {
    s.starts_with("onsa_") || s.starts_with("ONSA_")
}

pub fn reserved(s: &str) -> bool {
    static ALL: std::sync::LazyLock<HashSet<String>> = std::sync::LazyLock::new(|| {
        let words = onsa_diag::C_KEYWORDS.iter().chain(C_RESERVED);
        let math = MathFn::ALL.into_iter().chain([MathFn::Fmod]);
        let mut all: HashSet<_> = words.map(|&s| s.to_owned()).collect();
        all.extend(math.flat_map(|f| FLOATS.map(|k| math_name(f, k))));
        // Also reserve the C functions behind the runtime wrappers and C's own round.
        for base in [MathFn::Round.name(), MathFn::Fmod.name(), "rint"] {
            all.extend(FLOATS.map(|k| libm_name(base, k)));
        }
        all
    });
    ALL.contains(s)
}

fn spelling(name: &str) -> String {
    let mut s = String::with_capacity(name.len());
    for c in name.chars() {
        match c {
            '.' => s.push_str("__"),
            c if c.is_ascii_alphanumeric() => s.push(c),
            _ => s.push('_'),
        }
    }
    s
}

/// One C scope. Each occupied spelling keeps the next suffix to try, so
/// repeated declarations of one local cost one scan in all.
#[derive(Default)]
pub struct Scope(HashMap<String, usize>);

impl Scope {
    pub fn local(&mut self, name: &str, file: &Scope) -> String {
        self.choose(name, false, Some(file))
    }

    fn choose(&mut self, name: &str, field: bool, file: Option<&Scope>) -> String {
        let mut s = spelling(name);
        if runtime_prefix(&s) || (!field && s.starts_with('_')) {
            s.insert(0, 'g');
        }
        self.claim(s, file)
    }

    // Backend temporaries already have their own reserved prefix.
    pub fn claim(&mut self, base: String, file: Option<&Scope>) -> String {
        let outer = |s: &str| file.and_then(|f| f.0.get(s)).copied();
        let mut name = base.clone();
        let mut n = self.0.get(&base).copied().or_else(|| outer(&base)).unwrap_or(1);
        while self.0.contains_key(&name) || outer(&name).is_some() || reserved(&name) {
            name = format!("{base}__{n}");
            n += 1;
        }
        self.0.insert(base, n);
        if n > 1 {
            self.0.insert(name.clone(), 1);
        }
        name
    }
}

pub fn int_c(k: IntKind) -> &'static str {
    match k {
        IntKind::I8 => "int8_t",
        IntKind::I16 => "int16_t",
        IntKind::I32 => "int32_t",
        IntKind::I64 => "int64_t",
        IntKind::U8 => "uint8_t",
        IntKind::U16 => "uint16_t",
        IntKind::U32 => "uint32_t",
        IntKind::U64 => "uint64_t",
    }
}

/// Short lowercase tag used in helper names (`onsa__add_i32`).
pub fn int_tag(k: IntKind) -> &'static str {
    match k {
        IntKind::I8 => "i8",
        IntKind::I16 => "i16",
        IntKind::I32 => "i32",
        IntKind::I64 => "i64",
        IntKind::U8 => "u8",
        IntKind::U16 => "u16",
        IntKind::U32 => "u32",
        IntKind::U64 => "u64",
    }
}

pub fn float_c(k: FloatKind) -> &'static str {
    match k {
        FloatKind::F32 => "float",
        FloatKind::F64 => "double",
    }
}

pub fn float_tag(k: FloatKind) -> &'static str {
    match k {
        FloatKind::F32 => "f32",
        FloatKind::F64 => "f64",
    }
}

/// The C spelling of a scalar type; `None` for the other types.
pub fn scalar_c(ty: &TyKind) -> Option<&'static str> {
    match ty {
        TyKind::Int(k) => Some(int_c(*k)),
        TyKind::Float(k) => Some(float_c(*k)),
        TyKind::Bool => Some("bool"),
        TyKind::Char => Some("uint32_t"),
        _ => None,
    }
}

/// The names of one translation unit. Types are named in id order and emitted in dependency order.
pub struct Names<'m> {
    pub m: &'m Module,
    pub file: Scope,
    pub fn_names: HashMap<FnId, String>,
    pub const_names: HashMap<ConstId, String>,
    pub guarded_names: HashMap<FnId, String>,
    /// The flow of each guarded twin entered from a public process wrapper.
    pub guarded_processes: HashMap<FnId, &'m onsa_core::FlowFns>,
    /// The poison byte also records whether the param stage is due (§14.2).
    pub param_marks: HashMap<TypeId, usize>,
    pub header_types: HashMap<TypeId, String>,
    /// Members by field index or variant tag.
    pub members: Vec<Vec<String>>,
    chosen: Vec<String>,
    /// C names of arrays, tuples, spans.
    synthetic: HashMap<CTy, String>,
    /// Struct / enum typedef names, of those registered or being registered.
    pub defs: HashMap<TypeId, String>,
    /// Struct tags that differ from the typedef name (exported flow states).
    pub tags: HashMap<TypeId, String>,
    /// Every type definition the unit needs, dependencies first.
    pub order: Vec<Entry>,
}

/// One type definition to emit.
#[derive(Debug, Clone)]
pub enum Entry {
    Def(TypeId),
    /// An array / tuple / span typedef, with its C name.
    Synth(CTy, String),
}

/// A struct or an enum not registered yet: the name being made stops at it,
/// and is made again once it is ([`Names::register_def`]).
struct Unregistered(TypeId);

type N<T> = Result<T, Unregistered>;

impl<'m> Names<'m> {
    pub fn new(m: &'m Module, plan: &ExportPlan, reach: &Reach, consts: &BTreeSet<ConstId>, roots: &[FnId]) -> Self {
        let mut file = Scope::default();
        let mut tags = HashMap::new();
        let mut header_types = HashMap::new();
        for e in &plan.flows {
            let f = &m.flows[e.flow].fns;
            file.0.extend(e.names().iter().map(|n| (n.clone(), 1)));
            tags.insert(f.state, e.name(State).to_owned());
            let event = e.event_ty.map(|(_, id)| id);
            let out = e.event_out.map(|o| o.element);
            for (id, row) in [(f.config, Config), (f.params, Params), (event, Event), (out, OutEvent)] {
                if let Some(id) = id {
                    header_types.insert(id, e.name(row).to_owned());
                }
            }
        }
        file.0.extend(plan.fns.iter().map(|e| (e.symbol.clone(), 1)));

        let mut chosen = vec![String::new(); m.types.len()];
        let mut fn_names = HashMap::new();
        let mut const_names = HashMap::new();
        for generated in [false, true] {
            for (i, t) in m.types.iter().enumerate() {
                if t.name.starts_with('_') == generated {
                    chosen[i] = file.choose(&t.name, false, None);
                }
            }
            for &f in &reach.fns {
                let name = &m.fn_(f).name;
                if name.starts_with('_') == generated {
                    fn_names.insert(f, file.choose(name, false, None));
                }
            }
            for &c in consts {
                let name = &m.const_(c).name;
                if name.starts_with('_') == generated {
                    const_names.insert(c, file.choose(name, false, None));
                }
            }
        }

        // The twins called inside the FP environment (§15.5, R-167), in the same scope.
        let mut guarded_names = HashMap::new();
        let mut guarded_processes = HashMap::new();
        let mut param_marks = HashMap::new();
        {
            let mut called: HashSet<_> = plan.fns.iter().map(|e| e.fn_).collect();
            for e in &plan.flows {
                let f = &m.flows[e.flow].fns;
                called.extend([f.init, f.reset]);
                guarded_processes.extend(f.c_process().map(|p| (p, f)));
                if f.params.is_some() {
                    param_marks.insert(f.state, e.marks.poisoned);
                }
            }
            called.extend(guarded_processes.keys());
            // The test unit enters every root directly, without an export.
            if plan.export_prefix.is_none() {
                called.extend(roots);
            }
            for &f in reach.fns.iter().filter(|f| called.contains(f)) {
                let base = format!("{}{}", fn_names[&f], crate::emit::GUARDED_SUFFIX);
                guarded_names.insert(f, file.claim(base, None));
            }
        }

        let mut members = Vec::new();
        for (i, t) in m.types.iter().enumerate() {
            let mut scope = Scope::default();
            let public = header_types.contains_key(&TypeId(i as u32));
            members.push(match &t.kind {
                TypeDefKind::Struct { fields } | TypeDefKind::Event { inputs: fields } => {
                    fields.iter().map(|(n, _)| if public { n.clone() } else { scope.choose(n, true, None) }).collect()
                }
                TypeDefKind::Enum { variants } => {
                    variants.iter().map(|(n, _)| scope.choose(&format!("v_{n}"), true, None)).collect()
                }
                TypeDefKind::Opaque => Vec::new(),
            });
        }
        Names {
            m,
            file,
            fn_names,
            const_names,
            guarded_names,
            guarded_processes,
            param_marks,
            header_types,
            members,
            chosen,
            synthetic: HashMap::new(),
            defs: HashMap::new(),
            tags,
            order: Vec::new(),
        }
    }

    pub fn member(&self, id: TypeId, i: usize) -> &str {
        &self.members[id.0 as usize][i]
    }

    /// The C type name of `ty`, registering synthetic types on first use.
    pub fn name(&mut self, ty: CTy) -> String {
        self.registered(|n| n.name_in(ty))
    }

    /// The C typedef name of the struct or enum `id`, registering it.
    pub fn def(&mut self, id: TypeId) -> String {
        self.registered(|n| n.def_in(id))
    }

    /// A short mangled tag for use inside synthetic names.
    pub fn tag(&mut self, ty: CTy) -> String {
        self.registered(|n| n.tag_in(ty))
    }

    /// `make`, again after registering each definition it stops at.
    fn registered<T>(&mut self, mut make: impl FnMut(&mut Self) -> N<T>) -> T {
        loop {
            match make(self) {
                Ok(v) => return v,
                Err(Unregistered(id)) => self.register_def(id),
            }
        }
    }

    fn def_in(&mut self, id: TypeId) -> N<String> {
        self.defs.get(&id).cloned().ok_or(Unregistered(id))
    }

    fn name_in(&mut self, ty: CTy) -> N<String> {
        Ok(match self.m.tys.kind(ty) {
            TyKind::Unit => "onsa__unit".into(),
            TyKind::Ref(id) => format!("{}*", self.def_in(*id)?),
            TyKind::Struct(id) | TyKind::Enum(id) => self.def_in(*id)?,
            TyKind::Array(..)
            | TyKind::Tuple(_)
            | TyKind::Span(_)
            | TyKind::FnPtr(_)
            | TyKind::Closure(_)
            | TyKind::Buf(_) => {
                if let Some(n) = self.synthetic.get(&ty) {
                    return Ok(n.clone());
                }
                let n = self.synthetic_name(ty)?;
                self.synthetic.insert(ty, n.clone());
                self.order.push(Entry::Synth(ty, n.clone()));
                n
            }
            // The scalars, named in one place.
            scalar => scalar_c(scalar).expect("every other type is a scalar").into(),
        })
    }

    fn tag_in(&mut self, ty: CTy) -> N<String> {
        let m = self.m;
        Ok(match m.tys.kind(ty) {
            TyKind::Int(k) => int_tag(*k).into(),
            TyKind::Float(k) => float_tag(*k).into(),
            TyKind::Bool => "bool".into(),
            TyKind::Char => "char".into(),
            TyKind::Unit => "unit".into(),
            // A typedef can itself contain any number of separators.
            TyKind::Ref(id) | TyKind::Struct(id) | TyKind::Enum(id) => {
                let n = self.def_in(*id)?;
                let head = if matches!(m.tys.kind(ty), TyKind::Ref(_)) { "ref" } else { "n" };
                format!("{head}{}_{n}", n.len())
            }
            TyKind::Array(e, n) => format!("arr_{}_{}", self.tag_in(*e)?, n),
            TyKind::Tuple(ts) => {
                let parts: Vec<String> = ts.iter().map(|t| self.tag_in(*t)).collect::<N<_>>()?;
                format!("tup{}_{}", ts.len(), parts.join("_"))
            }
            TyKind::Span(e) => format!("span_{}", self.tag_in(*e)?),
            // Keep the Core prefix code (W8-11). Escape dots and the escape
            // letter itself: mapping a dot to "__" would lose its position.
            TyKind::FnPtr(_) | TyKind::Closure(_) => onsa_core::mangle(m, ty).replace('Z', "ZZ").replace('.', "Zp"),
            TyKind::Buf(e) => format!("buf_{}", self.tag_in(*e)?),
        })
    }

    fn synthetic_name(&mut self, ty: CTy) -> N<String> {
        // Register the element types first so definitions come out in order.
        let m = self.m;
        match m.tys.kind(ty) {
            TyKind::Array(e, _) | TyKind::Span(e) | TyKind::Buf(e) => {
                self.name_in(*e)?;
            }
            TyKind::Tuple(ts) => {
                for t in ts {
                    self.name_in(*t)?;
                }
            }
            // Its function types alone: the typedef declares the others, which
            // a value of one registers, after the definition being made (it may hold this type).
            TyKind::FnPtr(s) | TyKind::Closure(s) => {
                for t in s.params.iter().map(|p| p.1).chain([s.ret]) {
                    if let TyKind::FnPtr(_) | TyKind::Closure(_) = m.tys.kind(t) {
                        self.name_in(t)?;
                    }
                }
            }
            _ => {}
        }
        Ok(format!("onsa__{}", self.tag_in(ty)?))
    }

    /// Register `root` and the definitions its fields need, on a stack of
    /// its own (a chain of declarations takes no stack of Rust, R-319): the
    /// field types first (dependency order), then each definition. A field
    /// that stops at a definition not registered is named again after it.
    fn register_def(&mut self, root: TypeId) {
        let mut stack = vec![self.open(root)];
        while let Some((id, parts, next)) = stack.last_mut() {
            let Some(&t) = parts.get(*next) else {
                self.order.push(Entry::Def(*id));
                stack.pop();
                continue;
            };
            match self.name_in(t) {
                Ok(_) => *next += 1,
                Err(Unregistered(d)) => {
                    let open = self.open(d);
                    stack.push(open);
                }
            }
        }
    }

    /// Name the definition `id`, and the types of its fields to name, from
    /// the first.
    fn open(&mut self, id: TypeId) -> (TypeId, Vec<CTy>, usize) {
        let m = self.m;
        let def = m.ty(id);
        self.defs.insert(id, self.chosen[id.0 as usize].clone());
        let parts = match &def.kind {
            TypeDefKind::Struct { fields } | TypeDefKind::Event { inputs: fields } => {
                fields.iter().map(|(_, t)| *t).collect()
            }
            TypeDefKind::Enum { variants } => variants.iter().flat_map(|(_, ts)| ts.iter().copied()).collect(),
            TypeDefKind::Opaque => Vec::new(),
        };
        (id, parts, 0)
    }
}
