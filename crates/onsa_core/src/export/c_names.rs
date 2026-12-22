//! Public argument names of the C and wasm32 ABI (§14.2, S-1392).
use super::{FnCArg, FnExport};
use crate::{
    FloatKind,
    prim::{FLOATS, MathFn},
};
use std::collections::HashSet;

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

pub fn float_tag(k: FloatKind) -> &'static str {
    match k {
        FloatKind::F32 => "f32",
        FloatKind::F64 => "f64",
    }
}

// S-1392: claim source names before generated lengths and the result.
// A wildcard has no name in a prototype, including either half of a span.
fn header_name(used: &mut HashSet<String>, name: &str, length: bool) -> String {
    if name == "_" {
        return String::new();
    }
    let join = |s: &str| if s.ends_with('_') { "" } else { "_" };
    let mut base = if length { format!("{name}{}len", join(name)) } else { name.to_owned() };
    if runtime_prefix(&base) {
        base.insert(0, 'g');
    }
    let mut candidate = base.clone();
    let mut n = 1;
    while reserved(&candidate) || !used.insert(candidate.clone()) {
        candidate = format!("{base}{}{n}", join(&base));
        n += 1;
    }
    candidate
}

impl FnExport {
    /// Names in source parameter order and in the expanded C prototype.
    pub fn header_names(&self, args: &[FnCArg]) -> (Vec<String>, Vec<String>) {
        let mut used = HashSet::new();
        let mut params = Vec::new();
        for p in &self.params {
            let c_name =
                if p.name != "_" && !reserved(&p.name) && !runtime_prefix(&p.name) && used.insert(p.name.clone()) {
                    p.name.clone()
                } else {
                    String::new()
                };
            params.push(c_name);
        }
        for (p, name) in self.params.iter().zip(&mut params) {
            if name.is_empty() {
                *name = header_name(&mut used, &p.name, false);
            }
        }
        let names = args
            .iter()
            .map(|&a| match a {
                FnCArg::Value(i) | FnCArg::InoutPtr(i) | FnCArg::SpanData { param: i, .. } => params[i].clone(),
                FnCArg::SpanLen(i) => header_name(&mut used, &self.params[i].name, true),
                FnCArg::Out => header_name(&mut used, "out", false),
            })
            .collect();
        (params, names)
    }
}
