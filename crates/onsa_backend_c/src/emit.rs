//! Core → C11 (T4-2): types, constants, and function bodies.
//!
//! Expressions are emitted as C expression strings; anything C cannot hold
//! in an expression (calls returning aggregates, blocks, `if` / `switch`
//! expressions, loops building arrays, panics) is hoisted into statements
//! with temporaries declared at the point of use. The backend reads the
//! normal form of the order (V-09, V-10): those statements write no place
//! of the caller, and a tree has one effect at most, so the operands are
//! written left to right and the order of C among them does not matter.
//!
//! This file holds what the parts share; the parts are `unit` (the order of
//! the unit), `types`, `consts` and `fns` (the function bodies).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use onsa_core::export::ExportPlan;
use onsa_core::prim::{MathFn, Prim};
use onsa_core::walk::{Met, Shape, built_block, built_decls, shape};
use onsa_core::{
    BinOp, Block, Bounds, CTy, Callee, CmpOp, ConstId, Expr, ExprKind, FloatKind, FnDef, FnId, FnSig, IntKind, Lit,
    LocalId, LogicOp, Mode, Module, Overflow, Place, ResultBy, ResultLocal, Stmt, StmtKind, TyKind, TypeDefKind,
    TypeId, Types, UnOp,
};
use onsa_diag::{Diagnostic, Span};

use crate::names::{Entry, Names, Scope, float_tag, int_tag, math_name};
use crate::{CUnit, EmitOptions};

mod consts;
mod fns;
mod types;
pub(crate) mod unit;

pub(crate) use consts::{inline_literal, value_init};
use fns::FnEmitter;
pub(crate) use fns::GUARDED_SUFFIX;
pub(crate) use fns::internal;
use types::{env_def, env_split, env_tag, fn_ptr_c, short_variants, type_def};
pub(crate) use unit::emit_unit;

pub(crate) type R<T> = Result<T, Diagnostic>;

/// Shared state of one translation unit.
pub(crate) struct Cx<'m> {
    pub m: &'m Module,
    pub opts: &'m EmitOptions,
    pub names: Names<'m>,
    /// The variants a literal of is built by its tag first ([`types::short_variants`]).
    pub short: HashSet<(TypeId, u32)>,
    /// The `const`s the functions name, the ones the unit defines (R-596): the
    /// fold of what C writes (`fold::decided`) and the values a panic shows
    /// leave some candidates unnamed.
    pub consts_named: BTreeSet<ConstId>,
    pub long_strings: BTreeMap<String, usize>,
    pub facts: onsa_core::values::ValueFacts,
    pub plan: &'m ExportPlan,
}

impl<'m> Cx<'m> {
    pub fn loc(&mut self, span: Span) -> String {
        match &self.opts.locate {
            Some(l) => {
                let (f, line) = l(span);
                format!("{}, {line}", self.msg(&f))
            }
            None => "\"\", 0".into(),
        }
    }

    pub fn msg(&mut self, text: &str) -> String {
        if self.opts.panic_messages { self.string(text) } else { "\"\"".into() }
    }

    /// C counts bytes after concatenating adjacent literals (R-614).
    pub fn string(&mut self, text: &str) -> String {
        if text.len() <= 4095 {
            return c_string(text);
        }
        let next = self.long_strings.len();
        let id = self.long_strings.entry(text.to_owned()).or_insert(next);
        format!("onsa__s{id}")
    }

    fn write_long_strings(&self, out: &mut String) {
        for (text, id) in &self.long_strings {
            // A file name can be requested even for an operation that needs no check.
            let _ = write!(out, "static const char onsa__s{id}[] ONSA__UNUSED = {{");
            for chunk in text.as_bytes().chunks(32) {
                out.push_str("\n  ");
                for b in chunk {
                    if !b.is_ascii() {
                        out.push_str("(char)");
                    }
                    let _ = write!(out, "{b},");
                }
            }
            out.push_str("0\n};\n");
        }
    }

    pub fn fn_name(&self, f: FnId) -> &str {
        &self.names.fn_names[&f]
    }

    /// Keep the body inside the wrapper's FP environment and, for poison,
    /// outside the frame that called setjmp (§15.5, R-167).
    pub fn after_setjmp(&self, f: FnId) -> &str {
        &self.names.guarded_names[&f]
    }

    /// Fields of a struct type.
    pub fn fields(&self, id: TypeId) -> &'m [(String, CTy)] {
        match &self.m.ty(id).kind {
            TypeDefKind::Struct { fields } => fields,
            _ => &[],
        }
    }

    /// The C name of the field `k` of the struct `id`.
    pub fn field_name(&self, id: TypeId, k: u32) -> R<String> {
        self.names.members[id.0 as usize].get(k as usize).cloned().ok_or_else(|| internal("a field out of range"))
    }

    pub fn variants(&self, id: TypeId) -> &'m [(String, Vec<CTy>)] {
        match &self.m.ty(id).kind {
            TypeDefKind::Enum { variants } => variants,
            _ => &[],
        }
    }

    /// What `t` is, one level deep.
    pub fn kind(&self, t: CTy) -> &'m TyKind {
        self.m.tys.kind(t)
    }

    pub fn tag_c(&self, id: TypeId) -> &'static str {
        match self.variants(id).len() {
            0..=256 => "uint8_t",
            257..=65536 => "uint16_t",
            _ => "uint32_t",
        }
    }
}

/// The C type of a parameter of `ty` taken by `mode`, and whether it is a
/// pointer: of a function and of a `fn` type alike (D-15).
pub(crate) fn param_c(cx: &mut Cx, mode: Mode, ty: CTy) -> (String, bool) {
    let tn = cx.names.name(ty);
    let ptr = mode.by_address(&cx.m.tys, ty);
    let konst = if mode == Mode::Inout { "" } else { "const " };
    (if ptr { format!("{konst}{tn}*") } else { tn }, ptr)
}

/// The C result of a function of `ret`: `void` of one written through `out` (`sret`) and of `()`.
pub(crate) fn result_c(cx: &mut Cx, ret: CTy, sret: bool) -> String {
    if sret || ret == Types::UNIT { "void".to_string() } else { cx.names.name(ret) }
}

/// `s` as a C string literal. The second of two `?` in a row is escaped:
/// `-std=c11` reads `??/` as a trigraph (R-366).
pub fn c_string(s: &str) -> String {
    let mut out = String::from("\"");
    let mut after_question = false;
    for c in s.chars() {
        match c {
            '?' if after_question => out.push_str("\\?"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 || c == '\u{7f}' => {
                let _ = write!(out, "\\x{:02x}\"\"", c as u32);
            }
            c if c.is_ascii() => out.push(c),
            c => {
                let mut buf = [0u8; 4];
                for b in c.encode_utf8(&mut buf).bytes() {
                    let _ = write!(out, "\\x{b:02x}");
                }
                out.push_str("\"\"");
            }
        }
        after_question = c == '?';
    }
    out.push('"');
    out
}

pub fn f32_lit(x: f32) -> String {
    float_lit(x.to_bits().into(), FloatKind::F32, false)
}

pub fn f64_lit(x: f64) -> String {
    float_lit(x.to_bits(), FloatKind::F64, false)
}

/// Spell the bits exactly (§13.4). Subnormals have the minimum exponent
/// and no implicit one. Pad the 23 bits of the F32 fraction on the right.
fn float_lit(bits: u64, kind: FloatKind, ftz: bool) -> String {
    let (frac_bits, exp_bits, suffix) = match kind {
        FloatKind::F32 => (23usize, 8, "f"),
        FloatKind::F64 => (52, 11, ""),
    };
    let negative = bits >> (frac_bits + exp_bits) != 0;
    let mask = (1 << exp_bits) - 1;
    let exp = ((bits >> frac_bits) & mask) as i32;
    let frac = if ftz && exp == 0 { 0 } else { bits & ((1 << frac_bits) - 1) };
    let value = if exp == mask as i32 {
        if frac != 0 {
            return "NAN".into();
        }
        "INFINITY".to_owned()
    } else {
        let lead = u8::from(exp != 0);
        let power = if exp == 0 && frac == 0 { 0 } else { exp.max(1) - (mask >> 1) as i32 };
        if frac == 0 {
            format!("0x{lead}p{power:+}{suffix}")
        } else {
            let width = frac_bits.div_ceil(4);
            let digits = format!("{:0width$x}", frac << (width * 4 - frac_bits));
            format!("0x{lead}.{}p{power:+}{suffix}", digits.trim_end_matches('0'))
        }
    };
    // The unary minus of a surrounding expression must not form `--` (R-505).
    if negative { format!("(-{value})") } else { value }
}

pub fn int_lit(k: IntKind, v: i128) -> String {
    match k {
        IntKind::I8 => format!("((int8_t){v})"),
        IntKind::I16 => format!("((int16_t){v})"),
        IntKind::I32 => {
            if v == i32::MIN as i128 {
                "INT32_MIN".into()
            } else {
                format!("INT32_C({v})")
            }
        }
        IntKind::I64 => {
            if v == i64::MIN as i128 {
                "INT64_MIN".into()
            } else {
                format!("INT64_C({v})")
            }
        }
        IntKind::U8 => format!("((uint8_t){v})"),
        IntKind::U16 => format!("((uint16_t){v})"),
        IntKind::U32 => format!("UINT32_C({v})"),
        IntKind::U64 => format!("UINT64_C({v})"),
    }
}

fn lit(l: &Lit, ty: &TyKind, ftz: bool) -> String {
    match (l, ty) {
        (Lit::Int(v), TyKind::Int(k)) => int_lit(*k, *v),
        (Lit::Int(v), _) => format!("{v}"),
        (Lit::F32(x), _) => float_lit(x.to_bits().into(), FloatKind::F32, ftz),
        (Lit::F64(x), _) => float_lit(x.to_bits(), FloatKind::F64, ftz),
        (Lit::Bool(b), _) => if *b { "true" } else { "false" }.into(),
        (Lit::Char(c), _) => format!("UINT32_C({})", *c as u32),
        (Lit::Unit, _) => "((onsa__unit){0})".into(),
    }
}

/// Zero value of a scalar type, for dead code after a panic.
fn zero_scalar(ty: &TyKind) -> Option<String> {
    Some(match ty {
        TyKind::Int(k) => int_lit(*k, 0),
        TyKind::Float(FloatKind::F32) => f32_lit(0.0),
        TyKind::Float(FloatKind::F64) => f64_lit(0.0),
        TyKind::Bool => "false".into(),
        TyKind::Char => "UINT32_C(0)".into(),
        TyKind::Unit => "((onsa__unit){0})".into(),
        _ => return None,
    })
}
