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

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use onsa_core::prim::{MathFn, Prim};
use onsa_core::walk::{Met, Shape, built_block, built_decls, shape};
use onsa_core::{
    BinOp, Block, Bounds, CTy, Callee, CmpOp, ConstId, Expr, ExprKind, FloatKind, FnDef, FnId, FnSig, IntKind, Lit,
    LocalId, LogicOp, Mode, Module, Overflow, Place, ResultBy, ResultLocal, Stmt, StmtKind, TyKind, TypeDefKind,
    TypeId, Types, UnOp,
};
use onsa_diag::unsupported::Feature;
use onsa_diag::{Code, Diagnostic, Span, Stage};

use crate::names::{Entry, TypeNames, float_tag, ident, int_tag, qualified};
use crate::{CUnit, EmitOptions, PanicMode, no_span, unsupported};

mod consts;
mod fns;
mod types;
mod unit;

pub(crate) use consts::value_init;
pub(crate) use fns::internal;
use fns::{FnEmitter, GUARDED_SUFFIX};
use types::{env_def, env_split, env_tag, fn_ptr_c, short_variants, type_def};
pub(crate) use unit::{emit_unit, export_roots};

pub(crate) type R<T> = Result<T, Diagnostic>;

/// A flow state split into a fast struct and a bulk struct (spec §12.4).
#[derive(Debug, Clone)]
pub(crate) struct BulkInfo {
    pub struct_name: String,
    /// Field indices of the Core `State` that live in the bulk region.
    pub fields: HashSet<u32>,
}

/// An exported flow, resolved.
#[derive(Debug, Clone)]
pub(crate) struct Export<'m> {
    pub meta_index: usize,
    /// `onsa_voice`
    pub symbol: String,
    /// `ONSA_VOICE`
    pub upper: String,
    pub layout: &'m onsa_core::FlowLayout,
}

/// Shared state of one translation unit.
pub(crate) struct Cx<'m> {
    pub m: &'m Module,
    pub opts: &'m EmitOptions,
    pub names: TypeNames<'m>,
    pub bulk: HashMap<TypeId, BulkInfo>,
    /// The variants a literal of is built by its tag first ([`types::short_variants`]).
    pub short: HashSet<(TypeId, u32)>,
    pub fn_names: HashMap<FnId, String>,
    /// The names of the candidates (`unit::named_consts`): of what C may name.
    pub const_names: HashMap<ConstId, String>,
    /// The `const`s the functions name, the ones the unit defines (R-596): the
    /// fold of what C writes (`fold::decided`) and the values a panic shows
    /// leave some candidates unnamed.
    pub consts_named: BTreeSet<ConstId>,
    pub facts: onsa_core::values::ValueFacts,
    pub exports: Vec<Export<'m>>,
    /// Params struct types of exported flows: typedef'd from the header.
    pub header_params: HashMap<TypeId, String>,
    /// The guarded twins of the functions a `poison` wrapper calls (R-167).
    pub guarded_names: HashMap<FnId, String>,
}

impl<'m> Cx<'m> {
    pub fn loc(&self, span: Span) -> String {
        match (&self.opts.locate, self.opts.panic_messages) {
            (Some(l), true) => {
                let (f, line) = l(span);
                format!("{}, {line}", c_string(&f))
            }
            _ => "\"\", 0".into(),
        }
    }

    pub fn msg(&self, text: &str) -> String {
        if self.opts.panic_messages { c_string(text) } else { "\"\"".into() }
    }

    pub fn fn_name(&self, f: FnId) -> &str {
        &self.fn_names[&f]
    }

    /// What a `poison` wrapper calls after its `setjmp` for `f`: its guarded
    /// twin (R-167); the function itself outside `poison`.
    pub fn after_setjmp(&self, f: FnId) -> &str {
        self.guarded_names.get(&f).map_or_else(|| self.fn_name(f), String::as_str)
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
        self.fields(id).get(k as usize).map(|(n, _)| ident(n)).ok_or_else(|| internal("a field out of range"))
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

/// Format a float so that C reads back the same value.
pub fn f32_lit(x: f32) -> String {
    if x.is_nan() {
        "NAN".into()
    } else if x.is_infinite() {
        if x > 0.0 { "INFINITY".into() } else { "(-INFINITY)".into() }
    } else {
        let s = format!("{x:?}");
        if s.contains('.') || s.contains('e') { format!("{s}f") } else { format!("{s}.0f") }
    }
}

pub fn f64_lit(x: f64) -> String {
    if x.is_nan() {
        "NAN".into()
    } else if x.is_infinite() {
        if x > 0.0 { "INFINITY".into() } else { "(-INFINITY)".into() }
    } else {
        let s = format!("{x:?}");
        if s.contains('.') || s.contains('e') { s } else { format!("{s}.0") }
    }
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

fn lit(l: &Lit, ty: &TyKind) -> String {
    match (l, ty) {
        (Lit::Int(v), TyKind::Int(k)) => int_lit(*k, *v),
        (Lit::Int(v), _) => format!("{v}"),
        (Lit::F32(x), _) => f32_lit(*x),
        (Lit::F64(x), _) => f64_lit(*x),
        (Lit::Bool(b), _) => if *b { "true" } else { "false" }.into(),
        (Lit::Char(c), _) => format!("UINT32_C({})", *c as u32),
        (Lit::Unit, _) => "((onsa_unit){0})".into(),
    }
}

/// Zero value of a scalar type, for dead code after a panic.
fn zero_scalar(ty: &TyKind) -> Option<String> {
    Some(match ty {
        TyKind::Int(k) => int_lit(*k, 0),
        TyKind::Float(FloatKind::F32) => "0.0f".into(),
        TyKind::Float(FloatKind::F64) => "0.0".into(),
        TyKind::Bool => "false".into(),
        TyKind::Char => "UINT32_C(0)".into(),
        TyKind::Unit => "((onsa_unit){0})".into(),
        _ => return None,
    })
}
