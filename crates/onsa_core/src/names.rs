//! The code of a type in the names of the items lowering makes (W8-11):
//! the generic arguments of an instance (`Option__U8`), the type of a
//! generated function (`__eq.N19_std.core.Option__U8`) and of a primitive.
//! It is a prefix code: each code is read back from its first characters
//! alone, so distinct types have distinct codes, and a list of them joined
//! by `_` reads back too. The verifier checks the names it makes (V-33).

use crate::ir::{CTy, FnSig, Mode, Module, TyKind};

/// The mark of a part of a name lowering makes that no name written has
/// (§2.3: a name has no `__`), before the part: of an instance
/// (`Option__U8`), of an item made (`__eq.U8`, `a.f.__fn_0`, `a.g.__tick`).
/// The one place of it (D-15) of the names of items (the functions, types
/// and constants made, and instances); a local lowering makes (`__i`)
/// writes its own.
pub(crate) const GEN: &str = "__";

/// The code of `t` in `m`:
///
/// | type | code |
/// |---|---|
/// | built-in | its name (`U8`, `F32`, `Bool`, `Char`, `Unit`) |
/// | array, tuple | `A<len>_<elem>`, `T<n>_<part>_…` |
/// | `Span`, `Buf` | `Span_<elem>`, `Buf_<elem>` |
/// | struct, enum | `N<bytes of its name>_<its name>` (`N5_a_b.P`) |
/// | `FnPtr`, `Closure` | `P<n>_<param>_…_<ret>`, `K` the same; a param is the letter of its mode (none for a borrow, `i`, `m`) and its type |
///
/// A name is written once, when lowering makes its item: the code of a
/// named type copies its name, and only the parts of a form are walked.
pub fn mangle(m: &Module, t: CTy) -> String {
    let mut out = String::new();
    code(m, t, &mut out);
    out
}

fn code(m: &Module, t: CTy, out: &mut String) {
    match m.tys.kind(t) {
        TyKind::Int(k) => out.push_str(k.name()),
        TyKind::Float(k) => out.push_str(k.name()),
        TyKind::Bool => out.push_str("Bool"),
        TyKind::Char => out.push_str("Char"),
        TyKind::Unit => out.push_str("Unit"),
        TyKind::Array(e, n) => {
            out.push_str(&format!("A{n}_"));
            code(m, *e, out);
        }
        TyKind::Tuple(ts) => {
            out.push_str(&format!("T{}_", ts.len()));
            for (i, &p) in ts.iter().enumerate() {
                if i > 0 {
                    out.push('_');
                }
                code(m, p, out);
            }
        }
        TyKind::Struct(id) | TyKind::Enum(id) => {
            let name = &m.ty(*id).name;
            out.push_str(&format!("N{}_{name}", name.len()));
        }
        TyKind::Ref(id) => {
            let name = &m.ty(*id).name;
            out.push_str(&format!("Ref_N{}_{name}", name.len()));
        }
        TyKind::Span(e) => {
            out.push_str("Span_");
            code(m, *e, out);
        }
        TyKind::Buf(e) => {
            out.push_str("Buf_");
            code(m, *e, out);
        }
        TyKind::FnPtr(s) => sig(m, 'P', s, out),
        TyKind::Closure(s) => sig(m, 'K', s, out),
    }
}

/// `P1_iF32_F32`: the head, the number of parameters, each with the letter
/// of its mode, then the result.
fn sig(m: &Module, head: char, s: &FnSig, out: &mut String) {
    out.push_str(&format!("{head}{}_", s.params.len()));
    for &(mode, t) in &s.params {
        out.push_str(match mode {
            Mode::Borrow => "",
            Mode::Inout => "i",
            Mode::Move => "m",
        });
        code(m, t, out);
        out.push('_');
    }
    code(m, s.ret, out);
}
