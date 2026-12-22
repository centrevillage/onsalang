//! Every operation of a narrow type converts back to its type in C (W8-19
//! U3, `design/04-core.md`, the paragraph of the range stage): C computes a
//! `uint8_t` or `uint16_t` in an `int` (C11 6.3.1.1), so `b + 1` of 255 is
//! 256 there, and the range stage, which takes such a value for one of the
//! values of its type, would call an index in range that C reads outside.

use std::collections::HashMap;

use onsa_core::prim::{FLOATS, INTS, Prim, Scalar, rows};

use super::*;

/// The return type of each helper of the runtime header by its name, as
/// its declaration says (`ONSA__INLINE <type> <name>(`). A macro over the
/// integer types (`#define M(N, T, ...)`, an `X` of `ONSA__INT_TYPES`) is
/// read at each row of that table: `##N` is the row's tag, `T` its C type,
/// `##F` each float's tag.
fn helpers() -> HashMap<String, String> {
    let h = crate::internal_header();
    let ints: Vec<Vec<&str>> =
        h.lines().filter_map(|l| l.trim().strip_prefix("X(")).map(|r| r.split(", ").take(2).collect()).collect();
    let (mut params, mut out) = (Vec::new(), HashMap::new());
    for line in h.lines() {
        if let Some((_, p)) = line.strip_prefix("#define ").and_then(|d| d.split_once('(')) {
            params = p.split(')').next().unwrap_or_default().split(", ").collect();
        }
        let Some(head) = line.split("ONSA__INLINE ").nth(1).and_then(|d| d.split('(').next()) else { continue };
        let (ret, name) = head.rsplit_once(' ').unwrap_or_else(|| panic!("{line}"));
        if !name.contains("##") {
            out.insert(name.to_string(), ret.to_string());
        } else if params.starts_with(&["N", "T"]) {
            for r in &ints {
                for f in ["f32", "f64"] {
                    let at = |s: &str| s.replace("##N", r[0]).replace("##F", f).replace("##", "");
                    out.insert(at(name), if ret == "T" { r[1].to_string() } else { at(ret) });
                }
            }
        }
    }
    out
}

/// Whether the C expression `x` gives a value of the C type `ty`, not one C
/// promoted to `int`: its outermost operation (parentheses around the whole
/// of it aside) is a conversion `(ty)` of one operand, a call of a helper
/// whose declaration in the runtime header returns `ty` ([`helpers`]), or a
/// temporary the function `body` declares of `ty`.
fn back_in_type(x: &str, ty: &str, body: &str, helpers: &HashMap<String, String>) -> bool {
    let x = whole(x);
    if let Some(rest) = x.strip_prefix(&format!("({ty})")) {
        let rest = rest.trim_start_matches(['~', '!', '-']);
        return ident(rest) || closes(rest, 0) || call(rest).is_some();
    }
    if let Some(name) = call(x) {
        return helpers.get(name).is_some_and(|r| r == ty);
    }
    ident(x) && (body.contains(&format!("{ty} {x} =")) || body.contains(&format!("{ty} {x};")))
}

/// `x` without the parentheses around the whole of it.
fn whole(mut x: &str) -> &str {
    while x.starts_with('(') && closes(x, 0) {
        x = &x[1..x.len() - 1];
    }
    x
}

/// Whether the `(` at `open` of `x` is closed by its last character.
fn closes(x: &str, open: usize) -> bool {
    let mut depth = 0;
    let end = x[open..].find(|c| {
        depth += i32::from(c == '(') - i32::from(c == ')');
        depth == 0
    });
    end.is_some_and(|i| i > 0 && open + i + 1 == x.len())
}

/// The name of the function `x` calls, when `x` is the whole of a call.
fn call(x: &str) -> Option<&str> {
    let open = x.find('(')?;
    (ident(&x[..open]) && closes(x, open)).then(|| &x[..open])
}

fn ident(x: &str) -> bool {
    !x.is_empty() && x.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Every operator, Core's (without a `_`: a new one fails to compile here
/// until it is put in the chain).
fn binops() -> Vec<BinOp> {
    use BinOp::*;
    let next = |op: &BinOp| match op {
        Add => Some(Sub),
        Sub => Some(Mul),
        Mul => Some(Div),
        Div => Some(Rem),
        Rem => Some(BitAnd),
        BitAnd => Some(BitOr),
        BitOr => Some(BitXor),
        BitXor => Some(Shl),
        Shl => Some(Shr),
        Shr => None,
    };
    std::iter::successors(Some(Add), next).collect()
}

fn unops() -> Vec<UnOp> {
    let next = |op: &UnOp| match op {
        UnOp::Neg => Some(UnOp::Not),
        UnOp::Not => None,
    };
    std::iter::successors(Some(UnOp::Neg), next).collect()
}

fn overflows() -> Vec<Overflow> {
    let next = |o: &Overflow| match o {
        Overflow::Checked => Some(Overflow::Known),
        Overflow::Known => Some(Overflow::Wrap),
        Overflow::Wrap => Some(Overflow::Sat),
        Overflow::Sat => None,
    };
    std::iter::successors(Some(Overflow::Checked), next).collect()
}

/// Of a primitive whose value is an integer or a `(Bool, integer)`, the
/// types of its arguments, that integer, and whether it is the pair.
/// Without a `_`: a new primitive fails to compile here until it says.
fn shape(p: &Prim) -> Option<(Vec<CTy>, IntKind, bool)> {
    let (i, f) = (Types::int, Types::float);
    match *p {
        Prim::IntAbs(k) => Some((vec![i(k)], k, false)),
        Prim::IntMin(k) | Prim::IntMax(k) | Prim::DivEuclid(k) | Prim::RemEuclid(k) => Some((vec![i(k); 2], k, false)),
        Prim::TruncToInt { from, to, .. } => Some((vec![f(from)], to, false)),
        Prim::NarrowParts { from, to } => Some((vec![i(from)], to, true)),
        Prim::Parts(_, k) => Some((vec![i(k); 2], k, true)),
        // `U32` or wider (`to_bits`, the lengths), or no integer.
        Prim::ToBits(_) | Prim::Len | Prim::StrLen | Prim::Math(..) | Prim::FromBits(_) | Prim::Slice => None,
        Prim::IntToFloat { .. } | Prim::FloatToFloat { .. } | Prim::IsNan(_) | Prim::IsFinite(_) => None,
        Prim::Fill
        | Prim::AddFrom
        | Prim::CopyFrom
        | Prim::BufFilled
        | Prim::BufZeroed
        | Prim::AssertNear
        | Prim::Check
        | Prim::Gen(_)
        | Prim::BytesDefault => None,
    }
}

/// Every primitive the rows of `std` instantiate to, at any one or two
/// numbers (or another type) as their type arguments, once each.
fn prims() -> Vec<Prim> {
    let mut s: Vec<Scalar> = INTS.map(Scalar::Int).into_iter().chain(FLOATS.map(Scalar::Float)).collect();
    s.push(Scalar::Other);
    let pairs = s.iter().flat_map(|&a| s.iter().map(move |&b| vec![a, b]));
    let args: Vec<Vec<Scalar>> = s.iter().map(|&a| vec![a]).chain(pairs).collect();
    let mut out = Vec::new();
    for p in rows().iter().flat_map(|r| args.iter().filter_map(|a| r.prim.instantiate(a))) {
        if !out.contains(&p) {
            out.push(p);
        }
    }
    out
}

/// One operation of a narrow type `k`: an operator of Core and its
/// overflow, a unary one, `as` from an integer, a primitive of `std`.
#[derive(Debug)]
enum Op {
    Bin(BinOp, Overflow),
    Un(UnOp),
    As(IntKind),
    Prim(Prim),
}

/// The operations of `k`: each operator with each overflow, `-` and `!`,
/// `as` from each integer, and every primitive whose value is of `k` or a
/// `(Bool, k)` (`trunc`, `min`, `narrow_parts`, `add_parts`, ...).
fn ops(k: IntKind) -> Vec<Op> {
    let bins = binops().into_iter().flat_map(|b| overflows().into_iter().map(move |o| Op::Bin(b, o)));
    let prims = prims().into_iter().filter(|p| shape(p).is_some_and(|s| s.1 == k)).map(Op::Prim);
    bins.chain(unops().into_iter().map(Op::Un)).chain(INTS.map(Op::As)).chain(prims).collect()
}

/// The C of `op` of the type `k`, read where its value stands in
/// `m.f(x, y) -> U32`: the operand of `as U32`, or of a pair the `.f1` of
/// the local `v` it makes (`v.1 as U32`); and the C of the body.
fn c_of(op: Op, k: IntKind) -> (String, String) {
    let ty = Types::int(k);
    let (params, pair) = match &op {
        Op::Bin(b, _) => (vec![ty, if matches!(b, BinOp::Shl | BinOp::Shr) { Types::U32 } else { ty }], false),
        Op::Un(_) => (vec![ty], false),
        Op::As(from) => (vec![Types::int(*from)], false),
        Op::Prim(p) => shape(p).map(|(a, _, pair)| (a, pair)).unwrap_or_else(|| panic!("{p:?}")),
    };
    let (p0, p1) = (params[0], *params.last().unwrap());
    let mut m = one_fn(Types::U32, lit_i32(0), vec![]);
    let pair_ty = m.tys.intern(TyKind::Tuple(Box::new([Types::BOOL, ty])));
    let t = if pair { pair_ty } else { ty };
    let (x, y) = (local(0, p0), local(1, p1));
    let value = match op {
        Op::Bin(b, o) => binary(b, o, t, x, y),
        Op::Un(u) => e(t, ExprKind::Unary(u, Box::new(x))),
        Op::As(_) => e(t, ExprKind::Cast(Box::new(x))),
        Op::Prim(prim) => {
            let args = [x, y].into_iter().take(params.len()).map(|expr| Arg { mode: Mode::Borrow, expr }).collect();
            e(t, ExprKind::Prim { prim, args })
        }
    };
    let wide = |v: Expr| Some(Box::new(e(Types::U32, ExprKind::Cast(Box::new(v)))));
    let f = &mut m.fns[0];
    for (i, t) in [p0, p1].into_iter().enumerate() {
        (f.params[i].ty, f.locals[i].ty) = (t, t);
    }
    f.locals.push(Local::value("v", t));
    f.body = Some(if pair {
        let v1 = e(ty, ExprKind::Field { base: Box::new(local(2, t)), index: 1 });
        Block { stmts: vec![Stmt { span: sp(), kind: StmtKind::Let(LocalId(2), value) }], value: wide(v1) }
    } else {
        Block { stmts: vec![], value: wide(value) }
    });
    let body = body_of_f(&emit_fn(&m)).to_string();
    let (at, end) = if pair { (".f1 = ", " });") } else { ("return ((uint32_t)", ");") };
    let line = body.lines().find_map(|l| l.split_once(at)).unwrap_or_else(|| panic!("{body}")).1;
    (line.strip_suffix(end).unwrap_or_else(|| panic!("{body}")).to_string(), body)
}

#[test]
fn every_operation_of_a_narrow_type_converts_back_to_it() {
    let h = helpers();
    for k in [IntKind::U8, IntKind::U16] {
        let (ops, cty) = (ops(k), crate::names::int_c(k));
        // Not empty: the primitives are read from the rows of std, the pairs among them.
        let narrow = ops.iter().filter(|o| matches!(o, Op::Prim(Prim::NarrowParts { .. })));
        assert_eq!(narrow.count(), INTS.len(), "{k:?}");
        for op in ops {
            let what = format!("{op:?}");
            let (x, body) = c_of(op, k);
            assert!(back_in_type(&x, cty, &body, &h), "{k:?} {what}: `{x}` is not of `{cty}`\n{body}");
        }
    }
}

/// [`back_in_type`] takes no value whose outermost operation C computes in
/// an `int`, nor a helper or a temporary of another type.
#[test]
fn a_promoted_value_is_not_back_in_its_type() {
    let h = helpers();
    let body = "uint32_t t = 0;\nuint8_t u = 0;";
    for x in [
        "(x + y)",
        "(uint8_t)x + y",
        "((uint8_t)x) + 1",
        "~x",
        "onsa__add_u8(x, y, \"\", 0) + 1",
        "t",
        "onsa__bits_f32(x)",
    ] {
        assert!(!back_in_type(x, "uint8_t", body, &h), "{x}");
    }
    for x in ["u", "((uint8_t)(x + y))", "(uint8_t)~x", "onsa__wadd_u8(x, y)", "onsa__trunc_sat_u8_f64(x)"] {
        assert!(back_in_type(x, "uint8_t", body, &h), "{x}");
    }
}
