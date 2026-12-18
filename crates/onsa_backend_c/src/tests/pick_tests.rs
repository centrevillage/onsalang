//! The C of a `Place::Pick` (W8-06 U6, `emit/fns/place.rs`): before the
//! statement it is the top of the place of, a pointer of the qualifier of
//! its use set by a `switch` on its choice, a case by alt and the last
//! `default`; an inner `Pick` puts its own `switch` before; the index of
//! an alt is checked in its case alone; the statement reads `(*onsa__pN)`.

use onsa_core::*;

use super::{body_of_f, e, emit_fn, emit_normal, enum_e, local, one_fn, sp};

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn n(v: i128) -> Expr {
    e(Types::U32, ExprKind::Lit(Lit::Int(v)))
}

fn fld(p: Place, i: u32) -> Place {
    Place::Field(Box::new(p), i)
}

/// The locals of `m.f(x: U32, y: U32) -> U32` past its parameters.
const C: u32 = 2;
const D: u32 = 3;
const P: u32 = 4;
const A: u32 = 5;
const W: u32 = 6;
const G: u32 = 8;

fn pick(c: u32, alts: Vec<Place>) -> Place {
    Place::Pick { choice: Box::new(local(c, Types::U32)), alts }
}

/// The C of the body of `m.f { let c = x; let d = y; let p = (1, 2, 3); stmts; value }`.
fn body(stmts: Vec<Stmt>, value: Expr) -> String {
    body_of(|_, _| stmts, value, true)
}

/// [`body`] of the statements `make` makes of the types `[U32; 2]` and
/// `([U32; 2], [U32; 2])`, verified when `verified` (a `Move` of an array,
/// Copy, is not: the C of a `Move` is of its place whatever its type).
fn body_of(make: impl FnOnce(CTy, CTy) -> Vec<Stmt>, value: Expr, verified: bool) -> String {
    let mut m = one_fn(Types::U32, value, vec![enum_e()]);
    let p = m.tys.intern(TyKind::Tuple(Box::new([Types::U32; 3])));
    let arr = m.tys.intern(TyKind::Array(Types::U32, 2));
    let q = m.tys.intern(TyKind::Tuple(Box::new([arr, arr])));
    let f = &mut m.fns[0];
    f.locals.extend([
        Local::value("c", Types::U32),
        Local::value("d", Types::U32),
        Local::value("p", p),
        Local { name: "a".into(), ty: Types::U32, kind: LocalKind::Alias { write: false } },
        Local { name: "w".into(), ty: Types::U32, kind: LocalKind::Alias { write: true } },
        Local::value("q", q),
        Local::value("g", arr),
    ]);
    let tuple = e(p, ExprKind::Tuple(vec![n(1), n(2), n(3)]));
    let head = [(C, local(0, Types::U32)), (D, local(1, Types::U32)), (P, tuple)];
    let b = f.body.as_mut().unwrap();
    b.stmts = head.into_iter().map(|(l, x)| st(StmtKind::Let(LocalId(l), x))).chain(make(arr, q)).collect();
    match verified {
        true => body_of_f(&emit_normal(m)).to_string(),
        false => {
            m.facts = layout::Facts::default();
            m.fill_all_facts();
            body_of_f(&emit_fn(&m)).to_string()
        }
    }
}

/// A `switch` of the pointer `name` of `ty` on `c`, of the alts `alts`.
fn switch(qualifier: &str, name: &str, c: &str, alts: &[&str]) -> String {
    let mut s = format!("{qualifier}uint32_t* {name};\n  switch ({c}) {{\n");
    for (k, a) in alts.iter().enumerate() {
        match k + 1 == alts.len() {
            true => s += &format!("    default: {name} = &{a};\n"),
            false => s += &format!("    case {k}: {name} = &{a}; break;\n"),
        }
    }
    s + "  }\n"
}

/// An alias of a `Pick` of a `Pick`: the inner `switch` first, the outer
/// of the inner pointer, the alias of the outer, of its qualifier.
#[test]
fn an_alias_of_a_nested_pick_is_set_by_a_switch_of_each() {
    let nested = || {
        pick(
            C,
            vec![
                pick(D, vec![fld(Place::Local(LocalId(P)), 0), fld(Place::Local(LocalId(P)), 1)]),
                fld(Place::Local(LocalId(P)), 2),
            ],
        )
    };
    let c = body(vec![st(StmtKind::Alias(LocalId(A), nested()))], local(A, Types::U32));
    let inner = switch("const ", "onsa__p", "c", &["p.f0", "p.f1"]);
    let outer = switch("const ", "onsa__p__1", "c", &["(*onsa__p)", "p.f2"]);
    let inner = inner.replace("switch (c)", "switch (d)");
    assert!(c.contains(&format!("{inner}  {outer}  const uint32_t* a = &(*onsa__p__1);")), "{c}");
    // Written through: no `const`, of the inner one too.
    let stmts = vec![st(StmtKind::Alias(LocalId(W), nested())), st(StmtKind::Assign(Place::Local(LocalId(W)), n(9)))];
    let c = body(stmts, n(0));
    assert!(
        c.contains("  uint32_t* onsa__p;")
            && c.contains("  uint32_t* onsa__p__1;")
            && !c.contains("const uint32_t* onsa__p"),
        "{c}"
    );
}

/// A `Move` of a `Pick` reads through a `const` pointer.
#[test]
fn a_move_of_a_pick_reads_through_its_pointer() {
    let p = |i| fld(Place::Local(LocalId(P)), i);
    let c = body_of(|_, _| Vec::new(), e(Types::U32, ExprKind::Move(pick(C, vec![p(0), p(1)]))), false);
    assert!(c.contains(&format!("{}  return (*onsa__p);", switch("const ", "onsa__p", "c", &["p.f0", "p.f1"]))), "{c}");
}

/// An alt at a checked index is checked in its case alone.
#[test]
fn the_index_of_an_alt_is_checked_in_its_case() {
    let g = |i, b| Place::Index(Box::new(Place::Local(LocalId(G))), Box::new(i), sp(), b);
    let make = |arr, _| {
        vec![
            st(StmtKind::Let(LocalId(G), e(arr, ExprKind::Repeat { elem: Box::new(n(0)), n: 2 }))),
            st(StmtKind::Alias(
                LocalId(A),
                pick(C, vec![g(local(D, Types::U32), Bounds::Checked), g(n(0), Bounds::Known)]),
            )),
        ]
    };
    let c = body_of(make, local(A, Types::U32), true);
    let case = c.lines().find(|l| l.contains("case 0: onsa__p =")).unwrap_or_else(|| panic!("{c}"));
    assert!(case.contains("onsa__idx("), "{c}");
    assert_eq!(c.matches("onsa__idx(").count(), 1, "{c}");
}
