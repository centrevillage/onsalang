//! The lengths of the fields of the states guessed and proved, and the sums
//! they prove not to overflow (`bounds/guess.rs`, V-41, R-639), of flows
//! lowered from a source: each form of a counter whose sums are `Known`, and
//! each near it whose sum may overflow or whose field may be the greatest of
//! its type. The verifier takes a sum `Known` exactly where the stage makes
//! it so, and rejects a record a write breaks (V-26). A write added by hand
//! to the later Core takes the guess back, and so does a chain of fields
//! longer than the walks, of the flow it is in only.

use onsa_diag::{FileId, Span};

use crate::Rule;
use crate::ir::*;
use crate::verify::verify_form;
use crate::walk::{
    ChildMut, PartMut, Role, block_children_mut, expr_children_mut, place_children_mut, stmt_children_mut,
};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

/// Each `+` of an integer of a function of `m`, its overflow changed by `f`.
fn each_sum(m: &mut Module, f: &mut dyn FnMut(&mut Overflow)) {
    fn child(tys: &Types, c: ChildMut<'_>, f: &mut dyn FnMut(&mut Overflow)) {
        match c {
            ChildMut::Expr(e, ..) => {
                if tys.is_int(e.ty)
                    && let ExprKind::Binary { op: BinOp::Add, overflow, .. } = &mut e.kind
                {
                    f(overflow);
                }
                expr_children_mut(e, &mut |c| child(tys, c, f));
            }
            ChildMut::Block(b, ..) => block(tys, b, f),
            ChildMut::Place(p, role) => place_children_mut(p, role, &mut |c| child(tys, c, f)),
        }
    }
    fn block(tys: &Types, b: &mut Block, f: &mut dyn FnMut(&mut Overflow)) {
        block_children_mut(b, Role::Read, &mut |p| match p {
            PartMut::Stmt(s) => stmt_children_mut(s, &mut |c| child(tys, c, f)),
            PartMut::Value(e, _) => child(tys, ChildMut::Expr(e, crate::walk::Eval::Always, Role::Read), f),
        });
    }
    for i in 0..m.fns.len() {
        if let Some(mut b) = m.fns[i].body.take() {
            block(&m.tys, &mut b, f);
            m.fns[i].body = Some(b);
        }
    }
}

/// What the verifier says of `m`, its table of what a call writes made again.
fn verified(m: &Module) -> Result<(), Rule> {
    verify_form(m, m.form).map_err(|e| e.rule)
}

/// Of a flow `f(x: U32 at sample, g: Bool at sample, len: U32 at param)` of the
/// body `body`, each `+` of the source in order: `K`, the stage made it
/// `Known`; `p`, it did not (no field of a length is read above it), though
/// the verifier takes it so; `c`, the verifier rejects it `Known` (V-41).
fn sums(body: &str) -> String {
    let src = format!(
        "use std.math.{{max, min}}\npub flow f(x: U32 at sample, g: Bool at sample, len: U32 at param) -> U32 at sample {{\n{body}\n}}\n"
    );
    let m = crate::tests::core(&src);
    let mut known = Vec::new();
    each_sum(&mut m.clone(), &mut |o| known.push(*o == Overflow::Known));
    let of = |i: usize| {
        let (mut one, mut at) = (m.clone(), 0);
        each_sum(&mut one, &mut |o| (*o, at) = (if at == i { Overflow::Known } else { *o }, at + 1));
        match (known[i], verified(&one)) {
            (true, Ok(())) => 'K',
            (false, Ok(())) => 'p',
            (false, Err(Rule::V41)) => 'c',
            r => panic!("{i}: {r:?}: {body}"),
        }
    };
    (0..known.len()).map(of).collect()
}

/// A counter of the body of `sums`: `n`, its next value of `next`, from `init`.
fn counter(init: &str, next: &str) -> String {
    format!("  let n: U32 = prev~(^next{init})\n  let next = {next}\n  n")
}

const MAX: u32 = u32::MAX;

/// The counters that are never the greatest of `U32`: their sums do not overflow.
#[test]
fn the_sums_of_a_counter_below_the_greatest_are_known() {
    let wrapped = "if n + 1 >= len { 0 } else { n + 1 }";
    for (init, next) in [
        ("", wrapped),
        (", 7", wrapped),
        (", 4294967294", wrapped),
        ("", "if len <= n + 1 { 0 } else { n + 1 }"),
        ("", "if 1 + n < len { 1 + n } else { 0 }"),
        ("", "if g { 0 } else if n + 1 >= len { 0 } else { n + 1 }"),
        ("", "if g { x % 5 } else if n + 1 >= len { 0 } else { n + 1 }"),
        ("", "if g { (n + 1) % 8 } else { n }"),
        ("", "if g { min(n + 1, 4294967294) } else { n }"),
        ("", "max(n + 1, x) % len"),
        ("", "(n + 1) % 8"),
    ] {
        let known = sums(&counter(init, next));
        assert!(!known.is_empty() && known.chars().all(|k| k == 'K'), "{init} {next}: {known}");
    }
}

/// Near them: the greatest is a value of the state, or the literal is more
/// than one below it. The `n + 1` that may panic stays checked; that of the
/// other arm does not overflow, as the one of the condition did not.
#[test]
fn a_sum_that_may_overflow_stays_checked() {
    for (want, init, next) in [
        // `len` may be the greatest, and so then `n`.
        ("cp", "", "if n + 1 > len { 0 } else { n + 1 }"),
        ("cp", "", "if n + 1 <= len { n + 1 } else { 0 }"),
        // From the greatest.
        ("cp", ", 4294967295", "if n + 1 >= len { 0 } else { n + 1 }"),
        // Below the greatest by one, not by two.
        ("cK", "", "if n + 2 >= len { 0 } else { n + 2 }"),
        ("cp", "", "if n + 1 >= len { 0 } else { n + 2 }"),
        // No condition, or one of another value.
        ("c", "", "n + 1"),
        ("c", "", "if g { 0 } else { n + 1 }"),
        ("cc", "", "if x + 1 >= len { 0 } else { n + 1 }"),
        ("cc", "", "if n +% 1 >= len { 0 } else { n + 1 }"),
        // Written an input in one arm, or one that may be the greatest.
        ("cp", "", "if g { x } else if n + 1 >= len { 0 } else { n + 1 }"),
        ("c", "", "max(n + 1, x)"),
    ] {
        assert_eq!(sums(&counter(init, next)), want, "{init} {next}");
    }
}

/// A field rests on the guess of another, kept with it and given up with it;
/// a sum of two keys is of no rule.
#[test]
fn a_guess_rests_on_another() {
    let two = |a: &str| {
        format!("  let n: U32 = prev~(^next)\n  let next = {a}\n  let m = prev~(n)\n  let k = prev~(m)\n  (k + 1) % 9")
    };
    assert_eq!(sums(&two("if n + 1 >= len { 0 } else { n + 1 }")), "KKK");
    assert_eq!(sums(&two("if n + 1 > len { 0 } else { n + 1 }")), "cpc");
    assert_eq!(sums(&two("if g { x } else { n }")), "c");
    // Each keeps the other.
    let swap = "  let a: U32 = prev~(^p)\n  let b: U32 = prev~(^q)\n  let p = if g { b } else { 3 }\n  \
                let q = if g { a } else { 5 }\n  ((a + 1) % 7) * ((b + 1) % 7)";
    assert_eq!(sums(swap), "KK");
    assert_eq!(sums(&swap.replace("else { 5 }", "else { x }")), "cc");
    assert_eq!(sums("  let a = prev~(x % 9)\n  let b = prev~(x % 9)\n  (a + b) % 5"), "c");
}

/// Of `U8` and `U16` below the greatest of each; of the signed and the wider none.
#[test]
fn the_types_of_a_guess() {
    let of = |ty: &str| {
        let src = format!(
            "pub flow f(len: {ty} at param) -> {ty} at sample {{\n  let n: {ty} = prev~(^next)\n  \
             let next: {ty} = if n + 1 >= len {{ 0 }} else {{ n + 1 }}\n  n\n}}\n"
        );
        let (mut m, mut known) = (crate::tests::core(&src), Vec::new());
        each_sum(&mut m, &mut |o| known.push(*o == Overflow::Known));
        known
    };
    for (ty, known) in [("U8", true), ("U16", true), ("U32", true), ("U64", false), ("I32", false)] {
        assert_eq!(of(ty), [known, known], "{ty}");
    }
}

/// The counter of the replicas of a `par~` and of a flow called, whose
/// states are types of their own, and a `reset_if~` of it.
#[test]
fn the_counters_of_the_parts_of_a_flow() {
    let counter = "flow c(len: U32 at param) -> U32 at sample {\n  let n: U32 = prev~(^next)\n  \
                   let next = if n + 1 >= len { 0 } else { n + 1 }\n  n\n}\n";
    for call in ["c~(len)", "sum(par~ i in 0 ..< 3 { c~(len) })", "c~(len).reset_if~(g)", "c~(len).when~(g)"] {
        let src = format!(
            "use std.math.sum\n{counter}pub flow f(g: Bool at sample, len: U32 at param) -> U32 at sample {{\n  {call}\n}}\n"
        );
        let d = crate::dump::dump(&crate::tests::core(&src));
        assert!(d.contains("+! 1:U32) >= "), "{call}: {d}");
        assert!(!d.contains(" + 1:U32) >= "), "{call}: {d}");
    }
}

/// Uses of the counter `c` in the other forms of a body.
const FORMS: [&str; 4] = [
    "pub flow f(g: Bool at sample, len: U32 at param) -> U32 at sample {\n  if~ g { c~(len) } else { c~(len) + 9 }\n}",
    "pub flow f(x: U32 at sample, len: U32 at param) -> U32 at sample {\n  match~ x { 0 => c~(len), _ => c~(len) + 9 }\n}",
    "pub flow f(len: U32 at param) -> U32 at sample {\n  c~(len).down~(4) at sample\n}",
    "pub flow f(e: U32 at event) -> U32 at sample {\n  let n: U32 = prev~(^next)\n  \
     let next = if n + 1 >= e { 0 } else { n + 1 }\n  n at sample\n}",
];

/// The counter written in the other stages and forms of a body: the stage of an
/// event, a `.down~`, an arm of an `if~` and of a `match~`. No sum of its
/// condition is checked.
#[test]
fn the_counters_of_the_other_forms() {
    let counter = "flow c(len: U32 at param) -> U32 at sample {\n  let n: U32 = prev~(^next)\n  \
                   let next = if n + 1 >= len { 0 } else { n + 1 }\n  n\n}\n";
    for f in FORMS {
        let d = crate::dump::dump(&crate::tests::core(&format!("{counter}{f}\n")));
        assert!(d.contains("+! 1:U32) >= "), "{f}: {d}");
        assert!(!d.contains(" + 1:U32) >= "), "{f}: {d}");
    }
}

/// A guess is a length as any other of a field: the index of a `U8` counter is
/// proved of an array of 255, and of one of 254 it is not (V-25).
#[test]
fn an_index_of_a_guessed_field() {
    for (n, known) in [(255, true), (254, false)] {
        let src = format!(
            "const T: [U32; {n}] = [7; {n}]\npub flow f(len: U8 at param) -> U32 at sample {{\n  \
             let n: U8 = prev~(^next)\n  let next: U8 = if n + 1 >= len {{ 0 }} else {{ n + 1 }}\n  T[n as U32]\n}}\n"
        );
        let mut m = crate::tests::core(&src);
        let d = crate::dump::dump(&m);
        assert_eq!(d.contains("T[known "), known, "{n}: {d}");
        assert_eq!(verified(&m), Ok(()));
        // The index `Known` of no record of the field is rejected.
        each_sum(&mut m, &mut |o| *o = Overflow::Checked);
        m.flows.iter_mut().flat_map(|f| &mut f.states).flat_map(|s| &mut s.1).for_each(|f| f.inferred = None);
        assert_eq!(verified(&m), if known { Err(Rule::V25) } else { Ok(()) }, "{n}");
    }
}

/// A guess for `n` must leave the first pass's tighter bound on `m` intact.
#[test]
fn a_guess_keeps_an_inferred_index() {
    let src = "const T4: [U32; 4] = [1, 2, 3, 4]\n\
               pub flow f() -> U32 at sample {\n  let n: U32 = prev~(^next)\n  \
               let next = if n + 1 >= 4 { 0 } else { n + 1 }\n  let m: U32 = prev~(^mm)\n  \
               let mm = (m + 1) % 4\n  T4[m] +% n\n}\n";
    let d = crate::dump::dump(&crate::tests::core(src));
    assert!(d.contains("T4[known "), "{d}");
}

/// The remainder fits, but it is not a key (V-41).
#[test]
fn a_sum_of_a_remainder_stays_checked() {
    let body = "  let n: U32 = prev~(^next)\n  let next = if n + 1 >= len { 0 } else { n + 1 }\n  (n % 4) + 1";
    assert_eq!(sums(body), "KKc");
}

const HOLD: &str = "pub flow f(len: U32 at param) -> U32 at sample {\n  let n: U32 = prev~(^next)\n  \
                    let next = if n + 1 >= len { 0 } else { n + 1 }\n  n\n}\n";

/// The record and the sums of `HOLD` of the later Core with `add` (given the
/// state) at the end of its `tick`, of the stage run again from no guess.
fn again(add: impl FnOnce(&mut FnDef, &Expr) -> Vec<Stmt>) -> (Option<u32>, Vec<bool>) {
    let mut m = crate::tests::core(HOLD);
    let tick = m.fns.iter_mut().find(|f| f.name == "t.f.__tick").expect("tick");
    let p = &tick.params[0];
    let s = Expr::new(p.ty, sp(), ExprKind::Local(p.local));
    let stmts = add(tick, &s);
    tick.body.as_mut().expect("a body").stmts.extend(stmts);
    each_sum(&mut m, &mut |o| *o = Overflow::Checked);
    let clear = |m: &mut Module| {
        m.flows.iter_mut().flat_map(|f| &mut f.states).flat_map(|s| &mut s.1).for_each(|f| f.inferred = None);
    };
    clear(&mut m);
    crate::bounds::module(&mut m);
    m.writes = Default::default();
    assert_eq!(verified(&m), Ok(()));
    let mut known = Vec::new();
    each_sum(&mut m, &mut |o| known.push(*o == Overflow::Known));
    let of = |m: &Module| m.flows[0].states[0].1.iter().find_map(|f| f.inferred);
    // A record a write breaks is rejected, and so is a sum of none.
    if known.contains(&true) && of(&m).is_some() {
        let mut none = m.clone();
        clear(&mut none);
        assert_eq!(verified(&none), Err(Rule::V41));
    }
    (of(&m), known)
}

/// The place of the counter `n` in the state `s` (field 1, past `len`).
fn n(s: &Expr) -> Place {
    Place::Field(Box::new(s.as_place().expect("a place")), 1)
}

fn stmt(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

/// A write of the greatest value, or one through an alias, takes the guess
/// back; one below it does not.
#[test]
fn a_write_of_the_greatest_takes_the_guess_back() {
    let write = |v: u32| {
        move |_: &mut FnDef, s: &Expr| {
            let v = Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(i128::from(v))));
            vec![stmt(StmtKind::Assign(n(s), v))]
        }
    };
    assert_eq!(again(|_, _| Vec::new()), (Some(MAX), vec![true, true]));
    assert_eq!(again(write(MAX - 1)), (Some(MAX), vec![true, true]));
    assert_eq!(again(write(MAX)), (None, vec![false, false]));
    let alias = |write: bool| {
        move |f: &mut FnDef, s: &Expr| {
            let a = LocalId(f.locals.len() as u32);
            f.locals.push(Local { name: "a".into(), ty: Types::U32, kind: LocalKind::Alias { write } });
            vec![stmt(StmtKind::Alias(a, n(s)))]
        }
    };
    assert_eq!(again(alias(true)), (None, vec![false, false]));
    assert_eq!(again(alias(false)), (Some(MAX), vec![true, true]));
}

/// The writes of a function that names the field in a literal of the state
/// alone are counted: here of `__ctl`, which writes the field `len` only.
#[test]
fn a_literal_of_the_state_takes_the_guess_back() {
    for (v, known) in [(MAX - 1, true), (MAX, false)] {
        let mut m = crate::tests::core(HOLD);
        let fields = match &m.types[m.flows[0].states[0].0.0 as usize].kind {
            TypeDefKind::Struct { fields } => fields.iter().map(|f| f.1).collect::<Vec<_>>(),
            k => panic!("{k:?}"),
        };
        let ctl = m.fns.iter_mut().find(|f| f.name == "t.f.__ctl").expect("ctl");
        let state = ctl.params[0].ty;
        let l = LocalId(ctl.locals.len() as u32);
        ctl.locals.push(Local { name: "o".into(), ty: state, kind: LocalKind::Value });
        let of = |(i, ty): (u32, CTy)| {
            let lit =
                if ty == Types::U32 { Lit::Int(i128::from(if i == 1 { v } else { 0 })) } else { Lit::Bool(false) };
            (i, Expr::new(ty, sp(), ExprKind::Lit(lit)))
        };
        let TyKind::Struct(ty) = *m.tys.kind(state) else { panic!("a struct") };
        let lit = ExprKind::Struct { ty, fields: (0..).zip(fields).map(of).collect() };
        let s = stmt(StmtKind::Let(l, Expr::new(state, sp(), lit)));
        ctl.body.as_mut().expect("a body").stmts.insert(0, s);
        each_sum(&mut m, &mut |o| *o = Overflow::Checked);
        m.flows[0].states[0].1.iter_mut().for_each(|f| f.inferred = None);
        crate::bounds::module(&mut m);
        m.writes = Default::default();
        assert_eq!(verified(&m), Ok(()), "{v}");
        let mut sums = Vec::new();
        each_sum(&mut m, &mut |o| sums.push(*o == Overflow::Known));
        assert_eq!(sums, [known, known], "{v}");
    }
}

/// A statement of a sum alone is dropped with its check, and stays with it.
#[test]
fn a_statement_of_a_known_sum_is_dropped() {
    let of = |op: &str| {
        let next = format!("if n + 1 {op} len {{ 0 }} else {{ n + 1 }}\n  let _ = n + 1");
        sums(&counter("", &next))
    };
    assert_eq!(of(">="), "KK");
    assert_eq!(of(">"), "cpc");
}

/// V-26 of a record a write breaks: of a counter that may be the greatest.
#[test]
fn a_record_a_write_breaks_is_rejected() {
    let mut m = crate::tests::core(&HOLD.replace(">=", ">"));
    m.flows[0].states[0].1[1].inferred = Some(MAX);
    assert_eq!(verified(&m), Err(Rule::V26));
}

/// V-41 is of a `+` of a key and a literal alone: of another operation or
/// form `Known`, though it does not overflow, the Core is rejected.
#[test]
fn a_known_operation_of_another_form_is_rejected() {
    let of = |body: &str, op: BinOp| {
        let mut m = crate::tests::core(&format!("pub fn f(a: U32, b: U32) -> U32 {{\n  {body}\n}}\n"));
        let f = m.fns.iter_mut().find(|f| f.name == "t.f").expect("f");
        let e = f.body.as_mut().and_then(|b| b.value.as_mut()).expect("a value");
        let ExprKind::Binary { op: found, overflow, .. } = &mut e.kind else { panic!("{e:?}") };
        assert_eq!(*found, op);
        *overflow = Overflow::Known;
        verified(&m)
    };
    assert_eq!(of("(a % 4) * 2", BinOp::Mul), Err(Rule::V41));
    assert_eq!(of("(a % 4) + (b % 4)", BinOp::Add), Err(Rule::V41));
    assert_eq!(of("a / 2", BinOp::Div), Err(Rule::V41));
    assert_eq!(of("a + 1", BinOp::Add), Err(Rule::V41));
}

/// A chain of fields an input is at the end of breaks one guess a walk: of
/// more than the walks, the guesses of the function are given up, and those
/// of another flow are not. Of any length no sum that may overflow is known.
#[test]
fn a_chain_of_fields_ends() {
    let of = |links: usize| {
        let mut src = String::from("pub flow c(x: U32 at sample) -> U32 at sample {\n  let a0 = prev~(x)\n");
        (1..=links).for_each(|i| src.push_str(&format!("  let a{i} = prev~(a{})\n", i - 1)));
        src.push_str(&format!(
            "  let n: U32 = prev~(^next)\n  let next = if n + 1 >= 5 {{ 0 }} else {{ n + 1 }}\n  ((a{links} + 1) % 5) + n\n}}\n"
        ));
        let mut m = crate::tests::core(&format!("{src}{HOLD}"));
        let mut known = Vec::new();
        each_sum(&mut m, &mut |o| known.push(*o == Overflow::Known));
        known
    };
    // The sums of `c` (its two, that of the chain and its last), then those of `f`.
    for links in [0, 1, 6] {
        assert_eq!(of(links), [true, true, false, false, true, true], "{links}");
    }
    for links in [7, 8, 40] {
        assert_eq!(of(links), [false, false, false, false, true, true], "{links}");
    }
}
