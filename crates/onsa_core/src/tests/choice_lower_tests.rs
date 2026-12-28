//! W8-06 U7a: the lowering of a choice that binds (S-318, S-623), in an arm
//! of a `match` of a function: the number of the branch taken in a new
//! local, the first from the left that matches (each branch tested while
//! none before it matched, the last of no test), the choices of a branch
//! picked where it is taken; each binding bound to `pick(c; ...)` of the
//! places of its branches in their order (a Copy one by an alias of it and
//! a `let`, a borrow by an alias, an owned one by a `move`); what it binds
//! to no name dropped by branch or whole (U7b). The Core verified and normalized.

use super::materialize_tests::in_order;

/// §7, R-615. A choice needs places even for the parts of a constant.
#[test]
fn a_binding_choice_of_a_constant_aggregate() {
    let decl = "pub enum M { A(I32), B(I32, I32) }\nconst K: M = M.B(2, 3)\n";
    for item in [
        "pub fn f() -> I32 { match K { M.A(g) | M.B(g, _) => g } }",
        "pub flow f(x: I32 at sample) -> I32 at sample {
            let y = prev~(x)
            match K { M.A(g) | M.B(g, _) => y + (g * 2) }
        }",
        "const O: Option[M] = Some(K)
         pub fn f() -> I32 { match O { Some(M.A(g) | M.B(g, _)) => g, None => 0 } }",
        "pub fn f() -> I32 { if match K { M.A(g) | M.B(g, _) => g > 0 } { 1 } else { 0 } }",
        "pub fn f() -> [I32; 2] { par i in 0 ..< 2 { match K { M.A(g) | M.B(g, _) => g } } }",
        "pub fn f() -> I32 {
            let h = fn() -> I32 { match K { M.A(g) | M.B(g, _) => g } }
            h.()
        }",
    ] {
        super::core(&format!("{decl}{item}"));
    }
}

const SRC: &str = "pub enum E {\n  A(U32),\n  B(U32, U32),\n  C,\n}\n\
pub enum Ev {\n  A(Buf[F32]),\n  B(Buf[F32], U32),\n  C,\n}\n\
pub struct H {\n  a: Buf[F32],\n  b: Buf[F32],\n  n: U32,\n}\n\
pub fn tup(p: (U32, U32)) -> U32 {\n  match p {\n    (x, 0) | (0, x) => x,\n    _ => 9,\n  }\n}\n\
pub fn three(e: E) -> U32 {\n  match e {\n    E.A(x) | E.B(x, 0) | E.B(0, x) => x,\n    _ => 9,\n  }\n}\n\
pub fn some(o: Option[(U32, U32)]) -> U32 {\n  match o {\n    Some((x, 0) | (0, x)) => x,\n    _ => 9,\n  }\n}\n\
pub fn deep(p: ((U32, U32), (U32, U32))) -> U32 {\n  match p {\n    \
((x, 0) | (0, x), (9, _)) | ((_, 9), (x, 1) | (1, x)) => x,\n    _ => 0,\n  }\n}\n\
pub fn swap(p: (U32, U32, U32)) -> U32 {\n  match p {\n    (x, y, 0) | (y, x, 1) => x * 10 + y,\n    _ => 0,\n  }\n}\n\
pub fn indexed(xs: [(U32, U32); 4]) -> U32 {\n  match xs[1] {\n    (x, 0) | (0, x) => x,\n    _ => 9,\n  }\n}\n\
pub fn borrowed(h: H) -> U32 {\n  match h {\n    H { a: x, b: _, n: 0 } | H { a: _, b: x, n: _ } => x.len(),\n  }\n}\n\
pub fn owned(move e: Ev) -> U32 uses {Alloc} {\n  match move e {\n    Ev.A(b) | Ev.B(b, 0) => b.len(),\n    \
Ev.B(b, _) => b.len() + 1,\n    Ev.C => 0,\n  }\n}\n\
pub enum Two {\n  A(Buf[F32], Buf[F32]),\n  B(Buf[F32], Buf[F32]),\n}\n\
pub fn exits(move t: Two) -> U32 uses {Alloc} {\n  match move t {\n    Two.A(x, y) | Two.B(x, y) if {\n      \
if x.len() == 7 {\n        return 70\n      }\n      y.len() > 1\n    } => {\n      if y.len() == 8 {\n        \
return 80\n      }\n      x.len() + y.len()\n    },\n    _ => 0,\n  }\n}\n";

/// The Core of the function `t.<name>` of [`SRC`].
fn item(name: &str) -> String {
    thread_local!(static M: crate::ir::Module = crate::tests::core(SRC));
    M.with(|m| crate::dump::dump_item(m, &format!("t.{name}")))
}

/// The choice is picked after the arm's test, before its bindings: the
/// last branch is the number first, the one before it tested; a Copy
/// binding reads an alias of its `pick` (no expression reads a `Pick`).
#[test]
fn a_choice_of_two_picks_the_left_branch_that_matches() {
    let d = item("tup");
    let want = [
        "if ((p.1 == 0:U32) || (p.0 == 0:U32)) {",
        "let __choice: U32 = 1:U32",
        "if (p.1 == 0:U32) {",
        "__choice = 0:U32",
        "alias __pick: U32 = pick(__choice; p.0, p.1)",
        "let x: U32 = __pick",
    ];
    assert!(in_order(&d, &want), "{d}");
}

/// Each branch after the first is tested while none before it matched.
#[test]
fn a_branch_is_tested_while_none_before_it_matched() {
    let d = item("three");
    let want = [
        "let __choice: U32 = 2:U32",
        "if (tag(e) == 0:U8) {",
        "__choice = 0:U32",
        "if ((__choice == 2:U32) && ((tag(e) == 1:U8) && (payload(e, B, 1) == 0:U32))) {",
        "__choice = 1:U32",
        "pick(__choice; payload(e, A, 0), payload(e, B, 0), payload(e, B, 1))",
    ];
    assert!(in_order(&d, &want), "{d}");
}

#[test]
fn a_choice_in_a_payload_picks_of_its_places() {
    let d = item("some");
    let want = ["let __choice: U32 = 1:U32", "pick(__choice; payload(o, Some, 0).0, payload(o, Some, 0).1)"];
    assert!(in_order(&d, &want), "{d}");
}

/// A choice in a branch is picked where its branch is taken, its number
/// a local of the arm, and its `pick` an alt of the one around.
#[test]
fn a_choice_in_a_branch_is_picked_where_the_branch_is_taken() {
    let d = item("deep");
    let want = [
        "let __choice: U32 = 1:U32",
        "let __choice: U32 = 1:U32",
        "let __choice: U32 = 1:U32",
        "__choice = 0:U32",
        "if (__choice == 0:U32) {",
        "if (p.0.1 == 0:U32) {",
        "if (__choice == 1:U32) {",
        "if (p.1.1 == 1:U32) {",
        "pick(__choice; pick(__choice; p.0.0, p.0.1), pick(__choice; p.1.0, p.1.1))",
    ];
    assert!(in_order(&d, &want), "{d}");
}

/// Each name binds the places of its branches in their order.
#[test]
fn two_names_each_pick_their_own_places() {
    let d = item("swap");
    let want = ["pick(__choice; p.0, p.1)", "let x: U32", "pick(__choice; p.1, p.0)", "let y: U32"];
    assert!(in_order(&d, &want), "{d}");
}

/// A subject at a literal index stays a place (R-558): each alt has the
/// index, which the verified Core marks known (U6's V-10 of two alts with
/// an index checked does not arise of the lowering).
#[test]
fn the_alts_at_an_index_in_range_are_known() {
    let d = item("indexed");
    assert!(in_order(&d, &["pick(__choice; xs[known 1:U32].0, xs[known 1:U32].1)"]), "{d}");
}

/// A borrow is an alias of the `pick`; an owned binding moves it.
#[test]
fn a_borrow_aliases_the_pick_and_an_owned_binding_moves_it() {
    let d = item("borrowed");
    assert!(in_order(&d, &["alias x: Buf[F32] = pick(__choice; h.0, h.1)"]), "{d}");
    let d = item("owned");
    let want = ["let b: Buf[F32] = move pick(__choice; payload(e, A, 0), payload(e, B, 0))"];
    assert!(in_order(&d, &want), "{d}");
}

/// W8-06 U7b (decided 1, 3): an owned choice whose binding takes its `pick`
/// drops what each branch binds to no name where that branch is taken,
/// flat, after the binding: an `If` of its number, of a nested choice the
/// `&&` of the numbers, the outer first; the parts of no kind of drop none.
/// One whose bindings are all Copy drops its place once, by `__drop`.
#[test]
fn an_owned_choice_drops_its_parts_by_branch_or_whole() {
    let src = "pub struct H {\n  a: Buf[F32],\n  b: Buf[F32],\n  n: U32,\n}\n\
pub enum Ev {\n  A(Buf[F32], U32),\n  B(U32, Buf[F32]),\n}\n\
pub fn by_branch(move h: H) -> U32 uses {Alloc} {\n  match move h {\n    \
H { a: x, b: _, n: 0 } | H { a: _, b: x, n: _ } => x.len(),\n  }\n}\n\
pub fn whole(move e: Ev) -> U32 uses {Alloc} {\n  match move e {\n    Ev.A(_, n) | Ev.B(n, _) => n,\n  }\n}\n\
pub fn nested(move p: (Option[(Buf[F32], Buf[F32])], U32)) -> U32 uses {Alloc} {\n  match move p {\n    \
(Some((x, _) | (_, x)), 0) | (Some((_, x)), _) => x.len(),\n    _ => 0,\n  }\n}\n";
    let m = crate::tests::core(src);
    let d = crate::dump::dump_item(&m, "t.by_branch");
    let want = ["let x: Buf[F32] = move pick(__choice; h.0, h.1)", "drop x", "if (__choice == 0:U32) {", "drop h.1"];
    assert!(in_order(&d, &[&want[..], &["if (__choice == 1:U32) {", "drop h.0", "leave __v"]].concat()), "{d}");
    assert!(!d.contains("drop h via"), "{d}");
    let d = crate::dump::dump_item(&m, "t.whole");
    assert!(in_order(&d, &["let n: U32 = __pick", "drop e via __drop", "leave n"]), "{d}");
    assert!(!d.contains("if (__choice =="), "{d}");
    let d = crate::dump::dump_item(&m, "t.nested");
    let some = "payload(p.0, Some, 0)";
    let (outer, inner) = (d.matches("let __choice").count(), d.matches("if ((__choice").count());
    assert!(outer == 2 && inner == 2 && d.contains(&format!("drop {some}.1")), "{d}");
    // The outer second branch leaves the first `Buf`, of the outer number alone.
    let lines: Vec<&str> = d.lines().map(str::trim).collect();
    let alone = lines
        .windows(2)
        .any(|w| w[0].ends_with("== 1:U32) {") && !w[0].contains("&&") && w[1] == format!("drop {some}.0"));
    assert!(alone && d.matches(&format!("drop {some}.0")).count() == 2, "{d}");
}

/// An exit drops each owned binding of a choice once (sema has an exit of
/// it of each branch): in the guard by its `pick`, in the body itself.
#[test]
fn an_exit_drops_a_binding_of_a_choice_once() {
    let d = item("exits");
    let pick = |i: u32| format!("drop pick(__choice; payload(t, A, {i}), payload(t, B, {i}))");
    let want = [pick(0), pick(1), "return 70:U32".into(), "drop x".into(), "drop y".into(), "return 80:U32".into()];
    assert!(in_order(&d, &want.iter().map(String::as_str).collect::<Vec<_>>()), "{d}");
    assert_eq!(d.matches("drop pick(").count(), 2, "{d}");
    assert_eq!(d.lines().filter(|l| l.trim().starts_with("drop x")).count(), 2, "{d}");
}
