//! W8-06 U9h/t (R-593, S-1322): the grid of the change at the end of an
//! argument. A `move` at the end of a block, an `if` or a `match` in an
//! argument is a change made where it is written (§5.2: each arm is the
//! `let y = <the value of the arm>` written there), so the Core a call makes
//! of it is the same normalized or not, and the value is the one worked out
//! by hand (§3.5: the arguments are evaluated from left to right and all of
//! them before the call; §12.2, §5.4: a value that waits for a later
//! operand is dropped by an exit in it, once).
//!
//! The forms: the first argument (a `move` in a block, an `if`, a `match`, a
//! block of a statement, the value of a call that takes one, and the paths
//! `.h` of those) at the call, as the receiver, as the second argument and
//! as an element of a tuple, against a later argument that exits (`?`,
//! `return`), writes the whole of the variable back, or does neither; then
//! the forms of the boundary (the receiver, a field, a made value, a tuple
//! element, a loop, a closure, a literal). 148 and 19 of them give no
//! diagnostic; each of those is made as the source of a package of one
//! function and its test of 32 or fewer assertions, and run normalized and
//! not ([`onsa_tests::normalized::compare`], which fails an internal error of
//! either lowering, V-21's too), then its assertions are checked.
//!
//! The 26 forms below ([`BEFORE_U9G`]) are the ones whose lowering ended in an
//! internal error before U9g (R-593, V-11 or V-21): they must run (not report
//! a diagnostic), so the net does not go blind if the forms that write back
//! become E0702 (S-1329 decided that they do not overlap, §5.2); then those
//! forms are to be changed here to the ones that do not.

use onsa_tests::normalized;

const HEAD: &str = "pub struct H { b: Buf[F32], n: U32 }
pub struct W { h: H, buf: Buf[F32], n: U32 }
impl W {
  pub fn fin(move self, k: U32) -> U32 uses {Alloc} { self.buf.len() * 100 + k }
}
impl H {
  pub fn finh(move self, k: U32) -> U32 uses {Alloc} { self.b.len() * 100 + k }
}
pub fn mkh(n: U32) -> H uses {Alloc} { H { b: Buf.zeroed(n), n: n } }
pub fn mk(n: U32) -> W uses {Alloc} { W { h: mkh(n), buf: Buf.zeroed(n), n: n } }
pub fn consume(move w: W, k: U32) -> U32 uses {Alloc} { w.buf.len() * 100 + k }
pub fn consume2(a: U32, move w: W, k: U32) -> U32 uses {Alloc} { w.buf.len() * 100 + k + a }
pub fn consume22(move a: W, move b: W) -> U32 uses {Alloc} { a.buf.len() * 100 + b.buf.len() }
pub fn consume_h(move h: H, k: U32) -> U32 uses {Alloc} { h.b.len() * 100 + k }
pub fn ct(move p: (W, U32)) -> U32 uses {Alloc} {
  let (a, k) = move p
  a.buf.len() * 100 + k
}
pub fn idw(move w: W) -> W { w }
pub fn plus1(k: U32) -> U32 { k + 1 }
pub fn show(o: Option[U32]) -> U32 { match o { Some(v) => v, None => 9999 } }
";

/// The first argument: its name, the text, and the length of the buffer the
/// call takes of it (`n`, or 1 of the `else` arm when `c` is false).
type Len = fn(u32, bool) -> u32;
const FIRST: [(&str, &str, Len); 8] = [
    ("blk", "{ move w }", |n, _| n),
    ("if", "if c { move w } else { mk(1) }", |n, c| if c { n } else { 1 }),
    ("match", "match c { true => move w, false => mk(1) }", |n, c| if c { n } else { 1 }),
    ("stm", "{ w.n = 3\n    move w }", |n, _| n),
    ("idw", "idw(move w)", |n, _| n),
    ("idwb", "idw({ move w })", |n, _| n),
    ("ifnest", "if c { { move w } } else { { mk(1) } }", |n, c| if c { n } else { 1 }),
    ("ifblk", "{ if c { move w } else { mk(1) } }", |n, c| if c { n } else { 1 }),
];
/// The first argument that is a field (`h`) of what is moved.
const FIELD: [(&str, &str, Len); 6] = [
    ("fblk", "({ move w }).h", |n, _| n),
    ("fif", "(if c { move w } else { mk(1) }).h", |n, c| if c { n } else { 1 }),
    ("fdir", "move w.h", |n, _| n),
    ("fblkf", "{ move w.h }", |n, _| n),
    ("fiff", "if c { move w.h } else { mkh(1) }", |n, c| if c { n } else { 1 }),
    ("fidw", "idw(move w).h", |n, _| n),
];

/// A later argument: its name, its text, and its kind (`q`: `o?`; `ret` and
/// `pre`: a `return Some(3)` when `c2` is false; `nox`: no exit).
type Later = (&'static str, &'static str, &'static str);
const LATER_W: [Later; 4] = [
    ("q", "{ w = mk(5)\n    o? }", "q"),
    ("ret", "{ w = mk(5)\n    if !c2 { return Some(3) }\n    1 }", "ret"),
    ("nox", "{ w = mk(5)\n    1 }", "nox"),
    ("pre", "{ if !c2 { return Some(3) }\n    w = mk(5)\n    1 }", "pre"),
];
const LATER_H: [Later; 3] = [
    ("q", "{ w.h = mkh(5)\n    o? }", "q"),
    ("ret", "{ w.h = mkh(5)\n    if !c2 { return Some(3) }\n    1 }", "ret"),
    ("nox", "{ w.h = mkh(5)\n    1 }", "nox"),
];

/// What `show` gives of the call: 9999 of a `None`, the value of the later
/// argument (`o`, 1, or 3 of a `return`), and 100 times the length taken.
fn expect(len: u32, kind: &str, (c2, o): (bool, Option<u32>), extra: u32) -> u32 {
    match (kind, o) {
        ("q", None) => 9999,
        ("q", Some(k)) => 100 * len + k + extra,
        ("ret" | "pre", _) if !c2 => 3,
        _ => 100 * len + 1 + extra,
    }
}

/// One function `name` of the form `body` and its test of the 32 calls
/// (`n` 2 and 3, `c`, `c2`, `o`), the value of each from `len` and `kind`.
fn grid_fn(name: &str, body: &str, (len, kind, extra): (Len, &str, u32)) -> String {
    let mut src = format!(
        "{HEAD}\npub fn {name}(n: U32, c: Bool, c2: Bool, o: Option[U32]) -> Option[U32] uses {{Alloc}} {{\n  {body}\n}}\n\ntest \"t\" {{\n"
    );
    for n in [2, 3] {
        for c in [true, false] {
            for c2 in [true, false] {
                for o in [Some(1), None] {
                    let (os, e) = (
                        o.map_or("None".to_string(), |v| format!("Some({v})")),
                        expect(len(n, c), kind, (c2, o), extra),
                    );
                    src += &format!("  assert show({name}({n}, {c}, {c2}, {os})) == {e}\n");
                }
            }
        }
    }
    src + "}\n"
}

/// Every function of the grid: its name and source.
fn grid() -> Vec<(String, String)> {
    let mut out = Vec::new();
    let decl = "var w = mk(n)";
    for (f, ex, len) in FIRST {
        for (l, lex, kind) in LATER_W {
            let mut add = |family: &str, body: String, extra: u32| {
                out.push((
                    format!("{family}_{f}_{l}"),
                    grid_fn(&format!("{family}_{f}_{l}"), &body, (len, kind, extra)),
                ));
            };
            add("c", format!("{decl}\n  Some(consume({ex}, {lex}))"), 0);
            add("r", format!("{decl}\n  Some(({ex}).fin({lex}))"), 0);
            add("s", format!("{decl}\n  Some(consume2(7, {ex}, {lex}))"), 7);
            add("t", format!("{decl}\n  let t = ({ex}, {lex})\n  Some(ct(move t))"), 0);
        }
    }
    for (f, ex, len) in FIELD {
        for (l, lex, kind) in LATER_H {
            let mut add = |family: &str, body: String| {
                out.push((format!("{family}_{f}_{l}"), grid_fn(&format!("{family}_{f}_{l}"), &body, (len, kind, 0))));
            };
            add("f", format!("{decl}\n  Some(consume_h({ex}, {lex}))"));
            add("g", format!("{decl}\n  Some(({ex}).finh({lex}))"));
        }
        for (l, lex, kind) in LATER_W {
            let name = format!("fw_{f}_{l}");
            out.push((
                name.clone(),
                grid_fn(&name, &format!("{decl}\n  Some(consume_h({ex}, {lex}))"), (len, kind, 0)),
            ));
        }
    }
    out
}

/// The forms of the boundary: the name, the declarations and function, and
/// the assertions (each of one package).
fn boundary() -> Vec<(&'static str, &'static str, &'static [&'static str])> {
    const NONE: &str = "show(t(2, None)) == 9999";
    vec![
        (
            "self_block",
            "impl W {\n  pub fn go(move self, o: Option[U32]) -> Option[U32] uses {Alloc} {\n    var w = move self\n    Some(consume({ move w }, { w = mk(5)\n      o? }))\n  }\n}\npub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} { mk(n).go(o) }",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "self_recv_name",
            "impl W {\n  pub fn go(move self, o: Option[U32]) -> Option[U32] uses {Alloc} {\n    Some(self.fin(o?))\n  }\n}\npub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} { mk(n).go(o) }",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "self_recv_field",
            "impl W {\n  pub fn go(move self, o: Option[U32]) -> Option[U32] uses {Alloc} {\n    Some(self.h.finh(o?))\n  }\n}\npub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} { mk(n).go(o) }",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "direct_field_q",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(consume_h(move w.h, o?))\n}",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "field_recv_q",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(w.h.finh(o?))\n}",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "made_pair",
            "pub fn mkp(n: U32) -> (W, W) uses {Alloc} { (mk(n), mk(n + 1)) }\npub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  Some(consume(mkp(n).0, o?))\n}",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "tuple_elem_block",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var p = (mk(n), 1)\n  Some(consume({ move p.0 }, { p = (mk(5), 2)\n    o? }))\n}",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "tuple_elem_direct",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var p = (mk(n), 1)\n  Some(consume(move p.0, o?))\n}",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "two_moves_blocks",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(consume22({ move w }, { w = mk(5)\n    let _ = o?\n    move w }))\n}",
            &["show(t(2, Some(1))) == 205", NONE],
        ),
        (
            "later_in_call",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(consume({ move w }, plus1({ w = mk(5)\n    o? })))\n}",
            &["show(t(2, Some(1))) == 202", NONE],
        ),
        (
            "if_else_return",
            "pub fn t(n: U32, c: Bool, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(consume(if c { move w } else { return None }, { w = mk(5)\n    o? }))\n}",
            &[
                "show(t(2, true, Some(1))) == 201",
                "show(t(2, true, None)) == 9999",
                "show(t(2, false, Some(1))) == 9999",
            ],
        ),
        (
            "match_q_arm",
            "pub fn t(n: U32, o: Option[U32], p: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(consume(match p { Some(_) => move w, None => { return None } }, { w = mk(5)\n    o? }))\n}",
            &[
                "show(t(2, Some(1), Some(0))) == 201",
                "show(t(2, None, Some(0))) == 9999",
                "show(t(2, Some(1), None)) == 9999",
            ],
        ),
        (
            "loop_continue",
            "pub fn t(n: U32, c: Bool) -> U32 uses {Alloc} {\n  var s: U32 = 0\n  for i in 0 ..< 3 {\n    var w = mk(n + i)\n    s = s + consume({ move w }, { w = mk(5)\n      if c { continue }\n      1 })\n  }\n  s\n}",
            &["t(2, true) == 0", "t(2, false) == 201 + 301 + 401"],
        ),
        (
            "nested_blk_tail_field",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(consume_h({ ({ move w }).h }, { w = mk(5)\n    o? }))\n}",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "value_call_recv",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  let f = fn(move v: W, k: U32) -> U32 uses {Alloc} { v.buf.len() * 100 + k }\n  var w = mk(n)\n  Some(f.(({ move w }), { w = mk(5)\n    o? }))\n}",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "closure_capture",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  let g = fn(k: U32) -> U32 uses {Alloc} { k + 1 }\n  Some(consume({ move w }, g.({ w = mk(5)\n    o? })))\n}",
            &["show(t(2, Some(1))) == 202", NONE],
        ),
        (
            "variant_payload",
            "pub enum E { P(W, U32), Q }\npub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  let e = E.P({ move w }, { w = mk(5)\n    o? })\n  match e { E.P(a, k) => Some(a.buf.len() * 100 + k), E.Q => None }\n}",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "struct_lit",
            "pub struct Z { a: W, k: U32 }\npub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  let z = Z { a: { move w }, k: { w = mk(5)\n    o? } }\n  Some(z.a.buf.len() * 100 + z.k)\n}",
            &["show(t(2, Some(1))) == 201", NONE],
        ),
        (
            "array_lit",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  let a = [{ move w }, { w = mk(5)\n    let _ = o?\n    move w }]\n  Some(a[0].buf.len() * 100 + a[1].buf.len())\n}",
            &["show(t(2, Some(1))) == 205", NONE],
        ),
        (
            "block_tail_alone",
            "pub fn t(n: U32, o: Option[U32]) -> Option[U32] uses {Alloc} {\n  var w = mk(n)\n  Some(consume({ move w }, { w = mk(5)\n    o? }))\n}",
            &["show(t(2, Some(1))) == 201"],
        ),
    ]
}

/// The forms whose lowering ended in an internal error before U9g (R-593):
/// 18 of the grid (`c`, `r` and `s` of `blk` and `stm`, of the later
/// arguments that exit or write before `pre`) and 8 of the boundary.
fn before_u9g(name: &str) -> bool {
    const BOUNDARY: [&str; 8] = [
        "closure_capture",
        "block_tail_alone",
        "later_in_call",
        "loop_continue",
        "self_block",
        "tuple_elem_block",
        "two_moves_blocks",
        "value_call_recv",
    ];
    let mut parts = name.split('_');
    let (family, first, later) = (parts.next(), parts.next(), parts.next());
    let grid = matches!(family, Some("c" | "r" | "s"))
        && matches!(first, Some("blk" | "stm"))
        && matches!(later, Some("pre" | "q" | "ret"))
        && parts.next().is_none();
    grid || BOUNDARY.contains(&name)
}

/// The sources of the grid and of the boundary: name, text.
fn sources() -> Vec<(String, String)> {
    let mut out = grid();
    for (name, decls, tests) in boundary() {
        let tests = tests.iter().map(|t| format!("  assert {t}\n")).collect::<String>();
        out.push((name.to_string(), format!("{HEAD}\n{decls}\n\ntest \"t\" {{\n{tests}}}\n")));
    }
    out
}

/// The forms that report no diagnostic run the same normalized and not (no
/// internal error of V-21 or V-11 either) and every assertion holds, to the
/// value worked out by hand: the forms of [`before_u9g`] all among them.
#[test]
fn the_change_at_the_end_of_an_argument_is_the_same_normalized_or_not() {
    let sources = sources();
    let before: Vec<_> = sources.iter().filter(|(n, _)| before_u9g(n)).map(|(n, _)| n.as_str()).collect();
    assert_eq!(before.len(), 26, "the forms of before U9g: {before:?}");
    let (ran, checked) = onsa_diag::stack::run(|| {
        let (mut ran, mut checked, mut failures) = (Vec::new(), Vec::new(), Vec::new());
        for (name, src) in &sources {
            let input = onsa_driver::PackageInput::single_file(format!("{name}.onsa"), src);
            match normalized::records(name, input) {
                Ok(Some(records)) if records.iter().all(|r| r.ends_with(normalized::PASSED)) => ran.push(name.as_str()),
                Ok(Some(records)) => failures.push(format!("{name}: a test fails: {records:?}")),
                Ok(None) => checked.push(name.as_str()),
                Err(e) => failures.push(e),
            }
        }
        assert!(failures.is_empty(), "{} forms differ:\n{}", failures.len(), failures.join("\n"));
        (ran, checked)
    });
    let lost: Vec<_> = before.iter().filter(|n| !ran.contains(n)).collect();
    assert!(lost.is_empty(), "the forms of before U9g that report a diagnostic now (S-1329, §5.2): {lost:?}");
    eprintln!("{} forms ran, {} report a diagnostic", ran.len(), checked.len());
    assert!(
        ran.len() >= 100 && ran.len() + checked.len() == sources.len(),
        "{} ran, {checked:?} report a diagnostic",
        ran.len()
    );
}
