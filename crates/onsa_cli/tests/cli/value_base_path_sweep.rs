//! A path (a field, a tuple element, an index) or a view over a base that is no place, swept by layers from a
//! fixed seed (spec §5.2, §5.3, §5.4, §12.2, §18.1; S-1291; W8-04 U13-3/t; the generator of the break of U11 and
//! U12, ported to Rust).
//!
//! The bases are a place (a `move` parameter, a borrowed one, an `inout` one, a local), a call, a literal, a `?`,
//! a block, nested blocks, an `if` and a `match` (whose tails are places, values or both, and some with a `move`).
//! The paths are over arrays, structs, tuples and `Option`s that hold a `Buf`, ending in an element (`[k]`), an
//! element's field (`[k].b`), or a field (`.xs`, `.n`), with the index a literal or a variable. The positions
//! the path stands in are consuming ones (a `let`, a `var`, `let _`, an argument, a `move` argument, a returned
//! value, a literal's element, an assignment, a `match` heading, a `for` source, a receiver of `move self`, a
//! destructuring), borrowing ones (an argument, a receiver, a view `slice` and a `Span` argument, a field read)
//! and Copy ones (the path ends in a `U32`).
//!
//! What the spec fixes, and so what is compared:
//!
//! - A value that is no place, taken out by a path that holds an index and ends in an `Affine` value, in a
//!   consuming position, is E0711, and a candidate cannot take it back (§5.2: "配列の要素は基によらず取り出せない
//!   （`move xs[i]`・`take(f()[i])` は E0711）"; §18.1: a candidate leaves no diagnostic of its stage, and none
//!   can, so there is none). One diagnostic for each function.
//! - A `move` on a field path of a value that is no place (`move (if c { a } else { b }).b`) is E0711 (§5.2: the
//!   operand of a `move` is a place, "ブロック、`if`・`match`" are not), and where it has a candidate, applying it
//!   leaves no E0711 (§18.1). S-1291 and S-1292 hold the form and the number of the candidates, so neither is
//!   compared.
//! - A borrowing position and a Copy one (the path ends in a `Copy` value, which is "the field read", §5.2) of a
//!   base that is no place is no error: the check gives no diagnostic, the lowering goes through, the test runs
//!   and the value is the model's, and it leaves no `Buf` (`run_tests` makes a `Buf` left an internal error,
//!   §12.2).
//! - A `move` in a tail of a block, `if` or `match` that is the base of a path in a borrowing or Copy position is
//!   E0703 with the candidate that deletes the `move` (§5.2: "それ以外の位置（…添字の式とその基、フィールドを読む基…、
//!   借用と `inout` の引数）に置いたブロックの末尾の `move` は E0703 で、…その `move` を消す修正候補を示す"). A unit stops
//!   at its first error (§18.1, `tests/spec/negative/move_tail_unconsumed.onsa`), so the number of E0703 of a
//!   function with several such tails is not compared: the candidates are applied again until none is left.
//!
//! The path stands by itself or as a tail of a block, an `if` or a `match` whose other tail is a path over a place
//! (`Wrap`; §5.2: "ブロックの末尾の式は、そのブロックが置かれた位置を継ぐ"), which is the form where a value made
//! under an index waits to the end of a tail (the temporaries of §12.2).
//!
//! Left out of the sample (`Why`, counted by `layers_of_the_sample`), each for a reason the oracle here does not
//! cover: a consuming position of a base that is a place (E0711 for an element, §5.2, but the oracle here is the
//! base that is no place); a field of a value that is no place, consumed with no `move` (§5.2: a tail inherits the
//! position, so an `Affine` variable in a tail needs a `move` and a value made does not; the forms of the tails
//! and their candidates are other cases, `tests/spec/negative/path_base_affine_places.onsa`); a `move` in a tail
//! where the path is taken out of the consuming position (two errors, E0703 for the tail and E0711 for the element,
//! and a unit stops at its first, §18.1, which does not say which comes first); a block with a `let` as the base in
//! a borrowing or Copy position (E0716 where the tail, not Copy, is a binding declared in the block, §5.2).
//!
//! The cases are drawn by layers (the kind of the base, of the position and of the path, and whether the path is a
//! tail), a fixed number from each layer that has cases, from the whole space with a fixed seed (`Rng`), about fifty
//! functions to a package so that the analysis of `std` is made once for each package, and kept in memory
//! (`rules/common.md` 3.7). A package that fails is run again one case at a time to name the cases.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};

use crate::test_support::sweep::{Checked, Diag, Rng, Texts, apply_fix_texts, check_input, input_of};

// ---------------------------------------------------------------------------------------------- the space

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rt {
    Buf,
    H,
    Tb,
    Arr,
    Ob,
    U32,
}

impl Rt {
    fn red(self) -> &'static str {
        ["rbuf", "rh", "rtb", "rarr", "rob", "ru"][self as usize]
    }

    fn con(self) -> &'static str {
        ["cbuf", "ch", "ctb", "carr", "cob", "cu"][self as usize]
    }

    fn def(self) -> &'static str {
        ["dbuf()", "dh()", "dtb()", "darr()", "dob()", "3"][self as usize]
    }

    fn ty(self) -> &'static str {
        ["Buf[F32]", "H", "(Buf[F32], U32)", "[Buf[F32]; 2]", "Option[Buf[F32]]", "U32"][self as usize]
    }
}

struct PathSpec {
    fmt: &'static str,
    rt: Rt,
    /// The payload (`rh`, `rtb` and `rarr` of the value, a length or the value) for the base `n`, `j`, `k`.
    ev: fn(u32, u32, u32) -> u32,
}

struct Shape {
    name: &'static str,
    ty: &'static str,
    mk: &'static str,
    lit: &'static str,
    paths: Vec<PathSpec>,
}

fn shapes() -> Vec<Shape> {
    use Rt::*;
    let p = |fmt, rt, ev| PathSpec { fmt, rt, ev };
    vec![
        Shape {
            name: "k1",
            ty: "[Buf[F32]; 2]",
            mk: "[mkb(n), mkb(n + 1)]",
            lit: "[mkb({a}), mkb({b})]",
            paths: vec![p("[{k}]", Buf, |n, _, k| n + k)],
        },
        Shape {
            name: "k2",
            ty: "[H; 2]",
            mk: "[mkh(n), mkh(n + 1)]",
            lit: "[mkh({a}), mkh({b})]",
            paths: vec![
                p("[{k}]", H, |n, _, k| 2 * (n + k)),
                p("[{k}].b", Buf, |n, _, k| n + k),
                p("[{k}].n", U32, |n, _, k| n + k),
            ],
        },
        Shape {
            name: "k3",
            ty: "[(Buf[F32], U32); 2]",
            mk: "[(mkb(n), n), (mkb(n + 1), n + 1)]",
            lit: "[(mkb({a}), {a}), (mkb({b}), {b})]",
            paths: vec![
                p("[{k}]", Tb, |n, _, k| 2 * (n + k)),
                p("[{k}].0", Buf, |n, _, k| n + k),
                p("[{k}].1", U32, |n, _, k| n + k),
            ],
        },
        Shape {
            name: "k4",
            ty: "[[Buf[F32]; 2]; 2]",
            mk: "[[mkb(n), mkb(n + 1)], [mkb(n + 2), mkb(n + 3)]]",
            lit: "[[mkb({a}), mkb({b})], [mkb({c}), mkb({d})]]",
            paths: vec![p("[{j}]", Arr, |n, j, _| (n + 2 * j) * 2 + 1), p("[{j}][{k}]", Buf, |n, j, k| n + 2 * j + k)],
        },
        Shape {
            name: "k5",
            ty: "[U32; 2]",
            mk: "[n, n + 1]",
            lit: "[{a}, {b}]",
            paths: vec![p("[{k}]", U32, |n, _, k| n + k)],
        },
        Shape {
            name: "k6",
            ty: "[Option[Buf[F32]]; 2]",
            mk: "[Some(mkb(n)), Some(mkb(n + 1))]",
            lit: "[Some(mkb({a})), Some(mkb({b}))]",
            paths: vec![p("[{k}]", Ob, |n, _, k| n + k)],
        },
        Shape {
            name: "k7",
            ty: "V",
            mk: "V { xs: [mkb(n), mkb(n + 1)], n: n }",
            lit: "V { xs: [mkb({a}), mkb({b})], n: {a} }",
            paths: vec![
                p(".xs[{k}]", Buf, |n, _, k| n + k),
                p(".xs", Arr, |n, _, _| 2 * n + 1),
                p(".n", U32, |n, _, _| n),
            ],
        },
        Shape {
            name: "k8",
            ty: "([Buf[F32]; 2], U32)",
            mk: "([mkb(n), mkb(n + 1)], n)",
            lit: "([mkb({a}), mkb({b})], {a})",
            paths: vec![
                p(".0[{k}]", Buf, |n, _, k| n + k),
                p(".0", Arr, |n, _, _| 2 * n + 1),
                p(".1", U32, |n, _, _| n),
            ],
        },
    ]
}

/// The tree of a base: a place, a `move` of one, a call, a literal, a `?`, a block (with a `let` or not), an `if`
/// and a `match` (of `o`, which is `Some` where `c` is true).
enum B {
    P(&'static str),
    Pm(&'static str),
    Call,
    Lit,
    Try,
    Blk(Box<B>),
    BlkLet,
    If(Box<B>, Box<B>),
    Mat(Box<B>, Box<B>),
}

fn p(n: &'static str) -> B {
    B::P(n)
}
fn pm(n: &'static str) -> B {
    B::Pm(n)
}
fn blk(b: B) -> B {
    B::Blk(Box::new(b))
}
fn iff(a: B, b: B) -> B {
    B::If(Box::new(a), Box::new(b))
}
fn mat(a: B, b: B) -> B {
    B::Mat(Box::new(a), Box::new(b))
}

/// The layer of a base.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum BaseKind {
    Place,
    Call,
    Literal,
    Try,
    Block,
    NestedBlock,
    /// An `if` whose tails are all places.
    IfPlaces,
    /// An `if` whose tails are a place and a value, or an `if` in an `if`.
    IfMixed,
    /// An `if` whose tails are all values.
    IfValues,
    Match,
    /// A tail with a `move` in a block, an `if` or a `match`.
    MoveTail,
}

fn bases() -> Vec<(&'static str, B, BaseKind)> {
    use BaseKind::*;
    vec![
        ("xa", p("xa"), Place),
        ("ba", p("ba"), Place),
        ("ia", p("ia"), Place),
        ("la", p("la"), Place),
        ("call", B::Call, Call),
        ("lit", B::Lit, Literal),
        ("try", B::Try, BaseKind::Try),
        ("b_xa", blk(p("xa")), Block),
        ("b_call", blk(B::Call), Block),
        ("b_let", B::BlkLet, Block),
        ("b_ba", blk(p("ba")), Block),
        ("b_ia", blk(p("ia")), Block),
        ("b_b_xa", blk(blk(p("xa"))), NestedBlock),
        ("if_xa_xb", iff(p("xa"), p("xb")), IfPlaces),
        ("if_ba_ia", iff(p("ba"), p("ia")), IfPlaces),
        ("if_la_xa", iff(p("la"), p("xa")), IfPlaces),
        ("if_ia_xa", iff(p("ia"), p("xa")), IfPlaces),
        ("if_xa_call", iff(p("xa"), B::Call), IfMixed),
        ("if_call_xa", iff(B::Call, p("xa")), IfMixed),
        ("if_ba_call", iff(p("ba"), B::Call), IfMixed),
        ("if_bxa_xb", iff(blk(p("xa")), p("xb")), IfMixed),
        ("if_xa_if", iff(p("xa"), iff(p("xb"), B::Call)), IfMixed),
        ("if_xa_lit", iff(p("xa"), B::Lit), IfMixed),
        ("if_call_lit", iff(B::Call, B::Lit), IfValues),
        ("mt_xa_xb", mat(p("xa"), p("xb")), Match),
        ("mt_ba_call", mat(p("ba"), B::Call), Match),
        ("mt_call_call", mat(B::Call, B::Call), Match),
        ("mt_ia_xa", mat(p("ia"), p("xa")), Match),
        ("mt_ba_ia", mat(p("ba"), p("ia")), Match),
        ("b_mxa", blk(pm("xa")), MoveTail),
        ("if_mxa_mxb", iff(pm("xa"), pm("xb")), MoveTail),
        ("if_mxa_call", iff(pm("xa"), B::Call), MoveTail),
        ("mt_mxa_mxb", mat(pm("xa"), pm("xb")), MoveTail),
        ("b_if_mxa", blk(iff(pm("xa"), B::Call)), MoveTail),
    ]
}

fn ns(name: &str) -> u32 {
    match name {
        "xa" => 10,
        "xb" => 20,
        "ba" => 30,
        "ia" => 40,
        "la" => 50,
        _ => unreachable!("a name of a place: {name}"),
    }
}

/// The `n` of the value the base holds, for the choice `c`.
fn n_of(a: &B, c: bool) -> u32 {
    match a {
        B::P(n) | B::Pm(n) => ns(n),
        B::Call => 60,
        B::Lit => 65,
        B::Try => 61,
        B::Blk(x) => n_of(x, c),
        B::BlkLet => 70,
        B::If(x, y) | B::Mat(x, y) => n_of(if c { x } else { y }, c),
    }
}

/// The number of tails with a `move`.
fn move_tails(a: &B) -> usize {
    match a {
        B::Pm(_) => 1,
        B::Blk(x) => move_tails(x),
        B::If(x, y) | B::Mat(x, y) => move_tails(x) + move_tails(y),
        _ => 0,
    }
}

#[derive(Default)]
struct Acc {
    uses: BTreeSet<&'static str>,
    tries: bool,
}

fn render(sh: &Shape, a: &B, acc: &mut Acc) -> String {
    let name = sh.name;
    match a {
        B::P(n) => {
            acc.uses.insert(n);
            n.to_string()
        }
        B::Pm(n) => {
            acc.uses.insert(n);
            format!("move {n}")
        }
        B::Call => format!("mk_{name}(60)"),
        B::Lit => sh.lit.replace("{a}", "65").replace("{b}", "66").replace("{c}", "67").replace("{d}", "68"),
        B::Try => {
            acc.tries = true;
            format!("opt_{name}(61)?")
        }
        B::Blk(x) => format!("{{ {} }}", render(sh, x, acc)),
        B::BlkLet => format!("{{\n    let q = mk_{name}(70)\n    q\n  }}"),
        B::If(x, y) => {
            acc.uses.insert("c");
            format!("if c {{ {} }} else {{ {} }}", render(sh, x, acc), render(sh, y, acc))
        }
        B::Mat(x, y) => {
            acc.uses.insert("o");
            format!("match o {{ Some(_) => {}, None => {} }}", render(sh, x, acc), render(sh, y, acc))
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum PosKind {
    Consume,
    Borrow,
    Copy,
}

#[derive(Clone, Copy)]
enum Ex {
    Pay,
    Zero,
    One,
    Half,
    Plus1,
}

impl Ex {
    fn of(self, p: u32) -> u32 {
        match self {
            Ex::Pay => p,
            Ex::Zero => 0,
            Ex::One => 1,
            Ex::Half => p / 2,
            Ex::Plus1 => p + 1,
        }
    }
}

struct PosSpec {
    name: &'static str,
    kind: PosKind,
    tmpl: String,
    ex: Ex,
}

fn positions(rt: Rt) -> Vec<PosSpec> {
    use PosKind::*;
    let (r, c, d) = (rt.red(), rt.con(), rt.def());
    let pos = |name, kind, tmpl: String, ex| PosSpec { name, kind, tmpl, ex };
    if rt == Rt::U32 {
        return vec![
            pos("let", Copy, "let y = {P}\n  ru(y)".into(), Ex::Pay),
            pos("arg", Copy, "cu({P})".into(), Ex::Pay),
            pos("ret", Copy, "{P}".into(), Ex::Pay),
            pos("plus", Copy, "{P} + 1".into(), Ex::Plus1),
            pos("lit", Copy, "let w = ({P}, 1)\n  w.0 + w.1".into(), Ex::Plus1),
        ];
    }
    let mut out = vec![
        pos("let", Consume, format!("let y = {{P}}\n  {r}(y)"), Ex::Pay),
        pos("var", Consume, format!("var y = {{P}}\n  {r}(y)"), Ex::Pay),
        pos("wild", Consume, "let _ = {P}\n  0".into(), Ex::Zero),
        pos("arg", Consume, format!("{c}({{P}})"), Ex::Pay),
        pos("argmv", Consume, format!("{c}(move {{P}})"), Ex::Pay),
        pos("ret", Consume, "{P}".into(), Ex::Pay),
        pos("lit", Consume, "let w = ({P}, 1)\n  w.1".into(), Ex::One),
        pos("assign", Consume, format!("var y = {d}\n  y = {{P}}\n  {r}(y)"), Ex::Pay),
        pos("mwild", Consume, "match {P} { _ => 0 }".into(), Ex::Zero),
        pos("argr", Borrow, format!("{r}({{P}})"), Ex::Pay),
    ];
    match rt {
        Rt::Buf => out.extend([
            pos("for", Consume, "var s: U32 = 0\n  for x in {P} { s = s + 1 }\n  s".into(), Ex::Pay),
            pos("mbind", Consume, format!("match {{P}} {{ y => {r}(y) }}"), Ex::Pay),
            pos("len", Borrow, "{P}.len()".into(), Ex::Pay),
            pos("slice", Borrow, "{P}.slice(0, 1).len()".into(), Ex::One),
            pos("span", Borrow, "rspan({P})".into(), Ex::Pay),
            pos("spanv", Borrow, "rspan({P}.slice(0, 1))".into(), Ex::One),
        ]),
        Rt::H => out.extend([
            pos("recv", Consume, "{P}.eat()".into(), Ex::Pay),
            pos("mdestr", Consume, "match {P} { H { b: y, n: k } => rbuf(y) + k }".into(), Ex::Pay),
            pos("ldestr", Consume, "let H { b: y, n: k } = {P}\n  rbuf(y) + k".into(), Ex::Pay),
            pos("fn", Borrow, "{P}.n".into(), Ex::Half),
            pos("fb", Borrow, "{P}.b.len()".into(), Ex::Half),
        ]),
        Rt::Tb => out.extend([
            pos("mdestr", Consume, "match {P} { (y, k) => rbuf(y) + k }".into(), Ex::Pay),
            pos("ldestr", Consume, "let (y, k) = {P}\n  rbuf(y) + k".into(), Ex::Pay),
            pos("f1", Borrow, "{P}.1".into(), Ex::Half),
            pos("f0", Borrow, "{P}.0.len()".into(), Ex::Half),
        ]),
        Rt::Arr => out.extend([
            pos("for", Consume, "var s: U32 = 0\n  for x in {P} { s = s + x.len() }\n  s".into(), Ex::Pay),
            pos("mbind", Consume, format!("match {{P}} {{ y => {r}(y) }}"), Ex::Pay),
            pos("ix", Borrow, "{P}[0].len() + {P}[1].len()".into(), Ex::Pay),
        ]),
        Rt::Ob => out.extend([
            pos("mbind", Consume, "match {P} { Some(b) => b.len(), None => 0 }".into(), Ex::Pay),
            pos("try", Consume, "let y = {P}?\n  y.len()".into(), Ex::Pay),
        ]),
        Rt::U32 => unreachable!(),
    }
    out
}

/// The layer of a path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum PathKind {
    /// Ends in an element (`[k]`).
    Index,
    /// An index, then a field (`[k].b`).
    IndexField,
    /// A field, no index (`.xs`, `.n`).
    Field,
}

fn path_kind(fmt: &str) -> PathKind {
    if !fmt.contains('[') {
        PathKind::Field
    } else if fmt.ends_with(']') {
        PathKind::Index
    } else {
        PathKind::IndexField
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ix {
    N(u32),
    I,
}

impl Ix {
    fn text(self) -> String {
        match self {
            Ix::N(v) => v.to_string(),
            Ix::I => "i".into(),
        }
    }

    /// The value (`i` is 1).
    fn val(self) -> u32 {
        match self {
            Ix::N(v) => v,
            Ix::I => 1,
        }
    }
}

/// The place the path is put in: where it stands itself, or as a tail of a block, an `if` or a `match` (with
/// another tail that is a path over `xb`, a place, and the choice), so that the position is the tail's (§5.2: a
/// tail takes the position of the block).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Wrap {
    No,
    Block,
    If(bool),
    Match(bool),
}

#[derive(Clone, Copy)]
struct Case {
    wrap: Wrap,
    sh: usize,
    pi: usize,
    base: usize,
    pos: usize,
    j: Ix,
    k: Ix,
    c: bool,
}

/// What the spec fixes for a case.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Want {
    /// No diagnostic, the test runs and the value is the model's.
    Ok,
    /// One E0711 and no candidate (the path has an index).
    E0711NoFix,
    /// One E0711; a candidate, if there is one, leaves no E0711.
    E0711Fix,
    /// One E0703 for each tail with a `move` (the number), each with a candidate.
    E0703(usize),
}

/// Why a case is not in the sample.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Why {
    PlaceConsumed,
    FieldOfValueConsumed,
    MoveTailConsumed,
    LetBlockBorrowed,
}

impl Why {
    fn reason(self) -> &'static str {
        match self {
            Why::PlaceConsumed => "a base that is a place in a consuming position (outside the oracle)",
            Why::FieldOfValueConsumed => {
                "a field of a value that is no place, consumed with no `move` (the tails' forms are other cases)"
            }
            Why::MoveTailConsumed => {
                "a `move` in a tail of a base in a consuming position (E0703 and E0711, §18.1: either first)"
            }
            Why::LetBlockBorrowed => "a block with a `let` as the base in a borrowing or Copy position (E0716, §5.2)",
        }
    }
}

/// The kind of the base, of the position and of the path, and whether the path is a tail.
type Layer = (BaseKind, PosKind, PathKind, bool);

struct Space {
    shapes: Vec<Shape>,
    bases: Vec<(&'static str, B, BaseKind)>,
    pos: Vec<Vec<PosSpec>>,
}

/// The positions by the `Rt` (the index of `Rt as usize`).
fn space() -> Space {
    let pos = [Rt::Buf, Rt::H, Rt::Tb, Rt::Arr, Rt::Ob, Rt::U32].iter().map(|&r| positions(r)).collect();
    Space { shapes: shapes(), bases: bases(), pos }
}

impl Space {
    fn path(&self, c: &Case) -> &PathSpec {
        &self.shapes[c.sh].paths[c.pi]
    }

    fn pos(&self, c: &Case) -> &PosSpec {
        &self.pos[self.path(c).rt as usize][c.pos]
    }

    fn classify(&self, c: &Case) -> Result<Want, Why> {
        let (ps, pos, base) = (self.path(c), self.pos(c), &self.bases[c.base]);
        let tails = move_tails(&base.1) * pos.tmpl.matches("{P}").count();
        let has_idx = ps.fmt.contains('[');
        match pos.kind {
            PosKind::Borrow | PosKind::Copy => {
                if tails > 0 {
                    Ok(Want::E0703(tails))
                } else if matches!(base.1, B::BlkLet) {
                    Err(Why::LetBlockBorrowed)
                } else {
                    Ok(Want::Ok)
                }
            }
            PosKind::Consume => {
                if matches!(base.1, B::P(_)) {
                    Err(Why::PlaceConsumed)
                } else if tails > 0 {
                    Err(Why::MoveTailConsumed)
                } else if has_idx {
                    Ok(Want::E0711NoFix)
                } else if pos.name == "argmv" {
                    Ok(Want::E0711Fix)
                } else {
                    Err(Why::FieldOfValueConsumed)
                }
            }
        }
    }

    fn stratum(&self, c: &Case) -> Layer {
        (self.bases[c.base].2, self.pos(c).kind, path_kind(self.path(c).fmt), c.wrap != Wrap::No)
    }

    /// Every case of the space: shape, path, base, position, the indices of the path, and `c` (only an `if` and
    /// a `match` take both).
    fn all(&self) -> Vec<Case> {
        let mut out = Vec::new();
        for (sh, s) in self.shapes.iter().enumerate() {
            for (pi, ps) in s.paths.iter().enumerate() {
                let n = Ix::N;
                let idxs: Vec<(Ix, Ix)> = if ps.fmt.contains("{j}") {
                    vec![(n(0), n(0)), (n(0), n(1)), (n(1), Ix::I), (Ix::I, Ix::I), (Ix::I, n(0))]
                } else if ps.fmt.contains("{k}") {
                    vec![(n(0), n(0)), (n(1), n(1)), (n(0), Ix::I)]
                } else {
                    vec![(n(0), n(0))]
                };
                for (base, b) in self.bases.iter().enumerate() {
                    let branches = matches!(b.1, B::If(..) | B::Mat(..));
                    for pos in 0..self.pos[ps.rt as usize].len() {
                        for &(j, k) in &idxs {
                            for c in [true, false] {
                                for wrap in [
                                    Wrap::No,
                                    Wrap::Block,
                                    Wrap::If(true),
                                    Wrap::If(false),
                                    Wrap::Match(true),
                                    Wrap::Match(false),
                                ] {
                                    // A `move` on a tail is not given the tails of another one.
                                    let argmv = self.pos[ps.rt as usize][pos].name == "argmv";
                                    if (c || branches) && (wrap == Wrap::No || !argmv) {
                                        out.push(Case { wrap, sh, pi, base, pos, j, k, c });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        out
    }
}

// ---------------------------------------------------------------------------------------------- the text

const PRELUDE: &str = "struct H { b: Buf[F32], n: U32 }
struct V { xs: [Buf[F32]; 2], n: U32 }
impl H { fn eat(move self) -> U32 uses {Alloc} { self.b.len() + self.n } }
fn mkb(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
fn mkh(n: U32) -> H uses {Alloc} { H { b: mkb(n), n: n } }
fn rbuf(b: Buf[F32]) -> U32 { b.len() }
fn rh(h: H) -> U32 { h.b.len() + h.n }
fn rtb(w: (Buf[F32], U32)) -> U32 { w.0.len() + w.1 }
fn rarr(a: [Buf[F32]; 2]) -> U32 { a[0].len() + a[1].len() }
fn rob(o: Option[Buf[F32]]) -> U32 { match o { Some(b) => b.len(), None => 0 } }
fn rspan(xs: Span[F32]) -> U32 { xs.len() }
fn ru(v: U32) -> U32 { v }
fn cbuf(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }
fn ch(move h: H) -> U32 uses {Alloc} { h.b.len() + h.n }
fn ctb(move w: (Buf[F32], U32)) -> U32 uses {Alloc} { w.0.len() + w.1 }
fn carr(move a: [Buf[F32]; 2]) -> U32 uses {Alloc} { a[0].len() + a[1].len() }
fn cob(move o: Option[Buf[F32]]) -> U32 uses {Alloc} { match o { Some(b) => b.len(), None => 0 } }
fn cu(v: U32) -> U32 { v }
fn uo(o: Option[U32]) -> U32 { match o { Some(v) => v, None => 9999 } }
fn dbuf() -> Buf[F32] uses {Alloc} { mkb(3) }
fn dh() -> H uses {Alloc} { mkh(3) }
fn dtb() -> (Buf[F32], U32) uses {Alloc} { (mkb(3), 3) }
fn darr() -> [Buf[F32]; 2] uses {Alloc} { [mkb(3), mkb(4)] }
fn dob() -> Option[Buf[F32]] uses {Alloc} { Some(mkb(3)) }
";

fn head(shapes: &[Shape]) -> String {
    let mut s = PRELUDE.to_string();
    for sh in shapes {
        s += &format!("fn mk_{n}(n: U32) -> {} uses {{Alloc}} {{ {} }}\n", sh.ty, sh.mk, n = sh.name);
        s += &format!("fn opt_{n}(n: U32) -> Option[{}] uses {{Alloc}} {{ Some(mk_{n}(n)) }}\n", sh.ty, n = sh.name);
    }
    s
}

/// The function and the test of a case, numbered `id`.
fn build(sp: &Space, c: &Case, id: usize) -> String {
    let sh = &sp.shapes[c.sh];
    let (ps, pos, base) = (sp.path(c), sp.pos(c), &sp.bases[c.base]);
    let mut acc = Acc::default();
    let expr = render(sh, &base.1, &mut acc);
    let path = ps.fmt.replace("{j}", &c.j.text()).replace("{k}", &c.k.text());
    if matches!(c.j, Ix::I) || matches!(c.k, Ix::I) {
        acc.uses.insert("i");
    }
    let pexpr = if matches!(base.1, B::P(_)) { format!("{expr}{path}") } else { format!("({expr}){path}") };
    let (pexpr, other) = match c.wrap {
        Wrap::No => (pexpr, None),
        w => {
            acc.uses.insert("xb");
            let other = format!("xb{path}");
            let wrapped = match w {
                Wrap::Block => format!("({{ {pexpr} }})"),
                Wrap::If(_) => {
                    acc.uses.insert("d");
                    format!("(if d {{ {pexpr} }} else {{ {other} }})")
                }
                _ => {
                    acc.uses.insert("e");
                    format!("(match e {{ Some(_) => {pexpr}, None => {other} }})")
                }
            };
            (wrapped, Some(w))
        }
    };
    let body = pos.tmpl.replace("{P}", &pexpr);
    let tries = acc.tries || pos.name == "try";
    let ret_is_r = pos.name == "ret";
    let n = match other {
        Some(Wrap::If(false) | Wrap::Match(false)) => 20,
        _ => n_of(&base.1, c.c),
    };
    let payload = (ps.ev)(n, c.j.val(), c.k.val());
    let exp = pos.ex.of(payload);
    let (mut params, mut args, mut pre) = (Vec::new(), Vec::new(), Vec::new());
    for u in ["c", "o", "d", "e", "i", "xa", "xb", "ba", "ia"] {
        if !acc.uses.contains(u) {
            continue;
        }
        match u {
            "c" => {
                params.push("c: Bool".to_string());
                args.push(if c.c { "true" } else { "false" }.to_string());
            }
            "o" => {
                params.push("o: Option[U32]".to_string());
                args.push(if c.c { "Some(1)" } else { "None" }.to_string());
            }
            "d" => {
                params.push("d: Bool".to_string());
                args.push(if matches!(c.wrap, Wrap::If(true)) { "true" } else { "false" }.to_string());
            }
            "e" => {
                params.push("e: Option[U32]".to_string());
                args.push(if matches!(c.wrap, Wrap::Match(true)) { "Some(1)" } else { "None" }.to_string());
            }
            "i" => {
                params.push("i: U32".to_string());
                args.push("1".to_string());
            }
            "xa" | "xb" => {
                params.push(format!("move {u}: {}", sh.ty));
                args.push(format!("mk_{}({})", sh.name, ns(u)));
            }
            "ba" => {
                params.push(format!("ba: {}", sh.ty));
                args.push(format!("mk_{}(30)", sh.name));
            }
            "ia" => {
                params.push(format!("inout ia: {}", sh.ty));
                pre.push(format!("var v = mk_{}(40)", sh.name));
                args.push("inout v".to_string());
            }
            _ => unreachable!(),
        }
    }
    let mut ret = if ret_is_r { ps.rt.ty().to_string() } else { "U32".to_string() };
    if tries {
        ret = format!("Option[{ret}]");
    }
    let mut lines = Vec::new();
    if acc.uses.contains("la") {
        lines.push(format!("let la = mk_{}(50)", sh.name));
    }
    let mut fin = body;
    if tries {
        // The last line of the body becomes `Some(..)`.
        let mut parts: Vec<String> = fin.split("\n  ").map(str::to_string).collect();
        let last = parts.len() - 1;
        parts[last] = format!("Some({})", parts[last]);
        fin = parts.join("\n  ");
    }
    lines.push(fin);
    let call = format!("tc{id}({})", args.join(", "));
    let lhs = if ret_is_r && !tries {
        format!("{}({call})", ps.rt.red())
    } else if ret_is_r {
        format!("uo(match {call} {{ Some(r) => Some({}(r)), None => None }})", ps.rt.red())
    } else if tries {
        format!("uo({call})")
    } else {
        call
    };
    let pre_s = if pre.is_empty() { String::new() } else { format!("{}\n  ", pre.join("\n  ")) };
    format!(
        "fn tc{id}({}) -> {ret} uses {{Alloc}} {{\n  {}\n}}\ntest \"t{id}\" {{\n  {pre_s}assert {lhs} == {exp}\n}}\n",
        params.join(", "),
        lines.join("\n  ")
    )
}

// ---------------------------------------------------------------------------------------------- the sample

/// The seed, and the number of cases drawn from each layer.
const SEED: u64 = 0x2a13_0804;
const PER_LAYER: usize = 2;
/// And from each layer of the paths that are a tail (a block, an `if` or a `match` around the path).
const PER_TAIL_LAYER: usize = 1;
/// The functions of a package.
const PACKAGE: usize = 50;

struct Sample {
    /// The cases of the sample, by what the spec fixes, with the text of each.
    ok: Vec<(Case, String)>,
    fix: Vec<(Case, String)>,
    nofix: Vec<(Case, String)>,
    moves: Vec<(Case, usize, String)>,
    /// The layers: the number of cases the spec fixes in the space, and drawn.
    layers: BTreeMap<Layer, (usize, usize)>,
    /// The cases the spec does not fix, by reason.
    left_out: BTreeMap<Why, usize>,
    space_size: usize,
}

fn sample(sp: &Space) -> Sample {
    let mut by_layer: BTreeMap<Layer, Vec<(Case, Want)>> = BTreeMap::new();
    let mut left_out: BTreeMap<Why, usize> = BTreeMap::new();
    let all = sp.all();
    for c in &all {
        match sp.classify(c) {
            Ok(w) => by_layer.entry(sp.stratum(c)).or_default().push((*c, w)),
            Err(why) => *left_out.entry(why).or_default() += 1,
        }
    }
    let mut rng = Rng::new(SEED);
    let mut s = Sample {
        ok: vec![],
        fix: vec![],
        nofix: vec![],
        moves: vec![],
        layers: BTreeMap::new(),
        left_out,
        space_size: all.len(),
    };
    let mut id = 0;
    for (layer, mut cases) in by_layer {
        let total = cases.len();
        rng.shuffle(&mut cases);
        cases.truncate(if layer.3 { PER_TAIL_LAYER } else { PER_LAYER });
        s.layers.insert(layer, (total, cases.len()));
        for (c, w) in cases {
            let text = build(sp, &c, id);
            id += 1;
            match w {
                Want::Ok => s.ok.push((c, text)),
                Want::E0711Fix => s.fix.push((c, text)),
                Want::E0711NoFix => s.nofix.push((c, text)),
                Want::E0703(n) => s.moves.push((c, n, text)),
            }
        }
    }
    s
}

// ---------------------------------------------------------------------------------------------- the packages

/// A package: its text, and the first and last line of the text of each case.
struct Pkg {
    texts: Texts,
    lines: Vec<(usize, usize)>,
}

fn package(sp: &Space, cases: &[&str]) -> Pkg {
    let mut text = head(&sp.shapes);
    let mut lines = Vec::new();
    for c in cases {
        let first = text.matches('\n').count() + 1;
        text += c;
        lines.push((first, text.matches('\n').count()));
    }
    let mut texts = Texts::new();
    texts.insert("t.onsa".to_string(), text);
    Pkg { texts, lines }
}

fn show(text: &str, what: &str) -> String {
    format!("{what}\n{text}")
}

/// The package analyzed, lowered and its tests run in this process (a test that leaves a `Buf` is an internal
/// error, `run_tests`): `Ok` when no diagnostic is given and every test passes, else what was found.
fn run_package(texts: &Texts) -> Result<(), String> {
    let input = input_of("sweep", texts);
    let ran = onsa_diag::stack::spawn("sweep", move || {
        onsa_driver::guard(|| -> Result<(), String> {
            let mut loaded = onsa_driver::Loaded::from_input(input)?;
            let analyzed = onsa_driver::analyze_loaded(&mut loaded).map_err(|e| format!("internal error: {e:?}"))?;
            if !analyzed.diagnostics.is_empty() {
                return Err(onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
            }
            let module = onsa_driver::lower_core(&analyzed).map_err(|e| format!("lowering: {e:?}"))?;
            match onsa_driver::run_tests(&loaded.sources, &module, &onsa_driver::TestOptions::default()) {
                Ok(onsa_driver::TestRun::Ran(r)) => {
                    let failed: Vec<String> = r
                        .tests
                        .iter()
                        .filter_map(|t| t.failure.as_ref().map(|f| format!("test {}: {}", t.name, f.message)))
                        .collect();
                    if failed.is_empty() { Ok(()) } else { Err(failed.join("\n")) }
                }
                Ok(onsa_driver::TestRun::Unsupported(d)) => Err(onsa_diag::to_text(&loaded.sources, &d)),
                Ok(onsa_driver::TestRun::EnvironmentError(_)) => unreachable!("C comparison disabled"),
                Ok(onsa_driver::TestRun::NoMatch) => Err("no test selected".to_string()),
                Err(e) => Err(format!("internal error: {}", e.render(&loaded.sources))),
            }
        })
    })
    .expect("spawn the thread of the run")
    .join()
    .unwrap_or_else(|_| panic!("the run panicked outside its guard"));
    ran.unwrap_or_else(|e| Err(format!("internal error: {e:?}")))
}

fn in_lines(d: &Diag, (first, last): (usize, usize)) -> bool {
    (first as u64..=last as u64).contains(&d.line)
}

/// The first candidate of each diagnostic that has one, as one candidate of the edits together.
fn all_first_fixes(diags: &[&Diag]) -> Option<Value> {
    let mut edits: Vec<Value> = Vec::new();
    for d in diags {
        if let Some(f) = d.fixes.first() {
            edits.extend(f["edits"].as_array().expect("edits").iter().cloned());
        }
    }
    if edits.is_empty() { None } else { Some(json!({ "edits": edits })) }
}

fn count_codes(c: &Checked, codes: &[&str]) -> usize {
    c.diags.iter().filter(|d| codes.contains(&d.code.as_str())).count()
}

fn chunks<T>(xs: &[T]) -> impl Iterator<Item = &[T]> {
    xs.chunks(PACKAGE)
}

// ---------------------------------------------------------------------------------------------- the tests

/// §5.2, §5.4, §12.2: a base that is no place, a path or a view over it in a borrowing or a Copy position.
#[test]
fn borrowed_and_copied_paths_over_values_run_with_the_value_and_leave_no_buf() {
    let sp = space();
    let s = sample(&sp);
    assert!(s.ok.len() >= 100, "the sample of the borrowing and Copy positions is small: {}", s.ok.len());
    let mut bad = Vec::new();
    for group in chunks(&s.ok) {
        let pkg = package(&sp, &group.iter().map(|(_, t)| t.as_str()).collect::<Vec<_>>());
        if run_package(&pkg.texts).is_ok() {
            continue;
        }
        // Run again one case at a time to name the cases.
        for (_, t) in group {
            let one = package(&sp, &[t]);
            if let Err(e) = run_package(&one.texts) {
                bad.push(format!("{}\n=> {e}", show(t, "a borrowed or Copy position")));
            }
        }
    }
    assert!(bad.is_empty(), "{} cases (seed {SEED:#x}):\n{}", bad.len(), bad.join("\n"));
}

/// §5.2, §18.1: an element of a value that is no place, taken out of it by a consuming position, is E0711 with
/// no candidate; a `move` on a field path of such a value is E0711, and a candidate leaves no E0711.
#[test]
fn consumed_paths_over_values_are_one_e0711_each_and_the_candidate_leaves_none() {
    let sp = space();
    let s = sample(&sp);
    assert!(s.nofix.len() >= 50 && s.fix.len() >= 3, "{} and {} cases", s.nofix.len(), s.fix.len());
    let mut all: Vec<(&Case, &String, Want)> = s.nofix.iter().map(|(c, t)| (c, t, Want::E0711NoFix)).collect();
    all.extend(s.fix.iter().map(|(c, t)| (c, t, Want::E0711Fix)));
    let mut bad = Vec::new();
    for group in chunks(&all) {
        let pkg = package(&sp, &group.iter().map(|(_, t, _)| t.as_str()).collect::<Vec<_>>());
        let checked = check_input(&input_of("sweep", &pkg.texts));
        let outside: Vec<&Diag> = checked.diags.iter().filter(|d| !pkg.lines.iter().any(|&r| in_lines(d, r))).collect();
        if !outside.is_empty() {
            bad.push(format!("a diagnostic outside the cases: {outside:?}"));
        }
        let mut fixed = Vec::new();
        for ((_, t, want), &range) in group.iter().zip(&pkg.lines) {
            let ds: Vec<&Diag> = checked.diags.iter().filter(|d| in_lines(d, range)).collect();
            let codes: Vec<&str> = ds.iter().map(|d| d.code.as_str()).collect();
            if codes != ["E0711"] {
                bad.push(show(t, &format!("diagnostics {codes:?}, wanted one E0711")));
                continue;
            }
            match want {
                Want::E0711NoFix if !ds[0].fixes.is_empty() => {
                    bad.push(show(t, &format!("a candidate on an element taken out: {:?}", ds[0].fixes)))
                }
                Want::E0711Fix if !ds[0].fixes.is_empty() => fixed.push(ds[0]),
                _ => {}
            }
        }
        // The candidates, applied together, leave no E0711 but the ones with no candidate.
        println!("{} of {} functions of the package have a candidate", fixed.len(), group.len());
        if let Some(fix) = all_first_fixes(&fixed) {
            let mut texts = pkg.texts.clone();
            apply_fix_texts(&mut texts, &fix);
            let after = check_input(&input_of("sweep", &texts));
            let left = count_codes(&after, &["E0711"]);
            let wanted = checked.diags.len() - fixed.len();
            if left != wanted {
                bad.push(format!(
                    "after the candidates: {left} E0711 left, wanted {wanted} (the ones with no candidate); the \
                     candidates of {} functions of the package at {:?}",
                    fixed.len(),
                    group.iter().map(|(c, _, _)| (c.sh, c.pi, c.base, c.pos)).collect::<Vec<_>>()
                ));
            }
        }
    }
    assert!(bad.is_empty(), "{} cases (seed {SEED:#x}):\n{}", bad.len(), bad.join("\n"));
}

/// §5.2, §18.1: a `move` in a tail of the base of a path in a borrowing or a Copy position is E0703 with the
/// candidate that deletes the `move`. A unit stops at its first error (§18.1, and `tests/spec/negative/
/// move_tail_unconsumed.onsa`: one error for each function), so a function with two such tails reports one, and the
/// candidates are applied again until no E0703 is left (a round for each tail at most).
#[test]
fn moves_in_the_tails_of_a_path_base_are_e0703_with_a_candidate_that_leaves_none() {
    let sp = space();
    let s = sample(&sp);
    assert!(s.moves.len() >= 10, "the sample of the tails with a `move` is small: {}", s.moves.len());
    let mut bad = Vec::new();
    for group in chunks(&s.moves) {
        let pkg = package(&sp, &group.iter().map(|(_, _, t)| t.as_str()).collect::<Vec<_>>());
        let mut texts = pkg.texts.clone();
        for round in 0..=4 {
            let checked = check_input(&input_of("sweep", &texts));
            let mut e0703 = Vec::new();
            for ((_, tails, t), &range) in group.iter().zip(&pkg.lines) {
                let ds: Vec<&Diag> = checked.diags.iter().filter(|d| in_lines(d, range)).collect();
                let codes: Vec<&str> = ds.iter().map(|d| d.code.as_str()).collect();
                // The tails still to be found: one in each round, as many as the function had.
                let left = tails.saturating_sub(round);
                if left == 0 {
                    if codes.contains(&"E0703") {
                        bad.push(show(t, &format!("round {round}: E0703 left after the candidates, {codes:?}")));
                    }
                    continue;
                }
                if codes.is_empty() && round > 0 {
                    continue;
                }
                if codes.is_empty() || codes.iter().any(|&c| c != "E0703") || codes.len() > left {
                    bad.push(show(t, &format!("round {round}: diagnostics {codes:?}, wanted up to {left} E0703 only")));
                    continue;
                }
                if let Some(d) = ds.iter().find(|d| d.fixes.is_empty()) {
                    bad.push(show(t, &format!("round {round}: no candidate: {d:?}")));
                }
                e0703.extend(ds);
            }
            match all_first_fixes(&e0703) {
                Some(fix) => apply_fix_texts(&mut texts, &fix),
                None => break,
            }
        }
    }
    assert!(bad.is_empty(), "{} cases (seed {SEED:#x}):\n{}", bad.len(), bad.join("\n"));
}

/// The layers each hold cases and the sample has the size it is meant to (a sweep that draws nothing from a layer
/// checks nothing of it). The table of the layers is printed (`--nocapture`).
#[test]
fn layers_of_the_sample() {
    let sp = space();
    let s = sample(&sp);
    let drawn: usize = s.layers.values().map(|&(_, d)| d).sum();
    println!("space {}, drawn {drawn}", s.space_size);
    println!("ok {} nofix {} fix {} moves {}", s.ok.len(), s.nofix.len(), s.fix.len(), s.moves.len());
    for (layer, (total, d)) in &s.layers {
        println!("{layer:?}: {d} of {total}");
    }
    for (why, n) in &s.left_out {
        println!("left out {n}: {}", why.reason());
    }
    let base_kinds: BTreeSet<BaseKind> = s.layers.keys().map(|l| l.0).collect();
    assert_eq!(base_kinds.len(), 11, "every kind of base is drawn: {base_kinds:?}");
    for pk in [PosKind::Consume, PosKind::Borrow, PosKind::Copy] {
        assert!(s.layers.keys().any(|l| l.1 == pk), "no case of {pk:?}");
    }
    for pk in [PathKind::Index, PathKind::IndexField, PathKind::Field] {
        assert!(s.layers.keys().any(|l| l.2 == pk), "no case of {pk:?}");
    }
    assert!((250..=400).contains(&drawn), "the sample has {drawn} cases");
}
