//! W8-06 U8a (S-1325, S-1284): the rest not Copy of a path a direct
//! argument takes out changes where it is taken out, so a binding derived
//! from it is unusable in a later argument (E0704), with the words of the
//! change of a path taken out by a statement (F29: the place as written at
//! the change, no rule of a prefix); a rest of a generic `T` with no bound
//! is not Copy (§5.4).

use onsa_diag::{Code, FileId};

use super::{Notes, PRELUDE, Said, analyzed, said_of};
use crate::modes::check::check_all;

const W2: &str = "pub struct W2 { a: Buf[F32], b: Buf[F32] }
pub fn cb(move b: Buf[F32], k: U32) -> U32 uses {Alloc} { k }
pub fn eat2(move w: W2) -> U32 uses {Alloc} { 0 }
pub fn one[T](v: T) -> U32 { 1 }
pub struct G[T] { a: Buf[F32], b: T }
";

/// What the stage reports for `body` after [`PRELUDE`] and [`W2`].
fn found(body: &str) -> Vec<Said> {
    let src = format!("{PRELUDE}{W2}{body}");
    let (pkg, mut a) = analyzed(&src);
    let before = a.diagnostics.len();
    check_all(&pkg, &mut a);
    let found = a.diagnostics[before..].iter().filter(|d| d.span.file == FileId(0));
    found.map(|d| said_of(&src, PRELUDE.len() + W2.len(), d)).collect()
}

/// The words of `found(body)` (its code, the text it is at, its message and
/// its notes), not its line.
fn words(body: &str) -> Vec<(Code, String, String, Notes)> {
    found(body).into_iter().map(|(c, _, t, m, n)| (c, t, m, n)).collect()
}

#[test]
fn the_rest_of_a_path_a_direct_argument_takes_out_changes_there() {
    let direct = words(
        "pub fn t(move w: W2) -> U32 uses {Alloc} {
  match w { W2 { a: _, b: bb } => cb(move w.a, bb.len()) }
}
",
    );
    let statement = words(
        "pub fn t(move w: W2) -> U32 uses {Alloc} {
  match w { W2 { a: _, b: bb } => { let a = move w.a\n cb(move a, bb.len()) } }
}
",
    );
    let message = "`bb` cannot be used after `w.a` changed: the place it borrows overlaps the changed place (§7)";
    let notes = vec![
        (Some("w.a".to_string()), "changed here".to_string()),
        (Some("bb".to_string()), "`bb` is bound here as a borrow of `w.b` (§5.4)".to_string()),
    ];
    assert_eq!(direct, [(Code::E0704, "bb".to_string(), message.to_string(), notes)]);
    assert_eq!(direct, statement, "the words of F29");
    // Under the field taken out, a Copy rest, before it: no change.
    for ok in [
        "pub fn t(move w: W2) -> U32 uses {Alloc} {\n  match w { W2 { a: aa, b: _ } => cb(move w.a, aa.len()) }\n}\n",
        "pub fn t(move w: W2) -> U32 uses {Alloc} {\n  match w { x => cb(move w.a, x.a.len()) }\n}\n",
        "pub fn t(move h: Holder) -> U32 uses {Alloc} {\n  match h { x => cb(move h.buf, x.n + 1) }\n}\n",
        "pub fn t[T: Copy](move p: (Buf[F32], T)) -> U32 uses {Alloc} {\n  match p { (_, u) => cb(move p.0, one(u)) }\n}\n",
        "pub fn t(move g: G[U32]) -> U32 uses {Alloc} {\n  match g { G { a: _, b: u } => cb(move g.a, u) }\n}\n",
        "pub fn t[U, T: Copy](move g: G[T]) -> U32 uses {Alloc} {\n  match g { G { a: _, b: u } => cb(move g.a, one(u)) }\n}\n",
    ] {
        assert_eq!(words(ok), [], "{ok}");
    }
    // S-1284's confirmation (1): a `T` of no bound is not Copy.
    let generic = found(
        "pub fn t[T](move p: (Buf[F32], T)) -> U32 uses {Alloc} {\n  match p { (_, u) => cb(move p.0, one(u)) }\n}\n",
    );
    assert_eq!(generic.iter().map(|d| (d.0, d.2.as_str())).collect::<Vec<_>>(), [(Code::E0704, "u")]);
    // A field of a generic type, by its argument.
    for rest in [
        "pub fn t(move g: G[Str]) -> U32 uses {Alloc} {\n  match g { G { a: _, b: u } => cb(move g.a, u.len()) }\n}\n",
        "pub fn t[U: Copy, T](move g: G[T]) -> U32 uses {Alloc} {\n  match g { G { a: _, b: u } => cb(move g.a, one(u)) }\n}\n",
    ] {
        assert_eq!(found(rest).iter().map(|d| (d.0, d.2.as_str())).collect::<Vec<_>>(), [(Code::E0704, "u")], "{rest}");
    }
}

/// A binding of the whole read: the rest is no path of it that does not
/// overlap the change, so no rule of a prefix, as of the statement; and
/// after the call, the rest and the whole changed at one place say the
/// same whichever was numbered first.
#[test]
fn the_change_of_a_rest_has_no_rule_of_a_prefix() {
    let whole = words(
        "pub fn t(move w: W2) -> U32 uses {Alloc} {\n  match w { x => cb(move w.a, { let v = x\n v.b.len() }) }\n}\n",
    );
    let statement = words(
        "pub fn t(move w: W2) -> U32 uses {Alloc} {\n  match w { x => { let a = move w.a\n cb(move a, { let v = x\n v.b.len() }) } }\n}\n",
    );
    assert_eq!(whole.len(), 1, "{whole:?}");
    assert!(whole[0].3.iter().all(|n| n.0.is_some()), "no rule: {whole:?}");
    assert_eq!(whole, statement);
    let after = |before: &str| {
        words(&format!(
            "pub fn t(move w: W2, c: Bool) -> U32 uses {{Alloc}} {{\n{before}  match w {{ W2 {{ a: _, b: bb }} => cb(move w.a, 1) + bb.len() }}\n}}\n"
        ))
    };
    let (rest_first, whole_first) = (after(""), after("  if c { return eat2(move w) }\n"));
    assert_eq!(rest_first.len(), 1, "{rest_first:?}");
    assert_eq!(rest_first, whole_first);
}
