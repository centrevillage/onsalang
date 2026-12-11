//! W8-04 U8 (S-1034 (a), §5.2, §12.2): a path of fields of an owned binding
//! whose value is Dup and not Copy is taken out where the whole could move
//! (`TakeOut`, a `Rest` point, the root released): its root not used after,
//! not read by another argument of the call, not held by a borrowed `for` or
//! a guard. Else it is copied (`Dup`, a row of `copied` with the first
//! reason), and its `Rest` point is gone while the drop of the whole stays.
//! An element path is copied; a path of a value made is taken out.

use onsa_diag::FileId;

use super::{PRELUDE, analyzed};
use crate::body::{CopiedWhy, Dropped};

const PATHS: &str = "pub struct P { name: Str, n: U32 }
pub struct R { p: P, k: U32 }
pub struct P2 { a: Str, b: Str }
pub struct Q { name: Str, xs: [U32; 2] }
pub struct M { s: Str, b: Buf[F32] }
pub fn mkp() -> P uses {Alloc} { P { name: \"a\", n: 1 } }
pub fn sp(move s: Str, p: P) uses {Alloc} {}
pub fn sn(move s: Str, n: U32) uses {Alloc} {}
pub fn ns(n: U32, move s: Str) uses {Alloc} {}
pub fn eats(move s: Str) -> Bool uses {Alloc} { true }
pub fn tm(move m: M) uses {Alloc} {}
";

/// The rows of the function `name` of `body` (after [`PRELUDE`] and
/// [`PATHS`], with no diagnostic), in the order of the text: of each
/// consumption its outcome, its copy and why, a `Rest` (`TempRest`) point
/// of a path taken out, and the drop points of the bindings at their ends.
fn rows(body: &str, name: &str) -> Vec<String> {
    let src = format!("{PRELUDE}{PATHS}{body}");
    let (pkg, a) = analyzed(&src);
    let said: Vec<_> = a.diagnostics.iter().filter(|d| d.span.file == FileId(0)).collect();
    assert!(said.is_empty(), "{said:?}");
    let id = (0..a.defs.len() as u32).map(crate::DefId).find(|&d| a.def(d).name == name).expect("the function");
    let (ast, info) = (&crate::module_of_def(&pkg, &a, id).expect("its module").parsed.ast, &a.bodies[&id]);
    let span = |e| ast.expr(e).span;
    let text = |e| src[span(e).start as usize..span(e).end as usize].to_string();
    let why = |w: CopiedWhy| match w {
        CopiedWhy::After(..) => "After",
        CopiedWhy::Loop(..) => "Loop",
        CopiedWhy::InCall(..) => "InCall",
        CopiedWhy::Head(..) => "Head",
        CopiedWhy::Held(_) => "Held",
        CopiedWhy::Part => "Part",
    };
    let mut rows: Vec<(u32, String)> = Vec::new();
    rows.extend(info.outcomes.iter().map(|(&e, o)| (span(e).start, format!("{} {o:?}", text(e)))));
    rows.extend(info.copied.iter().map(|c| (span(c.at).start, format!("{} copied {}", text(c.at), why(c.why)))));
    for d in &info.drops {
        match &d.what {
            Dropped::Rest(t) => rows.push((span(t.at).start, format!("{} rest", text(t.at)))),
            Dropped::TempRest(t) => rows.push((span(t.at).start, format!("{} temp rest", text(t.at)))),
            Dropped::End(l) => {
                let maybe = if d.sure { "" } else { " maybe" };
                rows.push((d.at.start, format!("end {}{maybe}", info.locals[l.0 as usize].name)))
            }
            _ => {}
        }
    }
    rows.sort();
    rows.into_iter().map(|r| r.1).collect()
}

const FORMS: &str = "pub fn last(move p: P) uses {Alloc} {
  ts(p.name)
}
pub fn later(move p: P) uses {Alloc} {
  ts(p.name)
  tk(p.n)
}
pub fn in_call(move p: P) uses {Alloc} {
  sp(p.name, p)
}
pub fn in_call_part(move p: P) uses {Alloc} {
  ns(p.n, p.name)
}
pub fn after_part(move p: P) uses {Alloc} {
  sn(p.name, p.n)
}
pub fn held_for(move q: Q) uses {Alloc} {
  for _ in q.xs { ts(q.name) }
}
pub fn held_guard(move p: P) -> U32 uses {Alloc} {
  match p.n { 0 if eats(p.name) => 1, _ => 2 }
}
pub fn elem(move xs: [P; 2]) uses {Alloc} {
  ts(xs[0].name)
}
pub fn nested(move r: R) uses {Alloc} {
  ts(r.p.name)
}
pub fn temp() uses {Alloc} {
  ts(mkp().name)
}
pub fn both(move p: P2) -> (Str, Str) uses {Alloc} {
  (p.a, p.b)
}
pub fn looped(move p: P, k: U32) uses {Alloc} {
  for _ in 0..<k { ts(p.name) }
}
pub fn merged(move m: M, c: Bool) uses {Alloc} {
  if c { ts(m.s) } else { tm(move m) }
}
pub fn one_side(move p: P, c: Bool) uses {Alloc} {
  if c { ts(p.name) }
}
pub fn borrowed(move o: Option[P]) uses {Alloc} {
  match o { Some(q) => ts(q.name), None => {} }
}
";

/// Each form, its outcomes, copies, rests and ends: a last use is taken
/// out and leaves no end of its root (its release moves); a copy (a use
/// after, another argument that reads any place of the root, a `for` or a
/// guard that holds the root, the next iteration, an element path, a path
/// of a borrow binding) leaves no rest and the end of its root (by the next
/// iteration, maybe, as of a whole release, S-1030); a path taken out on one
/// path of a branch leaves the end of its root maybe.
#[test]
fn a_path_of_fields_is_taken_out_where_the_whole_could_move() {
    let of = |name: &str| rows(FORMS, name);
    assert_eq!(of("last"), ["p.name TakeOut", "p.name rest"], "last");
    assert_eq!(of("later"), ["p.name Dup", "p.name copied After", "end p"], "later");
    // Another argument borrows the root or a place of it apart from the path (§5.2: of the whole root), before
    // the path or after it (then a use after, the first reason).
    assert_eq!(of("in_call"), ["p.name Dup", "p.name copied After", "end p"], "in_call");
    assert_eq!(of("in_call_part"), ["p.name Dup", "p.name copied InCall", "end p"], "in_call_part");
    assert_eq!(of("after_part"), ["p.name Dup", "p.name copied After", "end p"], "after_part");
    assert_eq!(of("held_for"), ["q.name Dup", "q.name copied Held", "end q"], "held_for");
    assert_eq!(of("held_guard"), ["p.name Dup", "p.name copied Held", "end p"], "held_guard");
    assert_eq!(of("elem"), ["xs[0].name Dup", "xs[0].name copied Part", "end xs"], "elem");
    assert_eq!(of("nested"), ["r.p.name TakeOut", "r.p.name rest"], "nested");
    assert_eq!(of("temp"), ["mkp().name TakeOut", "mkp().name temp rest"], "temp");
    assert_eq!(of("both"), ["p.a Dup", "p.a copied After", "p.b TakeOut", "p.b rest"], "both");
    assert_eq!(of("looped"), ["p.name Dup", "p.name copied Loop", "end p maybe"], "looped");
    assert_eq!(of("merged"), ["m.s TakeOut", "m.s rest", "m Move"], "merged");
    assert_eq!(of("one_side"), ["p.name TakeOut", "p.name rest", "end p maybe"], "one_side");
    assert_eq!(of("borrowed"), ["q.name Dup", "q.name copied Head", "end o"], "borrowed");
}

const IN_CALL: &str = "pub fn id(k: U32) -> U32 { k }
pub fn whole(move s: Str) uses {Alloc} {
  match s { x => sn(s, x.len()) }
}
pub fn inner(move s: Str) uses {Alloc} {
  match s { x => sn(s, id(x.len())) }
}
pub fn after(move s: Str) uses {Alloc} {
  match s { x => { sn(s, 1)\n tk(x.len()) } }
}
pub fn itself(move s: Str) uses {Alloc} {
  sn(s, s.len())
}
pub fn tail(move s: Str, c: Bool) uses {Alloc} {
  match s { x => sn(if c { s } else { \"z\" }, x.len()) }
}
pub fn again(move s: Str, c: Bool) uses {Alloc} {
  match s { x => sn(s, { if c { ts(s) }\n x.len() }) }
}
pub fn under(move p: P2) uses {Alloc} {
  match p { P2 { a: x, b: _ } => sn(p.a, x.len()) }
}
pub fn rest(move p: P2) uses {Alloc} {
  match p { P2 { a: _, b: y } => sn(p.a, y.len()) }
}
pub fn copy_rest(move p: P) uses {Alloc} {
  match p { x => sn(p.name, x.n + 1) }
}
pub fn whole_rest(move p: P2) uses {Alloc} {
  match p { x => sn(p.a, x.b.len()) }
}
";

/// R-578 (§5.2's definition X, S-796, S-1284, S-1325): a Dup value a direct
/// argument releases moves while a later argument of the call (an inner
/// call in it too) reads a binding derived from it: of the whole, or of a
/// path, a place apart from its rest not Copy (under the field, a Copy
/// rest). Else it copies: read after the call, read itself (S-802), a tail
/// (A4), a place of the rest, and a root released again in the argument
/// (one release of the set not of the call).
#[test]
fn a_release_of_a_direct_argument_moves_while_its_call_is_open() {
    let of = |name: &str| rows(IN_CALL, name);
    assert_eq!(of("whole"), ["s Release"], "whole");
    assert_eq!(of("inner"), ["s Release"], "inner");
    assert_eq!(of("after"), ["s Dup", "s copied After", "end s"], "after");
    assert_eq!(of("itself"), ["s Dup", "s copied After", "end s"], "itself");
    assert_eq!(of("tail"), ["s Dup", "s copied After", "end s"], "tail");
    assert_eq!(of("again"), ["s Dup", "s copied After", "s Dup", "s copied After", "end s"], "again");
    assert_eq!(of("under"), ["p.a TakeOut", "p.a rest"], "under");
    assert_eq!(of("rest"), ["p.a Dup", "p.a copied After", "end p"], "rest");
    assert_eq!(of("copy_rest"), ["p.name TakeOut", "p.name rest"], "copy_rest");
    assert_eq!(of("whole_rest"), ["p.a Dup", "p.a copied After", "end p"], "whole_rest");
}
