//! W5-18: a continued analysis leaves std's part of the base as it was (a
//! write there would change what std's bodies read, with no sign in the
//! diagnostics of the package unless it uses that part).

use std::collections::BTreeMap;
use std::fmt::Debug;
use std::sync::{Arc, Mutex, OnceLock};

use onsa_diag::FileId;
use onsa_diag::hash::with_seed;
use onsa_diag::internal::InternalBug;

use crate::tests::{parsed_modules, std_package};
use crate::{Analysis, Base, BaseError, DefId, Module, Package, analyze, analyze_on};

/// std and its base, made once for the tests of the crate.
fn base() -> &'static (Arc<Package>, Mutex<Base>) {
    static BASE: OnceLock<(Arc<Package>, Mutex<Base>)> = OnceLock::new();
    BASE.get_or_init(|| {
        let std = std_package();
        (std.clone(), Mutex::new(Base::new(std)))
    })
}

/// The entries of a table, in the order of their keys, as text.
fn sorted<K: Debug, V: Debug>(entries: impl Iterator<Item = (K, V)>) -> String {
    let map: BTreeMap<String, String> = entries.map(|(k, v)| (format!("{k:?}"), format!("{v:?}"))).collect();
    format!("{map:?}")
}

/// The base's part of `a`, whose first `n` defs, `t` types and `m`
/// modules are the base's: what the stages of std made, each table of its keys.
fn std_part(a: &Analysis, n: (usize, usize, usize, u32)) -> Vec<(&'static str, String)> {
    let std = |d: &DefId| (d.0 as usize) < n.0;
    let inner = |t: &onsa_diag::hash::HashMap<String, DefId>| sorted(t.iter());
    vec![
        ("plans", canonical(&a.plans_text(n.0, n.3))),
        ("defs", format!("{:?}", a.defs.read_all().take(n.0).collect::<Vec<_>>())),
        ("types", format!("{:?}", (0..n.1 as u32).map(|i| a.types.get(crate::TyId(i))).collect::<Vec<_>>())),
        ("modules.mods", format!("{:?}", &a.modules.mods[..n.2])),
        ("prims", sorted(a.prims.iter())),
        ("bodies", sorted(a.bodies.read_all().filter(|e| std(e.0)))),
        ("names", sorted(a.names.read_all().filter(|e| std(e.0)))),
        ("assoc", sorted(a.modules.assoc.iter().filter(|e| std(e.0)).map(|(k, t)| (k, inner(t))))),
        ("assoc_builtin", sorted(a.modules.assoc_builtin.iter().map(|(k, t)| (k, inner(t))))),
        ("decls.heads", sorted(a.decls.heads.iter().filter(|e| std(e.0)))),
    ]
}

/// Packages that continue the base and read std in each stage.
const INPUTS: &[&str] = &[
    "pub fn f() -> I32 {\n  1\n}\n",
    "pub flow gain(x: F32 at sample, g: F32 at param) -> F32 at sample {\n  let y = prev~(x)\n  (x + y) * g\n}\n",
    "use std.test.{Gen}\n\npub struct S {\n  g: Gen[S],\n}\n\npub struct T {\n  t: Option[T],\n}\n",
    "pub const small: I32 = 1\n\npub fn f() -> I32 {\n  small + I32.MAX\n}\n",
    "use std.core.Result.{map_err}\n\npub fn f() -> I32 {\n  1\n}\n",
    "pub struct Show {\n  x: I32,\n}\n\npub fn panic() -> I32 {\n  1\n}\n",
    "pub const TAU: F32 = F32.PI * 2.0\n\npub fn f() -> F32 {\n  TAU + F32.EPSILON\n}\n",
    "use std.math.{sqrt}\n\npub fn f(x: F32) -> F32 {\n  let r: Result[F32, I32] = Ok(sqrt(x))\n  match r {\n    Ok(v) => v,\n    Err(_) => 0.0,\n  }\n}\n",
    "pub fn f(n: U32) -> U32 {\n  let b: Buf[F32] = Buf.zeroed(n)\n  let s: Str = \"ab\"\n  b.len() + s.len()\n}\n",
];

#[test]
fn a_continued_analysis_leaves_std_part_of_the_base() {
    let (std, base) = base();
    let guard = base.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let before = guard.analysis.as_ref().expect("std alone has no diagnostic");
    let n = (before.defs.len(), before.types.len(), before.modules.mods.len(), before.flows.instance_count());
    assert!(n.0 > 0 && n.1 > 0 && n.2 > 0, "the base has std's defs, types and modules");
    let expected = std_part(before, n);
    let shared = std::ptr::from_ref(&before.defs[0]);
    drop(guard);
    for src in INPUTS {
        let parsed = onsa_syntax::parse(FileId(0), src);
        let module = Module::new(vec!["main".into()], FileId(0), src.to_string(), parsed);
        let a = analyze_on(&Package::new("t", vec![module], vec![std.clone()]), base);
        assert!(a.continues(), "{src}");
        assert_eq!(shared, std::ptr::from_ref(&a.defs[0]));
        assert!(a.defs.len() > n.0);
        assert_eq!(base.lock().unwrap().analysis.as_ref().unwrap().defs.len(), n.0);
        for ((what, was), (_, now)) in expected.iter().zip(std_part(&a, n)) {
            assert!(*was == now, "{what} of std changed by\n{src}");
        }
    }
}

/// The text of `{:?}` with the entries of each table and set in one order: a
/// table lists them in the order of its seed and of how it grew, and a read
/// back one was made another way. `{` is a table when no space follows it,
/// as a struct writes `Name { a: 1 }`. The strings are read whole.
fn canonical(debug: &str) -> String {
    /// Reads the entries to the `}` after `i` and returns the text and the place after it.
    fn table(s: &[u8], mut i: usize) -> (String, usize) {
        let mut entries = vec![String::new()];
        loop {
            let (text, next) = upto_end(s, i);
            entries.last_mut().unwrap().push_str(&text);
            i = next;
            match s.get(i) {
                Some(b',') => {
                    entries.push(String::new());
                    i += 2;
                }
                _ => break,
            }
        }
        entries.sort();
        (format!("{{{}}}", entries.join(", ")), i + 1)
    }
    /// Copies what is at depth 0 from `i` to a `,` or a closing bracket,
    /// whichever is first, the tables inside in order.
    fn upto_end(s: &[u8], mut i: usize) -> (String, usize) {
        let mut out = Vec::new();
        let mut depth = 0;
        while let Some(&c) = s.get(i) {
            match c {
                b'"' => {
                    let start = i;
                    i += 1;
                    while s[i] != b'"' {
                        i += if s[i] == b'\\' { 2 } else { 1 };
                    }
                    i += 1;
                    out.extend_from_slice(&s[start..i]);
                    continue;
                }
                b'\'' if s.get(i + 2) == Some(&b'\'') => {
                    out.extend_from_slice(&s[i..i + 3]);
                    i += 3;
                    continue;
                }
                b'{' if s.get(i + 1) != Some(&b' ') => {
                    let (text, next) = table(s, i + 1);
                    out.extend_from_slice(text.as_bytes());
                    i = next;
                    continue;
                }
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' if depth == 0 => break,
                b')' | b']' | b'}' => depth -= 1,
                b',' if depth == 0 => break,
                _ => {}
            }
            out.push(c);
            i += 1;
        }
        (String::from_utf8(out).expect("cut at ASCII"), i)
    }
    let s = debug.as_bytes();
    let (text, end) = upto_end(s, 0);
    assert_eq!(end, s.len(), "the text of `{{:?}}` ends at its one value");
    text
}

/// The first place the two texts part, with what is around it.
fn parting(a: &str, b: &str) -> String {
    let at = a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count();
    let around =
        |s: &str| String::from_utf8_lossy(&s.as_bytes()[at.saturating_sub(150)..(at + 150).min(s.len())]).to_string();
    format!("at {at} of {} and {}:\n{}\n{}", a.len(), b.len(), around(a), around(b))
}

/// All of a base and of its std, in one order, but the trees, which are not
/// written ([`Module::tree`]): a field of [`onsa_syntax::ParsedAst`] is in it.
/// Every AST and every chunk of the tables is read back first.
fn whole(std: &Package, base: &Base) -> String {
    let a = base.analysis.as_ref().expect("a base");
    let _read = (a.defs.read_all().count(), a.bodies.read_all().count(), a.names.read_all().count());
    let modules: Vec<_> = std.modules.iter().map(|m| (&m.segments, m.file, &m.text, &*m.parsed)).collect();
    canonical(&format!("{:?}", (std.name.as_str(), std.role, std.deps.len(), modules, &base.analysis)))
}

#[test]
fn canonical_orders_the_tables_and_keeps_the_rest() {
    let a = "S { a: {2: [(1, \"}, \")], 1: {x, y}}, b: {b, a} }";
    let b = "S { a: {1: {y, x}, 2: [(1, \"}, \")]}, b: {a, b} }";
    assert_eq!(canonical(a), canonical(b));
    assert_ne!(canonical("[1, 2]"), canonical("[2, 1]"));
    assert_ne!(canonical("S { a: 1, b: 2 }"), canonical("S { b: 2, a: 1 }"));
    assert_ne!(canonical("{1: 2, 3: 4}"), canonical("{1: 4, 3: 2}"));
}

#[test]
fn a_base_read_back_is_the_base_written() {
    let std = std_package();
    // Written from tables of one seed and read into tables of another.
    let base = with_seed(1, || Base::new(std.clone()));
    let bytes = base.encode().expect("the base writes");
    let (read_std, read) = with_seed(2, || Base::decode(bytes.leak())).expect("the base reads back");
    assert!(read.usable(), "the base keeps its analysis");
    assert!(read_std.modules.iter().all(|m| m.tree.is_none()), "no tree is read back");
    let (was, now) = (whole(&std, &base), whole(&read_std, &read));
    assert!(was == now, "{}", parting(&was, &now));
}

#[test]
fn the_bytes_of_one_seed_are_one() {
    let std = std_package();
    let write = || with_seed(0, || Base::new(std.clone())).encode().expect("the base writes");
    assert!(write() == write(), "the same bytes from the same seed");
}

#[test]
fn bytes_that_are_no_base_are_an_error() {
    let (_, base) = self::base();
    let bytes: &'static [u8] = base.lock().unwrap().encode().expect("the base writes").leak();
    for cut in [0, 1, bytes.len() / 2, bytes.len() - 1] {
        assert!(matches!(Base::decode(&bytes[..cut]), Err(BaseError::Format(_))), "cut at {cut}");
    }
    let mut more = bytes.to_vec();
    more.extend([0, 0, 0]);
    assert!(matches!(Base::decode(more.leak()), Err(BaseError::Trailing(3))));
}

/// The head of the bytes, and the bytes that are a head alone (W5-19).
#[test]
fn the_head_tells_another_compiler_and_no_base() {
    let mark = Base::unusable_bytes().expect("the head writes");
    assert!(matches!(Base::decode(mark.clone().leak()), Err(BaseError::Unusable)));
    let (_, base) = self::base();
    let bytes = base.lock().unwrap().encode().expect("the base writes");
    assert_eq!(bytes[..mark.len()], mark, "a base begins with the head");
    for i in 0..mark.len() {
        // The low bit of a byte of a varint: a head of another value.
        let mut other = bytes.clone();
        other[i] ^= 1;
        assert!(matches!(Base::decode(other.leak()), Err(BaseError::OtherHead)), "byte {i}");
    }
}

#[test]
fn a_package_that_is_not_the_embedded_std_is_not_written() {
    let (std, _) = base();
    let module =
        |text: &str| Module::new(vec!["main".into()], FileId(0), text.to_string(), onsa_syntax::parse(FileId(0), text));
    let other = Base::new(Arc::new(Package::std(vec![module("pub fn f() -> I32 {\n  1\n}\n")])));
    assert!(matches!(other.encode(), Err(BaseError::NotEmbedded)));
    let dep = Base::new(Arc::new(Package::new("t", vec![module("pub fn f() -> I32 {\n  1\n}\n")], vec![std.clone()])));
    assert!(matches!(dep.encode(), Err(BaseError::NotEmbedded)));
}

#[test]
fn a_base_with_no_analysis_is_not_written() {
    let (std, _) = base();
    let unusable = Base { std: std.clone(), analysis: None };
    assert!(matches!(unusable.encode(), Err(BaseError::Unusable)));
}

/// Inputs with a diagnostic of each stage, which a continued analysis reports as a fresh one.
const WRONG: &[&str] = &[
    "pub fn f() -> I32 {\n  1\n",
    "pub fn f() -> I32 {\n  nothing\n}\n",
    "pub fn f() -> I32 {\n  true\n}\n",
    "use std.core.Option.{nothing}\n\npub fn f() -> I32 {\n  1\n}\n",
    "pub struct S {\n  s: S,\n}\n",
    "pub fn f(x: Option[I32]) -> I32 {\n  match x {\n    Some(v) => v,\n  }\n}\n",
    "pub fn f(x: Buf[F32]) -> Buf[F32] {\n  let y = x\n  let z = x\n  z\n}\n",
    "pub flow gain(x: F32 at sample, g: F32 at param) -> F32 at param {\n  x * g\n}\n",
];

/// Inputs whose analysis continues what a base holds of std besides its
/// tables (W9-10): the graph of the declarations, through std's generic types
/// and constants and in cycles, the cycles of the constants with the order of
/// their reports, and the candidates of the E0320, one of them a note (the
/// name by the rule is bound in the module).
const ORDERS: &[&str] = &[
    "pub struct A {\n  o: Option[A],\n}\n\npub struct B {\n  r: Result[I32, B],\n}\n\npub struct C {\n  t: (I32, C),\n}\n\npub struct D {\n  a: [D; 2],\n}\n\npub struct E {\n  o: Option[[(E, I32); 1]],\n}\n",
    "use std.test.{Gen}\n\nuse std.text.{FixedStr}\n\npub const N: U32 = 4\n\ntype Bits = [F32; N]\n\ntype Opt = Option[Bits]\n\ntype G = Gen[Opt]\n\npub struct S {\n  b: Opt,\n  r: Result[Opt, Bits],\n  g: G,\n  t: FixedStr[N],\n}\n\npub fn f(s: S) -> U32 {\n  N + U32.BITS\n}\n",
    "type L1 = Option[L2]\n\ntype L2 = Result[L1, I32]\n\npub struct T {\n  l: L1,\n}\n\npub const K: [I32; K2] = [1; K2]\n\npub const K2: U32 = K[0]\n\npub const Z: [I32; Z] = [1]\n",
    "pub const B: I32 = A + I32.MAX\n\npub const A: I32 = B\n\npub const D: I32 = C\n\npub const C: I32 = D * I32.MIN\n\npub const E: I32 = E\n",
    "pub fn badName() -> I32 {\n  1\n}\n\npub fn f() -> I32 {\n  let bad_name = 2\n  bad_name + badName()\n}\n\npub fn g(someValue: I32) -> I32 {\n  someValue + I32.MAX\n}\n",
];

/// Inputs that write in std's tables: the analysis falls back to a fresh one,
/// which runs every stage on the std it has, read back or parsed.
const FALLS_BACK: &[&str] = &[
    "impl I32 {\n  pub fn twice(self) -> I32 {\n    self * 2\n  }\n}\n\npub fn f() -> I32 {\n  let x: I32 = 3\n  x.twice()\n}\n",
    "use std.test.{Gen}\n\ntype G = Gen[I32]\n\nimpl G {\n  pub fn n(self) -> I32 {\n    1\n  }\n}\n",
];

#[test]
fn an_analysis_on_a_base_read_back_is_the_fresh_one() {
    // As a base made ahead: of the seed 0, and read with this process's.
    let parsed = std_package();
    let bytes = with_seed(0, || Base::new(parsed.clone())).encode().expect("the base writes");
    let (std, read) = Base::decode(bytes.leak()).expect("the base reads back");
    let walked = |a: &Analysis| a.decls.graph.shown();
    let none = walked(&Analysis::default());
    assert!(walked(read.analysis.as_ref().expect("a base")) != none, "the base holds the graph of std's declarations");
    let read = Mutex::new(read);
    let mut candidates = (0, 0);
    for src in INPUTS.iter().chain(WRONG).chain(ORDERS).chain(FALLS_BACK) {
        let module =
            || Module::new(vec!["main".into()], FileId(0), src.to_string(), onsa_syntax::parse(FileId(0), src));
        let on = |std: &Arc<Package>| Package::new("t", vec![module()], vec![std.clone()]);
        let continued = analyze_on(&on(&std), &read);
        assert_eq!(continued.continues(), !FALLS_BACK.contains(src), "the std read back is the base's\n{src}");
        let fresh = analyze(&on(&parsed));
        let on_read = analyze(&on(&std));
        let text = |a: &Analysis| format!("{:?}", (&a.diagnostics, &a.path_diagnostics));
        assert_eq!(text(&continued), text(&fresh), "{src}");
        assert_eq!(text(&on_read), text(&fresh), "{src}");
        let reported = !fresh.diagnostics.is_empty() || !module().parsed.diagnostics.is_empty();
        assert!(reported || !WRONG.contains(src), "no diagnostic of\n{src}");
        assert!(walked(&continued) == walked(&fresh), "the graph of the declarations of\n{src}");
        // Of the syntax stage too, as a check gives them (`onsa_driver::analyze`).
        let renamed = |pkg: &Package, a: &Analysis| {
            let parsed = pkg.modules.iter().flat_map(|m| m.parsed.diagnostics.iter());
            let mut ds: Vec<_> = parsed.chain(&a.diagnostics).cloned().collect();
            crate::rename_fixes(pkg, a, &mut ds);
            ds
        };
        let (was, now) = (renamed(&on(&parsed), &fresh), renamed(&on(&std), &continued));
        assert_eq!(format!("{was:?}"), format!("{now:?}"), "the candidates of\n{src}");
        let e0320 = now.iter().filter(|d| d.code == onsa_diag::Code::E0320);
        e0320.for_each(|d| if d.fixes.is_empty() { candidates.1 += 1 } else { candidates.0 += 1 });
    }
    assert!(candidates.0 > 0 && candidates.1 > 0, "an E0320 renamed and one by hand: {candidates:?}");
}

/// `src` as the module of a package on std: with its tree, or without it as a
/// module of a std read back.
fn on_std(src: &str, tree: bool) -> Analysis {
    let mut module = Module::new(vec!["main".into()], FileId(0), src.to_string(), onsa_syntax::parse(FileId(0), src));
    if !tree {
        module.tree = None;
    }
    analyze(&Package::new("t", vec![module], vec![std_package()]))
}

/// A module read back has `@mem` of a `let` on its AST: its E0818 is there
/// without the tree, in a fresh analysis too.
#[test]
fn a_module_without_its_tree_reports_the_storage_attribute() {
    let src = "pub flow g(x: F32 at sample) -> F32 at sample {\n  @mem(bulk) let d = prev~(x)\n  d\n}\n";
    let text = |a: &Analysis| format!("{:?}", a.diagnostics);
    let with_tree = on_std(src, true);
    assert!(with_tree.diagnostics.iter().any(|d| d.code == onsa_diag::Code::E0818), "{}", text(&with_tree));
    assert_eq!(text(&on_std(src, false)), text(&with_tree));
}

/// The candidate of an `@export` that is not `pub` reads the tree: without it
/// the analysis stops with an internal error at the name, and gives no
/// diagnostic with no candidate.
#[test]
fn a_module_without_its_tree_stops_at_what_reads_the_tree() {
    let src = "@export\nfn f() -> I32 {\n  1\n}\n";
    let with_tree = on_std(src, true);
    assert!(with_tree.diagnostics.iter().any(|d| d.code == onsa_diag::Code::E0303 && !d.fixes.is_empty()));
    let payload = std::panic::catch_unwind(|| on_std(src, false)).expect_err("an internal error");
    let bug = payload.downcast::<InternalBug>().expect("an internal error of the compiler");
    let span = bug.span.expect("at a position");
    assert_eq!(&src[span.start as usize..span.end as usize], "f", "{}", bug.message);
}

/// The bytes of the base of std as a build writes them (the seed 0), and
/// where the chunk of the AST of each module is in them and then the chunk of
/// the tables of each `ModId`, which end the bytes in this order (W9-10).
struct Written {
    bytes: &'static [u8],
    asts: Vec<std::ops::Range<usize>>,
    tables: Vec<std::ops::Range<usize>>,
}

fn written() -> &'static Written {
    static WRITTEN: OnceLock<Written> = OnceLock::new();
    WRITTEN.get_or_init(|| {
        let (std, _) = base();
        let base = with_seed(0, || Base::new(std.clone()));
        let bytes = base.encode().expect("the base writes").leak();
        let asts = std.modules.iter().map(|m| postcard::to_stdvec(&*m.parsed).expect("the AST writes").len());
        let tables = base.analysis.as_ref().and_then(|a| a.std_tables()).expect("std's layer").encode();
        let lens: Vec<usize> = asts.chain(tables.expect("the tables write").iter().map(Vec::len)).collect();
        let mut at = bytes.len() - lens.iter().sum::<usize>();
        let mut ranges: Vec<_> = (lens.iter())
            .map(|len| {
                at += len;
                at - len..at
            })
            .collect();
        let tables = ranges.split_off(std.modules.len());
        Written { bytes, asts: ranges, tables }
    })
}

/// The index of the module `path` of std.
fn module_of(std: &Package, path: &str) -> usize {
    std.modules.iter().position(|m| m.path() == path).expect("a module of std")
}

/// The AST of each module read back when first read is the one written,
/// whatever the order the modules are read in; none is read before, and
/// showing a module (`{:?}`) reads none.
#[test]
fn a_chunk_read_later_is_the_one_written() {
    let (std, _) = base();
    let shown = |m: &Module| (format!("{:?}", &*m.parsed), m.parsed.places());
    let was: Vec<_> = std.modules.iter().map(shown).collect();
    let n = was.len();
    assert!(n > 1, "the modules of std");
    let alternate = (0..n).step_by(2).chain((1..n).step_by(2));
    for order in [(0..n).collect::<Vec<_>>(), (0..n).rev().collect(), alternate.collect()] {
        let (read, _) = Base::decode(written().bytes).expect("the base reads back");
        assert!(format!("{read:?}").contains("<not read back>"));
        assert!(read.modules.iter().all(|m| !m.parsed.read_back()), "a chunk read before it is read");
        for &k in &order {
            assert!(shown(&read.modules[k]) == was[k], "{} read in the order {order:?}", read.modules[k].path());
        }
        assert!(read.modules.iter().all(|m| m.parsed.read_back()));
    }
}

/// A chunk that does not read is an internal error at its module when it is
/// first read, and again when it is read again; the others read.
#[test]
fn a_chunk_that_does_not_read_is_an_internal_error_at_its_module() {
    let (std, _) = base();
    let k = module_of(std, "core.seq");
    let mut bad = written().bytes.to_vec();
    bad[written().asts[k].clone()].fill(0xff);
    let (read, _) = Base::decode(bad.leak()).expect("the chunks are read when first read");
    for _ in 0..2 {
        let module = &read.modules[k];
        let payload = std::panic::catch_unwind(|| module.parsed.diagnostics.len()).expect_err("an internal error");
        let bug = payload.downcast::<InternalBug>().expect("an internal error of the compiler");
        assert_eq!(bug.span, Some(onsa_diag::Span::empty(module.file, 0)), "{}", bug.message);
        assert!(bug.message.contains("does not read"), "{}", bug.message);
        assert!(!module.parsed.read_back());
    }
    let next = &read.modules[k + 1];
    assert_eq!(format!("{:?}", &*next.parsed), format!("{:?}", &*std.modules[k + 1].parsed));
}

/// Threads that first read the same chunks at once see one value of each.
#[test]
fn threads_read_a_chunk_at_once() {
    const THREADS: usize = 8;
    let (read, _) = Base::decode(written().bytes).expect("the base reads back");
    let n = read.modules.len();
    let at_once = std::sync::Barrier::new(THREADS);
    let seen: Vec<Vec<usize>> = std::thread::scope(|s| {
        let reader = |t: usize| {
            let (read, at_once) = (&read, &at_once);
            move || {
                at_once.wait();
                // From the same module, then each from its own.
                let order = [0].into_iter().chain((0..n).map(|i| (i + t) % n));
                let mut seen: Vec<_> = order.map(|k| (k, &*read.modules[k].parsed as *const _ as usize)).collect();
                seen.sort();
                seen.dedup();
                seen.into_iter().map(|(_, p)| p).collect()
            }
        };
        let threads: Vec<_> = (0..THREADS).map(|t| s.spawn(reader(t))).collect();
        threads.into_iter().map(|t| t.join().expect("the thread reads")).collect()
    });
    assert!(seen.iter().all(|s| *s == seen[0]), "one value of each chunk");
    assert!(read.modules.iter().all(|m| m.parsed.read_back()));
}

/// What the tables of the bodies answer of the def `d`, as text in one order.
fn answers(a: &Analysis, d: DefId) -> String {
    canonical(&format!("{:?}", (a.bodies.get(&d), a.names.get(&d))))
}

/// The modules that hold a def of `a`.
fn with_defs(a: &Analysis) -> Vec<String> {
    let mut paths: Vec<String> = a.defs.read_all().map(|d| a.modules.mods[d.module.0 as usize].path.clone()).collect();
    paths.sort();
    paths.dedup();
    paths
}

/// Each def of a base read back has the entries of the tables of std
/// analyzed, whatever the order the chunks of the tables are read in: an
/// entry a chunk does not hold or does not find would be "none" here (W9-10).
/// None is read before, and showing the tables (`{:?}`) reads none.
#[test]
fn a_chunk_of_the_tables_read_later_answers_as_std_analyzed() {
    // The tables of a fresh analysis of std, of one layer.
    let (std, _) = base();
    let made = &with_seed(0, || analyze(std));
    let n = made.defs.len() as u32;
    let was: Vec<String> = (0..n).map(|d| answers(made, DefId(d))).collect();
    let held = |f: fn(&Analysis, DefId) -> bool| (0..n).filter(|&d| f(made, DefId(d))).count();
    let counts = [held(|a, d| a.bodies.contains_key(&d)), held(|a, d| a.names.contains_key(&d))];
    assert!(counts.iter().all(|&c| c > 0 && c < n as usize), "entries and defs with none: {counts:?}");
    let alternate = (0..n).step_by(2).chain((1..n).step_by(2));
    for order in [(0..n).collect::<Vec<_>>(), (0..n).rev().collect(), alternate.collect()] {
        let (_, read) = Base::decode(written().bytes).expect("the base reads back");
        let a = read.analysis.as_ref().expect("a base");
        assert!(format!("{:?}", a.bodies).contains("<not read back>"));
        assert_eq!(read.tables_read_back(), Vec::<String>::new(), "a chunk read before it is read");
        for &d in &order {
            assert!(answers(a, DefId(d)) == was[d as usize], "{:?} read in the order {order:?}", a.def(DefId(d)));
        }
        let mut read_back = read.tables_read_back();
        read_back.sort();
        assert_eq!(read_back, with_defs(a), "the chunk of each module with a def");
    }
}

/// A chunk of the tables that does not read is an internal error at its
/// module when it is first read, and again when it is read again; the
/// others read.
#[test]
fn a_chunk_of_the_tables_that_does_not_read_is_an_internal_error_at_its_module() {
    let (std, _) = base();
    let k = module_of(std, "core.seq");
    let mut bad = written().bytes.to_vec();
    let (_, read) = Base::decode(written().bytes).expect("the base reads back");
    let a = read.analysis.as_ref().expect("a base");
    let m = a.modules.mods.iter().position(|i| i.module == Some(k)).expect("the id of the module");
    bad[written().tables[m].clone()].fill(0xff);
    let (_, read) = Base::decode(bad.leak()).expect("the chunks are read when first read");
    let a = read.analysis.as_ref().expect("a base");
    let of = |m: usize| a.defs.read_all().position(|d| d.module.0 as usize == m).map(|d| DefId(d as u32));
    let d = of(m).expect("a def of core.seq");
    for _ in 0..2 {
        let payload = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| a.names.get(&d).is_some()))
            .expect_err("an internal error");
        let bug = payload.downcast::<InternalBug>().expect("an internal error of the compiler");
        assert_eq!(bug.span, Some(onsa_diag::Span::empty(std.modules[k].file, 0)), "{}", bug.message);
        assert!(bug.message.contains("does not read"), "{}", bug.message);
        assert!(read.tables_read_back().is_empty());
    }
    let other = (0..a.modules.mods.len()).filter(|&o| o != m).find_map(of).expect("a def of another module");
    assert_eq!(answers(a, other), answers(base().1.lock().unwrap().analysis.as_ref().unwrap(), other));
}

/// Threads that first read the same definitions and body tables at once
/// see one value of each entry.
#[test]
fn threads_read_a_chunk_of_the_tables_at_once() {
    const THREADS: u32 = 4;
    let (_, read) = Base::decode(written().bytes).expect("the base reads back");
    let a = read.analysis.as_ref().expect("a base");
    let (n, bodies, defs) = (a.defs.len() as u32, &a.bodies, &a.defs);
    let first = base()
        .1
        .lock()
        .unwrap()
        .analysis
        .as_ref()
        .unwrap()
        .defs
        .read_all()
        .position(|d| d.as_flow().is_some())
        .expect("a std flow") as u32;
    assert!(read.flow_defs_read_back().is_empty());
    let at_once = std::sync::Barrier::new(THREADS as usize);
    let seen: Vec<Vec<(usize, usize)>> = std::thread::scope(|s| {
        let reader = |t: u32| {
            let at_once = &at_once;
            move || {
                at_once.wait();
                // From the same def, then each from its own.
                let order = [first].into_iter().chain((0..n).map(|d| (d + t * n / THREADS) % n));
                let mut seen: Vec<_> = order
                    .map(|d| {
                        (
                            d,
                            (
                                std::ptr::from_ref(&defs[d as usize]) as usize,
                                bodies.get(&DefId(d)).map_or(0, |b| b as *const _ as usize),
                            ),
                        )
                    })
                    .collect();
                seen.sort();
                seen.dedup();
                seen.into_iter().map(|(_, p)| p).collect()
            }
        };
        let threads: Vec<_> = (0..THREADS).map(|t| s.spawn(reader(t))).collect();
        threads.into_iter().map(|t| t.join().expect("the thread reads")).collect()
    });
    assert!(seen.iter().all(|s| *s == seen[0]), "one value of each entry");
    assert!(seen[0].iter().any(|&(_, p)| p != 0), "entries read");
}

/// A write of a def of std in a table of a continued analysis is an
/// internal error: the tables of std are the base's, shared by every copy.
#[test]
fn a_write_of_a_def_of_std_in_a_continued_analysis_is_an_internal_error() {
    let (std, base) = base();
    let src = "pub fn f() -> I32 {\n  1\n}\n";
    let module = Module::new(vec!["main".into()], FileId(0), src.to_string(), onsa_syntax::parse(FileId(0), src));
    let mut a = analyze_on(&Package::new("t", vec![module], vec![std.clone()]), base);
    assert!(a.continues());
    // The first def of std, its last, and then the first of the package.
    let n = base.lock().expect("the base").analysis.as_ref().expect("a base").defs.len() as u32;
    for d in [DefId(0), DefId(n - 1)] {
        let payload = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| a.defs[d.0 as usize].name.clear()))
            .expect_err("a write of a shared definition");
        assert!(payload.downcast::<InternalBug>().is_ok(), "{d:?}");
        let payload = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| a.names.remove(&d)))
            .expect_err("an internal error");
        assert!(payload.downcast::<InternalBug>().is_ok(), "{d:?}");
    }
    assert_eq!(a.def(DefId(n)).name, "f");
    let names = a.names.remove(&DefId(n)).expect("the names of f");
    a.names.insert(DefId(n), names);
    assert!(a.names.get(&DefId(n)).is_some());
}

/// The places of each module of std, parsed here and read back, are the
/// expressions and the patterns of its AST: the bound of the tries of
/// lowering (`onsa_core::lower_with`) counts them with no chunk read.
#[test]
fn the_places_of_a_module_are_the_expressions_and_the_patterns_of_its_ast() {
    let (std, _) = base();
    let (read, _) = Base::decode(written().bytes).expect("the base reads back");
    for m in std.modules.iter().chain(read.modules.iter()) {
        assert_eq!(m.parsed.places(), m.parsed.ast.exprs.len() + m.parsed.ast.pats.len(), "{}", m.path());
    }
    assert!(std.modules.iter().any(|m| !m.parsed.ast.pats.is_empty()), "a module of std with patterns");
}

/// A base keeps none of the uses std's analysis recorded, made here and
/// read back: no E0320 of a package renames a declaration of std.
#[test]
fn a_base_keeps_no_use_of_std() {
    let (_, read) = Base::decode(written().bytes).expect("the base reads back");
    let made = base().1.lock().expect("the base");
    for base in [&*made, &read] {
        assert!(base.analysis.as_ref().expect("a base").uses.borrow().is_empty());
    }
}

/// A failed std has no usable base. A fresh analysis reports each error
/// once, even when the following package also runs the same stage.
#[test]
fn a_failed_std_is_reported_once() {
    use onsa_diag::Code;
    for (code, files) in [
        (Code::E0711, vec![("bad", "pub fn whole(inout b: Buf[F32]) -> Buf[F32] {\n  b\n}\n")]),
        (
            Code::E0310,
            vec![
                ("left", "use right\n\npub fn f() -> I32 { right.g() }\n"),
                ("right", "use left\n\npub fn g() -> I32 { left.f() }\n"),
            ],
        ),
        (Code::E0311, vec![("bad", "pub struct Loop {\n  next: Loop,\n}\n")]),
    ] {
        let mut modules = parsed_modules(crate::std_modules());
        modules.extend(crate::tests::pkg_at("bad", 1, &files, vec![]).modules);
        let std = Arc::new(Package::std(modules));
        let pkg = Package::new("t", vec![crate::tests::module("")], vec![std.clone()]);
        let base = Base::new(std);
        assert!(!base.usable());
        let a = analyze_on(&pkg, &Mutex::new(base));
        assert_eq!(crate::tests::codes(&a), [code], "{:?}", a.diagnostics);
        assert!(a.path_diagnostics.is_empty());
        if code == Code::E0711 {
            let whole = crate::tests::def(&a, "whole");
            assert_eq!(a.failures.of_def(whole), Some(onsa_diag::Stage::Modes));
        }
    }
}

mod flow_tests;

#[test]
fn std_flow_plans_survive_continuation_and_read_back() {
    use flow_tests::*;
    use onsa_diag::Code;
    let mut table = crate::std_modules().to_vec();
    table.push(crate::StdModule { segments: &["trial"], file: "trial.onsa", text: FLOWS });
    let std = Arc::new(Package::std(parsed_modules(&table)));
    for m in &std.modules {
        assert!(m.parsed.diagnostics.is_empty(), "{:?}", m.parsed.diagnostics);
    }
    let base = Base::new(std.clone());
    let before = base.analysis.as_ref().unwrap_or_else(|| panic!("{:?}", analyze(&std).diagnostics));
    let n = before.defs.len();
    let groups = before.flows.instance_count();
    // mid and leaf at param and init, and h with the constant argument.
    let existing = self::base().1.lock().unwrap().analysis.as_ref().unwrap().flows.instance_count();
    assert_eq!(groups, existing + 5);
    let names: Vec<_> = before.defs.read_all().map(|d| d.name.clone()).collect();
    let original = canonical(&before.plans_text(n, groups));
    let bytes = base.encode_with(&table).unwrap().leak();
    let base = Mutex::new(base);
    let pkg = |dep: &Arc<Package>, src| Package::new("t", vec![crate::tests::module(src)], vec![dep.clone()]);
    for (src, expected, asts) in
        [("", vec![], vec![]), (REUSE, vec!["trial"], vec![]), (NEW_GROUP, vec!["trial"], vec!["trial"])]
    {
        let (dep, decoded) = Base::decode_with(bytes, &table).unwrap();
        let decoded = Mutex::new(decoded);
        let mut a = analyze_on(&pkg(&dep, src), &decoded);
        assert!(a.continues() && a.diagnostics.is_empty());
        assert_eq!(decoded.lock().unwrap().tables_read_back(), expected);
        let mut flows = decoded.lock().unwrap().flow_defs_read_back();
        flows.sort();
        let used = match src {
            REUSE => vec!["h", "leaf", "mid"],
            NEW_GROUP => vec!["gain"],
            _ => vec![],
        };
        assert_eq!(flows, used);
        assert_eq!(dep.modules.iter().filter(|m| m.parsed.read_back()).map(Module::path).collect::<Vec<_>>(), asts);
        if src == REUSE {
            let f = a.plan(crate::FlowId::decl(crate::tests::own_def(&a, "f"))).unwrap();
            let crate::PlanKind::Instance { callee, .. } = f.nodes[0].kind else { panic!("call of mid") };
            assert!(!callee.is_decl());
            for id in [callee, crate::FlowId::decl(callee.flow)] {
                let payload = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    a.flows.plan_mut(id);
                }))
                .expect_err("a write in the base");
                assert!(payload.downcast::<InternalBug>().is_ok());
            }
        }
    }
    let (dep, decoded) = Base::decode_with(bytes, &table).unwrap();
    let decoded = Mutex::new(decoded);
    for &(src, code) in CASES {
        let p = pkg(&std, src);
        let first = analyze(&p);
        let mut inputs = crate::ConstInputs::default();
        if src == TWICE {
            assert!(!first.needs.is_empty());
            inputs.values.extend(first.needs.iter().map(|need| (need.key.clone(), crate::Given::U32(3))));
        }
        let fresh = if inputs.values.is_empty() { first } else { crate::fresh(&p, &inputs) };
        assert!(fresh.needs.is_empty() && fresh.path_diagnostics.is_empty());
        assert!(fresh.diagnostics.iter().map(|d| d.code).eq(code), "{src}: {:?}", fresh.diagnostics);
        let all = |a: &Analysis| canonical(&a.plans_text(a.defs.len(), a.flows.instance_count()));
        let expected = all(&fresh);
        for (dep, b) in [(&std, &base), (&dep, &decoded)] {
            let a = crate::analyze_on_with(&pkg(dep, src), b, &inputs);
            assert_eq!(a.continues(), code != Some(Code::E0307));
            assert_eq!(a.diagnostics, fresh.diagnostics, "{src}");
            assert_eq!(a.path_diagnostics, fresh.path_diagnostics);
            assert!(a.defs.read_all().map(|d| &d.name).eq(fresh.defs.read_all().map(|d| &d.name)), "{src}");
            assert!(a.defs.read_all().take(n).map(|d| &d.name).eq(&names));
            assert_eq!(a.exports, fresh.exports);
            let now = all(&a);
            assert!(expected == now, "{src}: {}", parting(&expected, &now));
            assert_eq!(canonical(&a.plans_text(n, groups)), original, "{src}");
            if src == REUSE {
                assert_eq!(a.flows.instance_count(), groups);
                let f = a.plan(crate::FlowId::decl(crate::tests::own_def(&a, "f"))).unwrap();
                assert!(matches!(f.nodes[0].kind, crate::PlanKind::Instance { callee, .. } if !callee.is_decl()));
            }
            if src == NEW_GROUP {
                assert_eq!(a.flows.instance_count(), groups + 1);
                assert!(!a.exports.is_empty());
            }
        }
    }
}

/// §11.9, S-1216, S-1424. The path notes may stop at the package boundary.
fn check_wrapper(src: &str, merged: Analysis, split: Analysis, error: Option<&str>) {
    let diagnostics =
        |a: &Analysis| a.diagnostics.iter().map(|d| (d.code, d.span, !d.notes.is_empty())).collect::<Vec<_>>();
    let expected = diagnostics(&merged);
    if let Some(at) = error {
        assert_eq!(expected.len(), 1, "{src}: {:?}", merged.diagnostics);
        let (code, span, notes) = expected[0];
        assert_eq!(code, onsa_diag::Code::E0808);
        assert_eq!(span.file, FileId(0));
        assert_eq!(span.start as usize, src.find(at).unwrap());
        assert_eq!(span.text_in(src), "down");
        assert!(notes);
    } else {
        assert!(expected.is_empty(), "{src}: {:?}", merged.diagnostics);
    }
    assert_eq!(diagnostics(&split), expected, "{src}: {:?}", split.diagnostics);
}

#[test]
fn declared_ticks_through_std_wrappers() {
    use crate::tests::{module, pkg};
    let mut table = crate::std_modules().to_vec();
    table.push(crate::StdModule { segments: &["trial"], file: "trial.onsa", text: flow_tests::FLOWS });
    let std = Arc::new(Package::std(parsed_modules(&table)));
    let base = Mutex::new(Base::new(std.clone()));
    let one = "flow w(x: F32 at sample) -> F32 at sample { g~(x) }";
    let two = format!("{one}\nflow v(x: F32 at sample) -> F32 at sample {{ w~(x) }}");
    let init = "flow w(x: F32 at sample) -> F32 at sample { g~(sample_rate()) + x }";
    let param = "flow w(p: F32 at param) -> F32 at sample { g~(p) }";
    let down = "flow w(p: F32 at param) -> F32 at sample { g~(p).down~(2) at sample }";
    let over = "flow w(p: F32 at param) -> F32 at sample { g~(p).down~(4096) at sample }";
    let guarded = "flow w(x: F32 at sample) -> F32 at sample { g~(x).when~(x > 0.0) }";
    let past = Some("down~(4096)");
    for (name, wrapper, call, n, error) in [
        ("g", one, "w", 4096, past),
        ("g", &two, "v", 4096, past),
        ("wg", "", "wg", 4096, past),
        ("g", init, "w", 4096, past),
        ("g", param, "w", 4096, past),
        ("g", down, "w", 2048, Some("down~(2048)")),
        // The inner clock already exceeds U32. Only its own boundary reports it.
        ("g", over, "w", 2, past),
        ("g", one, "w", 2048, None),
        ("mid", &one.replace("g~", "mid~"), "w", 4096, None),
        ("g", guarded, "w", 4096, past),
    ] {
        let src = format!(
            "use std.trial.{{{name}}}

{wrapper}

pub flow f(k: F32 at param) -> F32 at sample {{
  let y = {call}~(k).down~({n})
  y at sample
}}
"
        );
        // Keep the same offsets in main on both sides.
        let merged =
            crate::tests::analyze(&pkg(&[("main", &src.replace("std.", "lib.")), ("lib.trial", flow_tests::FLOWS)]));
        let split = analyze_on(&Package::new("t", vec![module(&src)], vec![std.clone()]), &base);
        assert!(split.continues());
        check_wrapper(&src, merged, split, error);
    }
}

#[test]
fn e0808_via_wrapper() {
    use crate::tests::{pkg, pkg_at};
    let a = flow_tests::FLOWS;
    let b = "use a.m.{g}\n\npub flow w(x: F32 at sample) -> F32 at sample { g~(x) }\n";
    let t = "use b.m.{w}\n\npub flow f(k: F32 at param) -> F32 at sample {
  let y = w~(k).down~(4096)
  y at sample
}\n";
    let merged = crate::tests::analyze(&pkg(&[("main", t), ("b.m", b), ("a.m", a)]));
    let a = Arc::new(pkg_at("a", 10, &[("m", a)], vec![std_package()]));
    let b = Arc::new(pkg_at("b", 20, &[("m", b)], vec![std_package(), a]));
    let split = analyze(&pkg_at("t", 0, &[("main", t)], vec![std_package(), b]));
    check_wrapper(t, merged, split, Some("down~(4096)"));
}
