//! A drawn few of the sweeps of W8-04 U1/b and U1b (R-554, `rules/leader.md` 4.9): a borrowing binding of
//! a `match` that is an alias in Core (its form), a write of the place it names or of another (`w.k`), a use
//! of the binding, and the flow they are in: straight, a loop, an arm, a way out (`break`, `return`), and the
//! arms of an inner general `match` (an arm writes and a later one, its guard or its body, uses). What is
//! checked is no reading of the spec but the promise of the stages: a program the check accepts lowers to
//! a Core the verifier accepts (V-21 reads the flow as the language does, §7, E0704). The check rejects
//! some (E0704, E0702): they are dropped before the lowering. 60 functions of a fixed seed, in one file.

use crate::test_support;

use onsa_driver::PackageInput;
use test_support::sweep::{Rng, check_input, lower_input};

const HEAD: &str = "\
pub struct C { c: U32 }
impl C { pub fn inc(inout self) { self.c = self.c + 1 } }
pub struct H { b: Buf[F32], m: U32, n: U32, xs: [U32; 2], cn: C }
impl H { pub fn bump(inout self) { self.n = self.n + 1 } }
pub struct W { h: H, g: H, k: U32, o: Option[H], t: (H, H), hs: [H; 2] }
pub fn len_of(b: Buf[F32]) -> U32 { b.len() }
pub fn use_h(h: H) -> U32 { h.n }
pub fn io(inout n: U32) { n = n + 1 }
pub fn mkh(n: U32) -> H uses {Alloc} { H { b: Buf.zeroed(n), m: 7, n: 1, xs: [0, 0], cn: C { c: 0 } } }
pub fn mk() -> W uses {Alloc} { W { h: mkh(3), g: mkh(4), k: 2, o: Some(mkh(5)), t: (mkh(6), mkh(7)), hs: [mkh(8), mkh(9)] } }
";

/// The binding `hh` of a `match`: its head, its end, and the place it names.
const FORMS: &[(&str, &str, &str)] = &[
    ("match w {\n W { h: hh, g: _, k: _, o: _, t: _, hs: _ } => {", "},\n }", "w.h"),
    ("match w.h {\n hh => {", "},\n }", "w.h"),
    ("match w {\n W { h: h0, g: _, k: _, o: _, t: _, hs: _ } => {\n let hh = h0", "},\n }", "w.h"),
    ("match w.t {\n (hh, _) => {", "},\n }", "w.t.0"),
    ("match w.hs[0] {\n hh => {", "},\n }", "w.hs[0]"),
];

/// The writes, of the place `{p}` names or of another.
const WRITES: &[&str] =
    &["{p}.n = 5", "{p}.xs[1] = 1", "io(inout {p}.n)", "{p}.bump!()", "{p} = mkh(2)", "w.k = 5", "w = mk()"];

const USES: &[&str] = &["len_of(hh.b)", "hh.n", "hh.xs[0]", "use_h(hh)", "hh.cn.c"];

/// The flows of a write `{w}` and a use `{u}`: of the arms of an inner general `match` (R-554's class B),
/// then the others (class A and the loops).
const ARMS: &[&str] = &[
    "match k {\n 0 => {\n{w}\n},\n _ => {\nr = r + {u}\n},\n}",
    "match k {\n 0 if c => {\n{w}\n},\n _ => {\nr = r + {u}\n},\n}",
    "match k {\n 0 => {\n{w}\n},\n _ if {u} > 0 => {\nr = r + 1\n},\n _ => {},\n}",
    "match k {\n 0 => {\n{w}\nreturn r\n},\n _ => {\nr = r + {u}\n},\n}",
    "match k {\n 0 => {\n{w}\n},\n _ => {},\n}\nr = r + {u}",
    "for _ in 0 ..< n {\nmatch k {\n 0 => {\n{w}\n},\n _ => {\nr = r + {u}\n},\n}\n}",
    "match (k, c) {\n (0, true) => {\n{w}\n},\n (_, _) => {\nr = r + {u}\n},\n}",
    "match c {\n true => {\nmatch k {\n 0 => {\n{w}\n},\n _ => {\nr = r + {u}\n},\n}\n},\n false => {\nr = r + {u}\n},\n}",
];

const OTHERS: &[&str] = &[
    "{w}\nr = r + {u}",
    "r = r + {u}\n{w}",
    "for _ in 0 ..< n {\nr = r + {u}\n{w}\n}",
    "for _ in 0 ..< n {\n{w}\n}\nr = r + {u}",
    "if c {\nr = r + {u}\n} else {\n{w}\n}",
    "for _ in 0 ..< n {\nr = r + {u}\n{w}\nbreak\n}",
    "for _ in 0 ..< n {\nr = r + {u}\nif c {\n{w}\nbreak\n}\n}",
    "for _ in 0 ..< n {\nr = r + {u}\nif c {\n{w}\nreturn r\n}\n}",
    "for _ in 0 ..< n {\nfor _ in 0 ..< n {\nr = r + {u}\n}\n{w}\n}",
    "var i: U32 = 0\nwhile i < n {\nr = r + {u}\n{w}\ni = i + 1\n}",
    "if c {\n{w}\nreturn r\n}\nr = r + {u}",
    "while true {\nif c {\nbreak\n}\n{w}\nreturn r\n}\nr = r + {u}",
];

/// Function `i`, of a draw: arms when `arms`.
fn function(i: usize, rng: &mut Rng, arms: bool) -> String {
    let (head, end, p) = FORMS[rng.below(FORMS.len())];
    let w = WRITES[rng.below(WRITES.len())].replace("{p}", p);
    let flows = if arms { ARMS } else { OTHERS };
    let body = flows[rng.below(flows.len())].replace("{w}", &w).replace("{u}", USES[rng.below(USES.len())]);
    let alloc = if w.contains("mk") { " uses {Alloc}" } else { "" };
    format!(
        "pub fn t{i}(inout w: W, c: Bool, n: U32, k: U32) -> U32{alloc} {{\n var r: U32 = 0\n {head}\n{body}\n {end}\n r\n}}\n"
    )
}

/// The file of `fns`, and the line each begins on.
fn file(fns: &[String]) -> (String, Vec<u64>) {
    let (mut text, mut starts) = (HEAD.to_string(), Vec::new());
    for f in fns {
        starts.push(text.lines().count() as u64 + 1);
        text.push_str(f);
    }
    (text, starts)
}

#[test]
fn a_borrowing_binding_the_check_accepts_lowers_to_a_core_verified() {
    let mut rng = Rng::new(0x0554_01b0);
    let fns: Vec<String> = (0..60).map(|i| function(i, &mut rng, i % 2 == 0)).collect();
    let (text, starts) = file(&fns);
    let checked = check_input(&PackageInput::single_file("main.onsa", text));
    assert!(checked.code == 0 || checked.code == 1, "{}", checked.stderr);
    // The functions with no diagnostic: the line of each is in none.
    let ends: Vec<u64> = starts.iter().skip(1).copied().chain([u64::MAX]).collect();
    let kept: Vec<String> = (0..fns.len())
        .filter(|&i| !checked.diags.iter().any(|d| (starts[i]..ends[i]).contains(&d.line)))
        .map(|i| fns[i].clone())
        .collect();
    assert!((20..60).contains(&kept.len()), "{} of 60 kept: {:?}", kept.len(), checked.diags);
    let (text, _) = file(&kept);
    let lowered = lower_input(&PackageInput::single_file("main.onsa", text.clone()));
    assert!(lowered.is_ok(), "{}\n{text}", lowered.unwrap_err());
}
