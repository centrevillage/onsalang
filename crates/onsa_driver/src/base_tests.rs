//! W5-18: an analysis that continues the base of std is the fresh analysis of
//! the package (the diagnostics in their order, the defs, the exports and the
//! Core), on cases drawn with a fixed seed and on inputs made for the borders
//! of the stages; and a check continues the base, but where it falls back.

use std::path::{Path, PathBuf};
use std::time::Instant;

use super::*;

/// The cases drawn from `tests/spec`.
const DRAWN: usize = 40;
const SEED: u64 = 0x5eed_0518;

const MANIFEST: &str = "[package]\nname = \"p\"\nedition = \"2026\"\n";

/// A made input: its name, its files (path, text) and whether it continues.
type Made = (&'static str, &'static [(&'static str, &'static str)], bool);

/// Inputs made for the borders: a name, its files, and whether the check
/// continues the base (it falls back where it writes in std's tables).
const MADE: &[Made] = &[
    (
        "impl of a builtin type",
        &[(
            "m.onsa",
            "impl I32 {\n  pub fn twice(self) -> I32 {\n    self * 2\n  }\n}\n\npub fn f() -> I32 {\n  let x: I32 = 3\n  x.twice()\n}\n",
        )],
        false,
    ),
    (
        "impl of std's type through an alias",
        &[(
            "m.onsa",
            "use std.test.{Gen}\n\ntype G = Gen[I32]\n\nimpl G {\n  pub fn n(self) -> I32 {\n    1\n  }\n}\n",
        )],
        false,
    ),
    (
        "a flow",
        &[(
            "m.onsa",
            "pub flow gain(x: F32 at sample, g: F32 at param) -> F32 at sample {\n  let y = prev~(x)\n  (x + y) * g\n}\n",
        )],
        true,
    ),
    (
        "E0311 through std's generic type",
        &[(
            "m.onsa",
            "use std.test.{Gen}\n\npub struct S {\n  g: Gen[S],\n}\n\npub struct T {\n  t: Option[T],\n}\n\npub struct U {\n  u: U,\n}\n",
        )],
        true,
    ),
    (
        "E0310",
        &[
            ("a.onsa", "use b\n\npub fn f() -> I32 {\n  b.g()\n}\n"),
            ("b.onsa", "use a\n\npub fn g() -> I32 {\n  a.f()\n}\n"),
        ],
        true,
    ),
    (
        "E0320 and its uses",
        &[("m.onsa", "pub const small: I32 = 1\n\npub fn f() -> I32 {\n  small + I32.MAX\n}\n")],
        true,
    ),
    ("a target of the user", &[("m.onsa", "target fn t(x: F32) -> F32\n\npub fn f() -> F32 {\n  t(1.0)\n}\n")], true),
    (
        "R-360",
        &[(
            "m.onsa",
            "use std.core.Result.{map_err}\n\nuse std.core.Option.{nothing}\n\npub fn f() -> I32 {\n  1\n}\n",
        )],
        true,
    ),
    (
        "a candidate of a use through std",
        &[("m.onsa", "use std.math\n\nuse math.{sin}\n\npub fn f() -> I32 {\n  1\n}\n")],
        true,
    ),
    (
        "E0304 of a name of std.core",
        &[("m.onsa", "pub struct Show {\n  x: I32,\n}\n\npub fn panic() -> I32 {\n  1\n}\n")],
        true,
    ),
    (
        "a constant that reads std's",
        &[("m.onsa", "pub const TAU: F32 = F32.PI * 2.0\n\npub fn f() -> F32 {\n  TAU + F32.EPSILON\n}\n")],
        true,
    ),
    (
        "a constant that names std's associated one",
        &[(
            "m.onsa",
            "pub const MIN32: I32 = I32.MIN\n\npub const EDGES: (I16, U8) = (I16.MIN, U8.MAX)\n\npub fn f() -> I32 {\n  MIN32\n}\n",
        )],
        true,
    ),
    ("E0419 of a constant that negates std's", &[("m.onsa", "pub const NEG: I32 = -I32.MIN\n")], true),
    (
        "std's functions in a body",
        &[(
            "m.onsa",
            "use std.math.{sqrt}\n\npub fn f(x: F32) -> F32 {\n  let r: Result[F32, I32] = Ok(sqrt(x))\n  match r {\n    Ok(v) => v,\n    Err(_) => 0.0,\n  }\n}\n",
        )],
        true,
    ),
];

/// The package of `files` (one file is a single-file input), as a check
/// reads it, and its sources.
fn made(files: &[(&str, &str)]) -> (Package, SourceMap) {
    let mut input = PackageInput {
        files: files.iter().map(|(p, t)| SourceFile { path: (*p).into(), text: (*t).into() }).collect(),
        ..Default::default()
    };
    if files.len() > 1 {
        let text = MANIFEST.to_string();
        input.manifest = Some(ManifestSource { path: "onsa.toml".into(), text, form: ManifestForm::File });
    }
    let mut loaded = Loaded::from_input(input).expect("the input loads");
    let (name, modules) = (loaded.name.clone(), loaded.modules.clone());
    let pkg = user_package(&mut loaded.sources, std_parsed(), &name, &modules, false);
    (pkg, loaded.sources)
}

/// One module of the package `pkg`, parsed.
fn module(sources: &mut SourceMap, pkg: &str, path: &str, src: &str) -> Module {
    let file = sources.add(format!("{pkg}/{path}.onsa"), src);
    Module::new(vec![path.into()], file, src.into(), parse_file(file, src))
}

/// The Core of `a`, printed, or why there is none.
fn core_text(pkg: &Package, a: &onsa_sema::Analysis) -> String {
    match guard(|| onsa_core::lower(pkg, a)) {
        Ok(Ok(m)) => onsa_core::dump(&m),
        other => format!("{other:?}"),
    }
}

/// `pkg` analyzed fresh and continuing the base give the same; whether it
/// continued.
fn compare(what: &str, pkg: &Package) -> bool {
    let fresh = onsa_sema::analyze(pkg);
    let on = onsa_sema::analyze_on(pkg, &std_parsed().base);
    let shown = |a: &onsa_sema::Analysis| (format!("{:?}", a.diagnostics), format!("{:?}", a.path_diagnostics));
    assert_eq!(shown(&fresh), shown(&on), "{what}: the diagnostics");
    assert!(fresh.defs.read_all().map(|d| &d.name).eq(on.defs.read_all().map(|d| &d.name)), "{what}: the defs");
    assert_eq!(fresh.exports, on.exports, "{what}: the exports");
    let parsed = pkg.modules.iter().all(|m| m.parsed.diagnostics.is_empty());
    if parsed && fresh.diagnostics.is_empty() && fresh.path_diagnostics.is_empty() {
        assert_eq!(core_text(pkg, &fresh), core_text(pkg, &on), "{what}: the Core");
    }
    on.continues()
}

/// The std as it is without the bytes of the build: parsed here, as when
/// std has a diagnostic (the mark the build embeds then).
fn parsed_std() -> &'static Std {
    static STD: OnceLock<Std> = OnceLock::new();
    STD.get_or_init(|| Std::new(onsa_sema::Base::unusable_bytes().expect("the head writes").leak()))
}

/// `pkg` on the std read back and on the std parsed here give the same, the
/// analysis fresh in both, as a package that falls back is (W5-19): the
/// diagnostics, the defs, the exports and the Core.
fn compare_stds(what: &str, pkg: &Package) {
    let again = |m: &Module| Module::new(m.segments.clone(), m.file, m.text.clone(), parse_file(m.file, &m.text));
    let modules = pkg.modules.iter().map(again).collect();
    let parsed = Package::new(pkg.name.clone(), modules, vec![parsed_std().package.clone()]);
    let (a, b) = (onsa_sema::analyze(pkg), onsa_sema::analyze(&parsed));
    let shown = |a: &onsa_sema::Analysis| format!("{:?}", (&a.diagnostics, &a.path_diagnostics, &a.defs));
    assert_eq!(shown(&a), shown(&b), "{what}");
    assert_eq!(a.exports, b.exports, "{what}: the exports");
    if pkg.modules.iter().all(|m| m.parsed.diagnostics.is_empty()) && a.diagnostics.is_empty() {
        assert_eq!(core_text(pkg, &a), core_text(&parsed, &b), "{what}: the Core");
    }
}

/// Every `.onsa` under `dir`, sorted.
fn onsa_files(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).expect("the directory reads") {
            let p = e.expect("the entry reads").path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "onsa") {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

/// `n` of `all`, drawn with `seed` (xorshift), each once.
fn draw(all: Vec<PathBuf>, n: usize, mut seed: u64) -> Vec<PathBuf> {
    let mut left = all;
    let mut out = Vec::new();
    while out.len() < n && !left.is_empty() {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        out.push(left.swap_remove((seed % left.len() as u64) as usize));
    }
    out
}

/// The cases drawn from `tests/spec`, each as the package a check reads.
fn drawn() -> Vec<(String, Package)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let drawn = draw(onsa_files(&root.join("tests/spec")), DRAWN, SEED);
    assert_eq!(drawn.len(), DRAWN);
    let read = |p: &PathBuf| {
        let text = std::fs::read_to_string(p).expect("the case reads");
        let name = p.file_name().and_then(|n| n.to_str()).expect("a file name");
        (p.display().to_string(), made(&[(name, &text)]).0)
    };
    drawn.iter().map(read).collect()
}

#[test]
fn a_continued_analysis_is_the_fresh_one() {
    let started = Instant::now();
    // The cases nest deeper than the default stack of a test thread.
    onsa_diag::stack::run(|| {
        let mut continued = 0;
        for (what, pkg) in &drawn() {
            continued += usize::from(compare(what, pkg));
        }
        // Those that fall back are the few that write in std's tables.
        assert!(continued * 10 >= DRAWN * 9, "{continued} of {DRAWN} continued");
        for (what, files, continues) in MADE {
            let (pkg, _) = made(files);
            assert_eq!(compare(what, &pkg), *continues, "{what}: continues");
        }
        // std, a package on it, and the user's package on both.
        let mut sources = SourceMap::default();
        let std = std_package(&mut sources);
        let mid = module(
            &mut sources,
            "mid",
            "m",
            "use std.math.{sqrt}\n\npub fn half(x: F32) -> F32 {\n  sqrt(x) * 0.5\n}\n",
        );
        let mid = Arc::new(Package::new("mid", vec![mid], vec![std.clone()]));
        let user = module(&mut sources, "user", "u", "use mid.m.{half}\n\npub fn g(x: F32) -> F32 {\n  half(x)\n}\n");
        assert!(compare("three packages", &Package::new("user", vec![user], vec![std, mid])));
        // A package with no std is analyzed fresh.
        let alone = module(&mut sources, "alone", "a", "pub fn f() -> I32 {\n  1\n}\n");
        assert!(!compare("no std", &Package::new("alone", vec![alone], Vec::new())));
    });
    eprintln!("a_continued_analysis_is_the_fresh_one: {:?}", started.elapsed());
}

/// A check continues the base, which is there (std alone has no
/// diagnostic: else every check would be fresh, and slower with no sign).
#[test]
fn a_check_continues_the_base() {
    assert!(std_parsed().base.lock().unwrap_or_else(std::sync::PoisonError::into_inner).usable());
    let input = PackageInput::single_file("m.onsa", "pub fn f() -> I32 {\n  1\n}\n");
    let mut loaded = Loaded::from_input(input).expect("the input loads");
    assert!(analyze_loaded(&mut loaded).expect("no internal error").analysis.continues());
    let (_, files, _) = MADE[0];
    let input = PackageInput::single_file(files[0].0, files[0].1);
    let mut loaded = Loaded::from_input(input).expect("the input loads");
    let analyzed = analyze_loaded(&mut loaded).expect("no internal error");
    assert!(!analyzed.analysis.continues());
    let fresh = onsa_sema::analyze(&analyzed.pkg);
    assert_eq!(format!("{:?}", analyzed.analysis.diagnostics), format!("{:?}", fresh.diagnostics));
}

/// The bytes in the compiler are those the code and the std of this build
/// make (W5-19): the build ran on them, with nothing of its own.
#[test]
fn the_embedded_bytes_are_those_made_now() {
    let now = onsa_diag::stack::run(onsa_sema::std_bytes).expect("the base writes");
    assert!(EMBEDDED == now.as_slice(), "{} bytes embedded, {} made now", EMBEDDED.len(), now.len());
}

/// A check reads std back, with no tree, and no parse of it (a tree is what
/// [`onsa_sema::Base::decode`] alone leaves out). Its time is the phase.
#[test]
fn a_check_reads_std_back() {
    let std = std_parsed();
    assert!(!std.package.modules.is_empty() && std.package.modules.iter().all(|m| m.tree.is_none()));
    let (_, times) = onsa_diag::timing::record(|| Std::new(EMBEDDED));
    let entered = |phase| times.phases.iter().find(|p| p.0 == phase).map(|p| p.2);
    assert_eq!((entered(Phase::Base), entered(Phase::Syntax)), (Some(1), Some(0)), "{times:?}");
}

/// The mark of a build whose std has a diagnostic: std is made here, parsed,
/// and a check continues its base.
#[test]
fn with_the_mark_std_is_made_here() {
    let std = parsed_std();
    assert!(std.package.modules.iter().all(|m| m.tree.is_some()));
    let (pkg, _) = made(&[("m.onsa", "pub fn f() -> I32 {\n  1\n}\n")]);
    let on = Package::new("m", Vec::new(), vec![std.package.clone()]);
    assert!(onsa_sema::analyze_on(&on, &std.base).continues());
    compare_stds("no module", &on);
    compare_stds("one module", &pkg);
}

/// Bytes of another build, or that do not read, are the compiler's error:
/// no analysis of std here hides them.
#[test]
fn bytes_that_do_not_read_are_an_internal_error() {
    let mut other = EMBEDDED.to_vec();
    other[0] ^= 1;
    for bytes in [other.leak(), &EMBEDDED[..EMBEDDED.len() / 2], &[]] {
        let e = guard(|| Std::new(bytes)).err().expect("an internal error");
        assert!(e.message.contains("does not read"), "{e:?}");
    }
}

/// A package on the std read back is the one on std parsed, among them those
/// that fall back, which run every stage on what was read (W5-19).
#[test]
fn a_std_read_back_is_the_one_parsed() {
    let started = Instant::now();
    onsa_diag::stack::run(|| {
        for (what, pkg) in &drawn() {
            compare_stds(what, pkg);
        }
        for (what, files, continues) in MADE {
            let (pkg, _) = made(files);
            let on = onsa_sema::analyze_on(&pkg, &std_parsed().base);
            assert_eq!(on.continues(), *continues, "{what}: continues");
            compare_stds(what, &pkg);
        }
        assert!(MADE.iter().any(|m| !m.2), "no input falls back");
    });
    eprintln!("a_std_read_back_is_the_one_parsed: {:?}", started.elapsed());
}

/// The seed of the hash of sema's tables (W5-18 B1, `onsa_diag::hash`)
/// leaves the output: the diagnostics in their order, and the Core of a
/// package with none, on the drawn cases and the made inputs. The analyses
/// are fresh, so that each table is made under the seed (the base of the
/// process keeps the seed of the process).
#[test]
fn the_seed_of_the_tables_leaves_the_output() {
    let started = Instant::now();
    onsa_diag::stack::run(|| {
        let mut pkgs = drawn();
        pkgs.extend(MADE.iter().map(|(what, files, _)| (what.to_string(), made(files).0)));
        let mut cores = 0;
        for (what, pkg) in &pkgs {
            let parsed = pkg.modules.iter().all(|m| m.parsed.diagnostics.is_empty());
            let output = |k| {
                onsa_diag::hash::with_seed(k, || {
                    let a = onsa_sema::analyze(pkg);
                    let clean = parsed && a.diagnostics.is_empty() && a.path_diagnostics.is_empty();
                    let core = clean.then(|| core_text(pkg, &a));
                    (format!("{:?}", a.diagnostics), format!("{:?}", a.path_diagnostics), core)
                })
            };
            let first = output(0);
            for k in [0x9e37_79b9_7f4a_7c15, 12345] {
                assert_eq!(first, output(k), "{what}: seed {k}");
            }
            cores += usize::from(first.2.is_some());
        }
        // Not a pass with nothing compared.
        assert_eq!(pkgs.len(), DRAWN + MADE.len());
        assert!(cores > 0, "no Core compared");
    });
    eprintln!("the_seed_of_the_tables_leaves_the_output: {:?}", started.elapsed());
}

/// The codes a check of the single file `src` reports.
fn reported(src: &str) -> Vec<onsa_diag::Code> {
    let mut loaded = Loaded::from_input(PackageInput::single_file("m.onsa", src)).expect("the input loads");
    check_loaded(&mut loaded).expect("no internal error").diagnostics.iter().map(|d| d.code).collect()
}

/// A user's `impl` of `Option` with a member of the name of a variant
/// (W5-03 U4): the E0307 of the orphan rule alone (§6.3), the E0304 with the
/// variant (S-737) and the E0320 of the name in its unit (§18.1, S-748). The
/// parser reports the E0320 too, so a case cannot mark it.
#[test]
fn a_member_of_the_name_of_a_variant_of_std_is_in_the_unit_of_the_e0307() {
    assert_eq!(reported("impl[T] Option[T] {\n  pub const None: U8 = 1\n}\n"), vec![onsa_diag::Code::E0307]);
}

/// A user's member of the name of one of std (S-748) comes after it whatever
/// the name of its file (`a.onsa` sorts before `core/num.onsa`): the E0304 is
/// of the user's member, in the unit of its E0307, and std has no diagnostic,
/// though its own member is no name to its bodies either (§18.1).
#[test]
fn a_member_of_the_name_of_one_of_std_leaves_std_with_no_diagnostic() {
    let src = "impl F32 {\n  pub const PI: F32 = 3.0\n  pub fn to_bits(self) -> U32 { 1 }\n}\n";
    assert_eq!(reported(src), vec![onsa_diag::Code::E0307]);
    let (pkg, _) = made(&[("a.onsa", src), ("b.onsa", src), ("main.onsa", "use a\n\nuse b\n")]);
    let a = onsa_sema::analyze(&pkg);
    assert!(a.diagnostics.iter().all(|d| pkg.modules.iter().any(|m| m.file == d.span.file)), "{:?}", a.diagnostics);
}

/// The modules of std whose AST a check of the single file `src` reads back,
/// and those whose chunk of the tables of the bodies it reads back (W9-10):
/// on a std read back for the test alone, whose chunks no other check has read.
/// The check reports `fixed` E0320s, each with its candidate, and nothing else.
fn read_back_by(src: &str, fixed: usize, bind_soft: bool, flows: &[&str]) -> (Vec<String>, Vec<String>) {
    let std = Std::new(EMBEDDED);
    let mut loaded = Loaded::from_input(PackageInput::single_file("m.onsa", src)).expect("the input loads");
    let analyzed = analyze_loaded_on(&mut loaded, &std, false).expect("no internal error");
    let lower = |a: &Analyzed| lower_for_check(a, if bind_soft { Purpose::Test } else { Purpose::Check });
    let checked = check_analyzed_with(&loaded, &analyzed, lower).expect("no internal error");
    let ds = checked.diagnostics();
    let with_fix = |d: &onsa_diag::Diagnostic| d.code == onsa_diag::Code::E0320 && !d.fixes.is_empty();
    assert!(ds.len() == fixed && ds.iter().all(with_fix), "{ds:?}");
    let asts = std.package.modules.iter().filter(|m| m.parsed.read_back()).map(|m| m.path()).collect();
    let base = std.base.lock().expect("the base");
    let mut read = base.flow_defs_read_back();
    read.sort();
    assert_eq!(read, flows, "{src}");
    (asts, base.tables_read_back())
}

/// A check reads back the AST and the tables of the modules of std it
/// reads, not all of std: a reader that walks the whole of std makes these
/// fail.
#[test]
fn a_check_reads_back_the_ast_of_the_modules_it_reads() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let seq = std::fs::read_to_string(root.join("tests/spec/values/seq_get_values.onsa")).expect("the case reads");
    // `sum` has a body in std.math, `sqrt` and `sin` none. It reads the
    // constant `T.ZERO`, whose initializer is in std.core.num.
    let math = "use std.math.{sin, sqrt, sum}\n\npub fn f(x: F32) -> F32 {\n  sum([sqrt(x), sin(x)])\n}\n";
    // The candidates of an E0320 look at the names the package's bodies bind.
    let rename = std::fs::read_to_string(root.join("tests/spec/fixes/e0320_rename.onsa")).expect("the case reads");
    let interpreted = format!("{math}\nconst C: F32 = f(1.0)\n");
    let read = onsa_diag::stack::run(|| {
        [
            read_back_by("", 0, false, &[]),
            read_back_by(&seq, 0, false, &[]),
            read_back_by(math, 0, false, &[]),
            read_back_by(&rename, 7, false, &[]),
            read_back_by(&interpreted, 0, true, &[]),
            read_back_by(&interpreted.replace("sin(x)", "sqrt(x)"), 0, true, &[]),
        ]
    });
    let none = Vec::<String>::new();
    assert_eq!(read[0], (none.clone(), none.clone()), "an empty input");
    assert_eq!(read[1].0, ["core.seq"], "seq_get_values");
    assert_eq!(read[2].0, ["core.num", "math"], "a function of std.math, and not std.math.soft");
    assert_eq!(read[1].1, ["core.seq"], "the tables of seq_get_values");
    assert_eq!(read[2].1, ["core.num", "math"], "the tables of a function of std.math, and not of std.math.soft");
    assert!(read[4].0.iter().any(|m| m == "math.soft"));
    assert!(read[4].1.iter().any(|m| m == "math.soft"));
    assert_eq!(read[5], read[2], "exact math needs no soft binding");
    assert_eq!(read[3], (none.clone(), none.clone()), "the candidates of e0320_rename");
}

#[test]
fn dsp_flows_stay_out_of_the_prelude() {
    let local = "flow iir_up2(x: F32 at sample) -> F32 at sample { x }
pub flow f(x: F32 at sample) -> F32 at sample { iir_up2~(x) }";
    let db = "use std.dsp.{db_to_amp}\n\npub rt fn f(x: F32) -> F32 { db_to_amp(x) }";
    onsa_diag::stack::run(|| {
        assert_eq!(read_back_by(local, 0, false, &[]), (vec![], vec![]));
        let (asts, tables) = read_back_by(db, 0, false, &[]);
        assert_eq!(asts, ["dsp"]);
        assert_eq!(tables, ["dsp"]);
        read_back_by(flow_tests::TWICE, 0, false, &[]);
        let iir = "use std.dsp.{iir_down2, iir_up2}
pub flow f(x: F32 at sample) -> F32 at sample { iir_down2~(iir_up2~(x)) }";
        read_back_by(iir, 0, false, &["iir_down2", "iir_up2"]);
        let cut = "use std.dsp.{cut_down16}
pub flow f(x: F32 at sample) -> F32 at sample { cut_down16~(x) at sample }";
        read_back_by(cut, 0, false, &["cut_down16", "cut_last16"]);
    });
}

/// As a dependency std only contributes the bodies a caller needs. Lower it
/// as the package itself to exercise the latency roots (§11.6, §11.9).
#[test]
fn std_iir_latency_roots_and_coefficients() {
    onsa_diag::stack::run(|| {
        let pkg = &parsed_std().package;
        let a = onsa_sema::analyze(pkg);
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        // Str.default returns a Shared type (E0200). Keep the independent
        // roots just as the driver does for constant evaluation.
        let mut saved = Vec::new();
        let mut m = onsa_core::lower::lower_selected(pkg, &a, &Default::default(), None, Some(&mut saved)).unwrap();
        let shared = onsa_diag::unsupported::Feature::SharedTypes;
        let str_file = pkg.modules.iter().find(|m| m.path() == "core.str").unwrap().file;
        assert!(saved.iter().all(|d| d.feature == Some(shared) && d.span.file == str_file), "{saved:?}");
        let cycles = m.graph.const_cycles(&m, &a, pkg);
        let (_, mut diagnostics, limits, _) = onsa_interp::consts::evaluate(&mut m, cycles);
        onsa_core::params::check(&mut m, &a.defs, &a.knobs, &mut diagnostics);
        assert!(diagnostics.is_empty() && limits.is_empty(), "{diagnostics:?} {limits:?}");

        let dsp = a.modules.mods.iter().find(|info| info.path == "dsp").unwrap();
        for name in ["iir_up2", "iir_down2"] {
            let flow = m.flows.iter().find(|f| f.fns.flow.flow == dsp.items[name]).unwrap();
            let samples = flow.latency.unwrap().samples.unwrap();
            let id = m.const_ids[&samples];
            assert!(matches!(m.const_(id).kind, onsa_core::ConstKind::Latency));
            assert_eq!(m.const_u32(id), Some(Ok(1)), "{name}");
        }
        // S-1433 fixes the F32 bits of the four decimal literals.
        for (i, bits) in [0x3dcc449c, 0x3eacda49, 0x3f1b83f3, 0x3f5d84b6].into_iter().enumerate() {
            let id = m.const_ids[&dsp.items[&format!("IIR_A{i}")]];
            let onsa_core::Lit::F32(v) = onsa_core::params::attr_literal(&m, id) else { panic!() };
            assert_eq!(v.to_bits(), bits, "IIR_A{i}");
        }
    });
}

#[path = "../../onsa_sema/src/base_tests/flow_tests.rs"]
mod flow_tests;

#[test]
fn flows_of_std_lower_as_in_a_fresh_analysis() {
    use onsa_sema::{Base, std_modules};
    onsa_diag::stack::run(|| {
        let mut sources = SourceMap::default();
        let mut modules: Vec<_> = std_modules()
            .iter()
            .map(|m| {
                let id = sources.add(m.file, m.text);
                Module::new(
                    m.segments.iter().map(|s| s.to_string()).collect(),
                    id,
                    m.text.into(),
                    parse_file(id, m.text),
                )
            })
            .collect();
        modules.push(module(&mut sources, "std", "trial", flow_tests::FLOWS));
        let package = Arc::new(Package::std(modules));
        let base = Base::new(package.clone());
        assert!(base.usable(), "{:?}", onsa_sema::analyze(&package).diagnostics);
        let std = Std { files: onsa_sema::std_files(), package, base: Mutex::new(base) };
        for &(src, error) in flow_tests::CASES {
            let pkg = Package::new("p", vec![module(&mut sources, "p", "main", src)], vec![std.package.clone()]);
            assert!(pkg.modules[0].parsed.diagnostics.is_empty(), "{src}");
            let run = |base| {
                let (a, carried, failed) = rounds::analyze(&pkg, base, &Default::default()).unwrap();
                assert!(
                    carried.is_empty() && failed.is_none() && a.needs.is_empty(),
                    "{src} {carried:?} {failed:?} {:?} {:?}",
                    a.needs,
                    a.diagnostics
                );
                a
            };
            // A different std forces a fresh analysis in each constant round.
            let fresh = run(std_parsed());
            let on = run(&std);
            assert!(!fresh.continues());
            assert_eq!(on.continues(), error != Some(onsa_diag::Code::E0307));
            assert_eq!(fresh.diagnostics, on.diagnostics, "{src}");
            assert_eq!(fresh.path_diagnostics, on.path_diagnostics, "{src}");
            assert_eq!(fresh.exports, on.exports, "{src}");
            assert!(fresh.defs.read_all().map(|d| &d.name).eq(on.defs.read_all().map(|d| &d.name)), "{src}");
            assert!(on.diagnostics.iter().map(|d| d.code).eq(error), "{src}: {:?}", on.diagnostics);
            if error.is_none() {
                assert!(on.path_diagnostics.is_empty());
                let dump = |a| onsa_core::dump(&onsa_core::lower(&pkg, a).expect("lowers"));
                assert_eq!(dump(&fresh), dump(&on), "{src}");
            }
        }
    });
}
