//! Unit tests of the packages (`flatten`, their roles), and the helpers
//! the unit tests of the crate share: a package of sources parsed in
//! memory, its analysis, its codes and its declarations by name.

use std::sync::{Arc, LazyLock, Mutex};

use onsa_diag::{Code, FileId};

use crate::ty::Ty;
use crate::{Analysis, Base, Module, Package, analyze_on};

pub(crate) fn pkg(files: &[(&str, &str)]) -> Package {
    let modules = files
        .iter()
        .enumerate()
        .map(|(i, (path, text))| {
            Module::new(
                path.split('.').map(str::to_string).collect(),
                FileId(i as u32),
                text.to_string(),
                onsa_syntax::parse(FileId(i as u32), text),
            )
        })
        .collect();
    Package::new("t", modules, vec![std_package()])
}

/// A package of the modules `files`, their files numbered from `first`.
pub(crate) fn pkg_at(name: &str, first: u32, files: &[(&str, &str)], deps: Vec<Arc<Package>>) -> Package {
    let p = pkg(files);
    let file = |k: usize| FileId(first + k as u32);
    let parsed = |(k, m): (usize, Module)| {
        Module::new(m.segments, file(k), m.text.clone(), onsa_syntax::parse(file(k), &m.text))
    };
    Package::new(name, p.modules.into_iter().enumerate().map(parsed).collect(), deps)
}

/// The embedded standard library (D-07, R-80 (4)), so that the spec examples
/// (`use std.math.{exp, cos}`) check here as they do in the driver.
pub(crate) fn std_package() -> Arc<Package> {
    static STD: LazyLock<Arc<Package>> = LazyLock::new(parsed_std);
    STD.clone()
}

fn parsed_std() -> Arc<Package> {
    let modules = crate::std_modules()
        .iter()
        .enumerate()
        .map(|(i, m)| {
            let id = FileId(100 + i as u32);
            Module::new(
                m.segments.iter().map(|s| s.to_string()).collect(),
                id,
                m.text.to_string(),
                onsa_syntax::parse(id, m.text),
            )
        })
        .collect();
    Arc::new(Package::std(modules))
}

/// The one analysis of std the tests continue, which only a test of more than
/// that makes again.
static BASE: LazyLock<Mutex<Base>> = LazyLock::new(|| Mutex::new(Base::new(std_package())));

/// The analysis of `p`, on [`BASE`] when it depends on the std of the tests.
pub(crate) fn analyze(p: &Package) -> Analysis {
    analyze_on(p, &BASE)
}

/// The analysis of the module `src`, which parses with no diagnostic: a test
/// of a source the parser reports on says what it reports ([`check_after`],
/// R-574).
pub(crate) fn check(src: &str) -> Analysis {
    check_after(&[], src)
}

/// [`check`] of a source the parser (and the checks on its tree) reports the
/// codes `syntax` of, sorted: the analysis of what it read (§18.1).
pub(crate) fn check_after(syntax: &[Code], src: &str) -> Analysis {
    analyze(&Package::new("t", vec![module_after(syntax, src)], vec![std_package()]))
}

/// The module `main` of `src`, the file 0, which parses with no diagnostic:
/// of a test that reads its tree or makes its own package.
pub(crate) fn module(src: &str) -> Module {
    module_after(&[], src)
}

/// [`module`] of a source the parser reports the codes `syntax` of, sorted:
/// the one place a test of the crate compares them (R-574).
fn module_after(syntax: &[Code], src: &str) -> Module {
    let m = Module::new(vec!["main".into()], FileId(0), src.into(), onsa_syntax::parse(FileId(0), src));
    let mut parsed: Vec<Code> = m.parsed.diagnostics.iter().map(|d| d.code).collect();
    parsed.sort();
    assert_eq!(parsed, syntax, "the diagnostics of the parser of:\n{src}");
    m
}

/// The helper stops on a code of the parser the test does not say
/// ([`check`] of a source with one), and on one it says the parser
/// does not report.
#[test]
#[should_panic(expected = "the diagnostics of the parser of:")]
fn the_helper_stops_on_a_code_of_the_parser_not_said() {
    check("pub fn f(x: I32) -> I64 {\n  x as I64 as I64\n}\n");
}

#[test]
#[should_panic(expected = "the diagnostics of the parser of:")]
fn the_helper_stops_on_a_code_said_the_parser_does_not_report() {
    check_after(&[Code::E0011], "pub fn f(x: I32) -> I64 {\n  x as I64\n}\n");
}

pub(crate) fn codes(a: &Analysis) -> Vec<Code> {
    let mut v: Vec<Code> = a.diagnostics.iter().map(|d| d.code).collect();
    v.sort();
    v
}

/// The codes of [`check`] of `src`, sorted.
pub(crate) fn codes_of(src: &str) -> Vec<Code> {
    codes(&check(src))
}

pub(crate) fn named(a: &Analysis, name: &str) -> crate::TyId {
    let d = a.defs.iter().rposition(|d| d.name == name && d.owner.is_none()).unwrap_or_else(|| panic!("no def {name}"));
    a.types.find(&Ty::Named(crate::DefId(d as u32), Vec::new())).unwrap_or_else(|| panic!("{name} not interned"))
}

pub(crate) fn def(a: &Analysis, name: &str) -> crate::DefId {
    crate::DefId(a.defs.iter().rposition(|d| d.name == name && d.owner.is_none()).unwrap() as u32)
}

/// R-88 (1): `flatten` lists the dependencies first, depth-first, the package
/// last, and a package that several packages depend on (the same value) once,
/// where it is first reached.
#[test]
fn flatten_lists_a_shared_package_once() {
    use std::sync::Arc;
    let leaf = |name: &str| Arc::new(Package::new(name, Vec::new(), Vec::new()));
    let s = leaf("s");
    let x = leaf("x");
    let a = Arc::new(Package::new("a", Vec::new(), vec![s.clone(), x.clone()]));
    let b = Arc::new(Package::new("b", Vec::new(), vec![x.clone(), s.clone()]));
    let root = Package::new("t", Vec::new(), vec![a, s.clone(), b]);
    let names: Vec<&str> = crate::flatten(&root).iter().map(|p| p.name.as_str()).collect();
    assert_eq!(names, ["s", "x", "a", "b", "t"]);
}

/// R-88 (1): packages are the same when they are the same value, not when
/// their names are: two values named alike are two packages.
#[test]
fn flatten_tells_packages_apart_by_value_not_by_name() {
    use std::sync::Arc;
    let one = Arc::new(Package::new("s", Vec::new(), Vec::new()));
    let other = Arc::new(Package::new("s", Vec::new(), Vec::new()));
    let root = Package::new("t", Vec::new(), vec![one.clone(), other, one]);
    let flat = crate::flatten(&root);
    assert_eq!(flat.len(), 3);
    assert!(!std::ptr::eq(flat[0], flat[1]));
}

/// The role, not the name, marks the embedded std (R-88 (1)): a package
/// named `std` that depends on it is an ordinary one.
#[test]
fn the_role_marks_std() {
    let std = std::sync::Arc::new(Package::std(Vec::new()));
    let a = crate::analyze(&Package::new(crate::STD_PACKAGE, Vec::new(), vec![std]));
    assert_eq!(a.modules.names, [crate::STD_PACKAGE, crate::STD_PACKAGE]);
    assert!(a.modules.is_std(a.modules.roots[0]));
    assert!(!a.modules.is_std(a.modules.roots[1]));
}
