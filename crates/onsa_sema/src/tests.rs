//! Unit tests of the packages (`flatten`, their roles), and the helpers
//! the unit tests of the crate share: a package of sources parsed in
//! memory, its analysis, its codes and its declarations by name.

use std::sync::{Arc, LazyLock, Mutex};

use onsa_diag::{Code, FileId};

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
    static STD: LazyLock<Arc<Package>> = LazyLock::new(|| Arc::new(Package::std(parsed_modules(crate::std_modules()))));
    STD.clone()
}

pub(crate) fn parsed_modules(table: &[crate::StdModule]) -> Vec<Module> {
    table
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
        .collect()
}

/// The one analysis of std the tests continue, which only a test of more than
/// that makes again.
static BASE: LazyLock<Mutex<Base>> =
    LazyLock::new(|| crate::flow::Specialization::All.with(|| Mutex::new(Base::new(std_package()))));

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

pub(crate) fn own_def(a: &Analysis, name: &str) -> crate::DefId {
    let i = a
        .defs
        .read_all()
        .position(|d| a.modules.is_own(d.module) && d.owner.is_none() && d.name == name)
        .unwrap_or_else(|| panic!("no def {name}"));
    crate::DefId(i as u32)
}

pub(crate) fn own_plans(a: &Analysis) -> impl Iterator<Item = (crate::FlowId, &crate::FlowInfo)> {
    a.new_defs()
        .filter(|&d| a.modules.is_own(a.def(d).module))
        .filter_map(|d| Some((crate::FlowId::decl(d), a.flows.plans.get(&d)?)))
}

pub(crate) fn def(a: &Analysis, name: &str) -> crate::DefId {
    crate::DefId(a.defs.read_all().rposition(|d| d.name == name && d.owner.is_none()).unwrap() as u32)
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

#[test]
fn const_needs_name_the_reader_and_the_kind_of_edge() {
    use crate::Through::*;
    let a = check(
        "const M: U32 = 2 + 2\n\
        struct Ring[const N: U32] { xs: [F32; N] }\n\
        fn sig(xs: [F32; M]) -> F32 { xs[0] }\n\
        fn body() -> [F32; 4] { [0.0; M] }\n\
        fn arg(r: Ring[M]) -> F32 { r.xs[0] }\n\
        const K: [F32; M] = [0.0; 4]\n",
    );
    assert!(codes(&a).is_empty());
    assert_eq!(a.needs.len(), 4);
    for (name, through) in [("sig", Use), ("body", Use), ("arg", Use), ("K", Declaration)] {
        let n = a.needs.iter().find(|n| n.by == def(&a, name)).unwrap();
        assert_eq!(n.through, through);
        assert_eq!(n.key.def, def(&a, "M"));
        assert!(n.key.args.is_empty());
    }
}

#[test]
fn const_inputs_supply_both_lengths_or_hold_both_reads() {
    use crate::{ConstInputs, Given, analyze_on_with};
    let p = pkg(&[(
        "main",
        "const M: U32 = 2 + 2\n\
        fn sig() -> [F32; M] { [0.0; 4] }\n\
        fn body() -> [F32; 4] { [0.0; M] }\n",
    )]);
    let first = analyze(&p);
    assert_eq!(first.needs.len(), 2);
    for given in [Given::U32(4), Given::Failed] {
        let mut inputs = ConstInputs::default();
        inputs.values.insert(first.needs[0].key.clone(), given);
        let a = analyze_on_with(&p, &BASE, &inputs);
        assert!(a.needs.is_empty());
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        if let Given::U32(_) = given {
            let sig = a.def(def(&a, "sig")).as_fn().unwrap();
            let body = def(&a, "body");
            let f = a.def(body).as_fn().unwrap();
            assert_eq!(sig.ret, f.ret);
            assert_eq!(a.bodies.get(&body).unwrap().expr_types[&f.body.unwrap()], f.ret);
        }
    }
}

fn held_keys(a: &Analysis, held: &crate::Held, id: crate::DefId) -> std::collections::BTreeSet<usize> {
    let mut seen = std::collections::BTreeSet::new();
    let mut todo = vec![id];
    while let Some(d) = todo.pop() {
        if seen.insert(d) {
            assert!(held.waiting.contains(&d));
            todo.extend(held.via.get(&d).into_iter().flatten());
        }
    }
    a.needs.iter().enumerate().filter_map(|(i, n)| seen.contains(&n.by).then_some(i)).collect()
}

#[test]
fn held_carries_needs_of_declarations_and_bodies_and_keeps_own_reads_on_error() {
    let a = check(
        "const MAX_DELAY: U32 = 2 + 2\n\
        struct Echo { buf: [F32; MAX_DELAY] }\n\
        fn total(e: Echo) -> F32 { e.buf[0] }\n\
        const M: U32 = 2 + 2\n\
        fn f() -> U32 {\n  let _ = [0.0; M]\n  0\n}\n\
        pub fn g() -> U32 { f() }\n\
        fn both(e: Echo) -> U32 { g() }\n\
        fn bad(e: Echo) -> U32 { true }\n\
        fn mixed(x: [F32; M]) -> U32 { true }\n",
    );
    let held = a.held();
    assert_eq!(a.needs.len(), 3);
    for (name, key) in [("Echo", "MAX_DELAY"), ("total", "MAX_DELAY"), ("f", "M"), ("g", "M"), ("mixed", "M")] {
        let id = def(&a, name);
        assert!(held.defs.contains(&id), "{name}");
        let keys = &held_keys(&a, &held, id);
        assert_eq!(keys.len(), 1);
        let n = &a.needs[*keys.first().unwrap()];
        assert_eq!(n.key.def, def(&a, key));
        assert_eq!(n.through == crate::Through::Declaration, key == "MAX_DELAY");
    }
    assert_eq!(held_keys(&a, &held, def(&a, "both")).len(), 2);
    for name in ["bad", "mixed"] {
        let bad = def(&a, name);
        assert!(a.failures.failed(bad) && held.defs.contains(&bad));
    }
    assert!(!held.waiting.contains(&def(&a, "bad")));
}

/// R-611 (§4.4, §6.6, §18.1): the path through a type alias survives
/// expansion, even where the type of the expression is just U32.
#[test]
fn held_keeps_both_alias_reads_of_a_body() {
    let a = check(
        "struct W[T] {}\n\
        impl[T] W[T] { fn get() -> U32 { 2 } }\n\
        const X: U32 = 1 + 1\n\
        const Y: U32 = 2 + 1\n\
        type A = W[[U32; X]]\n\
        type B = W[[U32; Y]]\n\
        const Z: U32 = A.get() + B.get()\n",
    );
    assert!(a.diagnostics.is_empty());
    let held = a.held();
    let z = def(&a, "Z");
    assert_eq!(held.via[&z], [def(&a, "A"), def(&a, "B")].into());
    assert_eq!(a.needs.len(), 2);
    assert_eq!(held_keys(&a, &held, z), [0, 1].into());
}

#[test]
fn held_traces_a_cycle_through_a_struct_literal_of_an_alias() {
    let a = check(
        "struct W[T] { x: U32 }\n\
        type C = W[[U32; X]]\n\
        fn c() -> U32 { C { x: 2 }.x }\n\
        const X: U32 = c()\n",
    );
    let held = a.held();
    let x = def(&a, "X");
    assert_eq!(a.needs.len(), 1);
    assert_eq!(a.needs[0].key.def, x);
    for (reader, via) in [("X", "c"), ("c", "C")] {
        let id = def(&a, reader);
        assert_eq!(held.via[&id], [def(&a, via)].into());
        assert_eq!(held_keys(&a, &held, id), [0].into());
    }
}

#[test]
fn held_alias_error_stops_a_pattern_without_inventing_a_wait() {
    let a = check(
        "struct W[T] {}\n\
        impl[T] W[T] { const B: U32 = 2 }\n\
        type C = W[Nope]\n\
        fn c(x: U32) -> Bool { match x { C.B => true, _ => false } }\n",
    );
    assert_eq!(codes(&a), [Code::E0302]);
    let held = a.held();
    let c = def(&a, "c");
    assert!(held.defs.contains(&c));
    assert!(!held.waiting.contains(&c));
    assert!(!held.via.contains_key(&c));
}

#[test]
fn std_base_has_no_const_needs() {
    let (_, base) = crate::fresh_std(&crate::std_files());
    assert!(base.analysis.unwrap().needs.is_empty());
}

#[test]
fn const_needs_key_the_closed_arguments_of_an_impl() {
    use crate::TyKey;
    use crate::ty::FloatKind;
    let a = check(
        "struct Rg[T, const N: U32] { a: [T; N] }\n\
         impl[T, const N: U32] Rg[T, N] {\n  const CAP: U32 = N + 1\n}\n\
         type R4 = Rg[[F32; 2], 4]\n\
         type Four = [F32; R4.CAP]\n",
    );
    assert!(codes(&a).is_empty());
    assert_eq!(a.needs.len(), 1);
    let n = &a.needs[0];
    assert_eq!(n.by, def(&a, "Four"));
    assert_eq!(n.through, crate::Through::Declaration);
    assert_eq!(n.key.args, [TyKey::Array(Box::new(TyKey::Float(FloatKind::F32)), 2), TyKey::ConstVal(4)]);
}

#[test]
fn attribute_slots_across_rounds() {
    let src = include_str!("../../../tests/spec/types/knob_attr_rounds.onsa");
    let p = pkg(&[("main", src)]);
    let a = analyze(&p);
    let key = a.needs.iter().find(|n| n.key.def == def(&a, "N")).unwrap().key.clone();
    let mut inputs = crate::ConstInputs::default();
    inputs.values.insert(key.clone(), crate::Given::U32(2));
    let b = crate::analyze_on_with(&p, &BASE, &inputs);
    assert!(b.needs.is_empty());
    assert_eq!(codes(&b), []);
    assert!(a.defs.same_names(&b.defs));
    inputs.values.insert(key, crate::Given::Failed);
    let failed = crate::analyze_on_with(&p, &BASE, &inputs);
    assert!(failed.defs.same_names(&b.defs));

    // The length check and even the last variant's name matter.
    let mut other = b.defs.clone();
    let last = other.len() - 1;
    assert_eq!(other[last].name, "__param_High_label");
    other[last].name.push('x');
    assert!(!a.defs.same_names(&other));
    other[last] = b.defs[last].clone();
    other.push(b.defs[last].clone());
    assert!(!a.defs.same_names(&other));
}

#[test]
fn rejected_attribute_slots_are_inert() {
    let a = check(include_str!("../../../tests/spec/negative/knob_attr_rejected.onsa"));
    assert_eq!(codes(&a), [Code::E0809; 4]);
    let held = a.held();
    let mut slots = 0;
    for (id, d) in a.own_defs() {
        let crate::def::DefKind::Const(c) = &d.kind else { continue };
        if c.of_attr.is_some() {
            slots += 1;
            assert!(c.value.is_none() && !c.is_attr_number());
            assert!(a.body_kind(id).is_none());
            assert!(!a.names.contains_key(&id) && !a.bodies.contains_key(&id));
            assert!(!held.defs.contains(&id) && !held.waiting.contains(&id));
        }
    }
    assert_eq!(slots, 3 + 2 + 4 + 3);
}

#[test]
fn attribute_slots_keep_word_arguments_after_constants() {
    let a = check(
        "pub struct S { @param(default: true) on: Bool }\n\
         pub flow gain(@param(min: 0.0, scale: \"linear\", max: 1.0, default: 0.5) g: F32 at param) -> F32 at sample { g }",
    );
    assert_eq!(codes(&a), []);
    let slots: Vec<_> = a
        .own_defs()
        .filter_map(|(_, d)| {
            let crate::def::DefKind::Const(c) = &d.kind else { return None };
            c.of_attr.map(|_| (d.name.as_str(), c.value.is_some()))
        })
        .collect();
    assert_eq!(
        slots,
        [
            ("__param_g_min", true),
            ("__param_g_max", true),
            ("__param_g_default", true),
            ("__param_on_default", true),
            ("__param_g_scale", false),
        ]
    );
}
