//! Relaxed callees in the C of exports and test renders (§15.5, S-1545, R-688).

use crate::EmitOptions;
use onsa_diag::FileId;

fn core(src: &str) -> onsa_core::Module {
    let file = FileId(0);
    let parsed = onsa_sema::parse_file(file, src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let module = onsa_sema::Module::new(vec!["m".into()], file, src.into(), parsed);
    let pkg = onsa_sema::Package::new("m", vec![module], vec![]);
    let a = onsa_sema::analyze(&pkg);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let mut m = onsa_core::lower(&pkg, &a).unwrap();
    onsa_core::target::place_module(&mut m, &Default::default());
    m
}

// Include the signature, skipping prototypes and stopping before the next function.
fn definition<'a>(c: &'a str, name: &str) -> &'a str {
    let start = format!(" {name}(");
    let head = c.lines().find(|l| l.contains(&start) && l.ends_with(") {")).unwrap_or_else(|| panic!("missing {name}"));
    c[c.find(head).unwrap()..].split_once("\n}").unwrap().0
}

fn assert_relaxed(def: &str) {
    assert!(def.starts_with("ONSA__FP_RELAXED_FN "), "{def}");
    assert!(def.split_once('{').unwrap().1.trim_start().starts_with("ONSA__FP_RELAXED_BODY"), "{def}");
}

#[test]
fn only_relaxed_callers_use_the_float_copies() {
    let m = core(
        r#"
fn plus(x: F32) -> F32 { x + 1.0 }
fn minus(x: F32) -> F32 { x - 1.0 }
fn square(x: F32) -> F32 { x * x }
fn next(i: U16) -> U16 { i +% 1 }
@export
pub fn strict(x: F32) -> F32 { plus(minus(square(x))) }
@export
@fp(relaxed)
pub fn fast(x: F32, i: U16) -> F32 { plus(minus(square(x))) + (next(i) as F32) }
"#,
    );
    let opts = EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    let c = crate::emit(&m, &opts.plan(&m, Default::default(), false), &opts).unwrap().source;
    let fast = definition(&c, "m__fast");
    let strict = definition(&c, "m__strict");
    for name in ["m__plus", "m__minus", "m__square"] {
        let copy = format!("{name}____relaxed");
        assert_relaxed(definition(&c, &copy));
        assert!(!definition(&c, name).contains("ONSA__FP_RELAXED"), "{name}");
        assert!(fast.contains(&format!("{copy}(")), "{fast}");
        assert!(strict.contains(&format!("{name}(")), "{strict}");
    }
    assert!(!c.contains("m__next____relaxed"));
    assert!(fast.contains("m__next("), "{fast}");
    let twin = c.lines().find(|l| l.contains(" m__fast__guarded(") && l.contains('{')).unwrap();
    assert_relaxed(twin);
}

#[test]
fn test_render_uses_the_relaxed_copy() {
    let m = core(
        r#"
rt fn square(x: F32) -> F32 { x * x }
@fp(relaxed)
pub flow gain(x: F32 at sample) -> F32 at sample { square(x) }
"#,
    );
    let c = crate::test_unit::emit(&m, &[0], &EmitOptions::default()).unwrap().source;
    assert_relaxed(definition(&c, "m__square____relaxed"));
    let tick = definition(&c, "m__gain____tick");
    assert!(tick.contains("m__square____relaxed("), "{tick}");
}
