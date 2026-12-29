//! §11.3, §12.5, tools §1.1 (R-702, S-1362). The depth limit moves both the call and its reader to init.

use crate::test_support::{Dir, run};

const FLOW: &str = "fn dive(depth: U32) -> U32 {
  if depth == 0 { 0 } else { 1 + dive(depth - 1) }
}

pub flow f(x: F32 at sample) -> F32 at sample {
  let d = F32.from(dive(200))
  let g = d + 1.0
  x + d + g
}
";

#[test]
fn graph_shows_init_after_the_limit_even_beside_a_lowering_error() {
    let dir = Dir::bare("graph_limit");
    for extra in ["", "pub fn n(s: Str) -> U32 { s.len() }\n"] {
        let path = dir.file("f.onsa", &format!("{FLOW}{extra}"));
        if !extra.is_empty() {
            let check = run(dir.root(), &["check", &path]);
            assert!(check.stdout.contains("E0200"), "{}", check.stdout);
        }
        let out = run(dir.root(), &["graph", "f", &path]);
        assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
        assert!(out.stderr.is_empty(), "{}", out.stderr);
        assert!(!out.stdout.contains("E0200"), "{}", out.stdout);
        for label in ["d: F32 at init", "g: F32 at init"] {
            assert!(out.stdout.contains(label), "{label} beside {extra:?}: {}", out.stdout);
        }
    }
}

/// The non-rt call under a sample condition becomes E0815 only on reanalysis (§11.5).
#[test]
fn graph_keeps_the_original_plan_when_the_limit_invalidates_the_flow() {
    let dir = Dir::bare("graph_limit_condition");
    let guarded = FLOW.replace("x + d + g", "if x > 0.0 { x + F32.from(dive(201)) } else { x + d + g }");
    let path = dir.file("f.onsa", &guarded);
    let check = run(dir.root(), &["check", &path]);
    assert!(check.stdout.contains("E0815"), "{}", check.stdout);
    let out = run(dir.root(), &["graph", "f", &path]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(out.stderr.is_empty(), "{}", out.stderr);
    assert!(out.stdout.contains("digraph") && !out.stdout.contains("E0815"), "{}", out.stdout);
}
