//! M11-10 U6b1: which parts and constants a fold reads (§11.5, S-1555, S-1561, S-1564).

use super::PlanKind;

const SRC: &str = "const NEVER: Bool = false
const ZERO: I32 = 0
flow add(x: I32 at sample, g: I32 at param) -> I32 at sample {
  x + g
}
";

/// Of the flow `f` of `body` after [`SRC`], the parts and the other expressions a fold reads.
fn folded(body: &str) -> (usize, usize) {
    let src = format!(
        "{SRC}pub flow f(x: I32 at sample, gate: Bool at sample, d: I32 at param) -> I32 at sample {{\n{body}\n}}\n"
    );
    let a = crate::tests::check(&src);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let info = a.plan(crate::FlowId::decl(crate::tests::own_def(&a, "f"))).unwrap();
    let part = |e| info.node_of.get(e).is_some_and(|&id| matches!(info.node(id).kind, PlanKind::Instance { .. }));
    let parts = info.folds.of.keys().filter(|e| part(e)).count();
    (parts, info.folds.of.len() - parts)
}

#[test]
fn a_part_is_folded_where_a_leaf_chooses_a_branch_around_it() {
    let cases = [
        ("if gate && NEVER { add~(x, d) } else { x }", (1, 0)),
        ("if gate { add~(x, d) } else { x }", (0, 0)),
        ("if gate && NEVER { add~(x, 1 / ZERO + d) } else { x }", (1, 1)),
        ("match x { 1 if NEVER => add~(x, d), _ => x }", (1, 0)),
        ("match x { 1 if gate => add~(x, d), _ => x }", (0, 0)),
        ("let c = gate && NEVER\n  let k = !c\n  if k { x } else { add~(x, d) }", (1, 0)),
        ("if NEVER { if gate { add~(x, d) } else { add~(x, 1) } } else { x }", (2, 0)),
        ("if gate { x } else if NEVER { add~(x, d) } else { add~(x, 2) }", (2, 0)),
        // The object is a constant (U6b2), and its whole binding carries it in the guard and body (S-1568 (1)).
        ("match ZERO { 0 if NEVER => add~(x, d), _ => x }", (1, 0)),
        ("match ZERO { 0 => x, _ if gate => add~(x, d), _ => x }", (1, 0)),
        ("match NEVER { b if b && gate => add~(x, d), _ => x }", (1, 0)),
    ];
    for (body, want) in cases {
        assert_eq!(folded(body), want, "{body}");
    }
}
