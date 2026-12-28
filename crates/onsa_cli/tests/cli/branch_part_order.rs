//! The order in which the parts of the branches of `if` and `match` are evaluated, seen by the position of the panic that `onsa test`
//! reports (M11-10 U10t2, S-1546; spec §11.5, §11.3, §18.1: `span` is the position of the expression that panicked).
//!
//! §11.5: "部品の `init`・`param` の段と、その段で読む引数は、囲む枝のうち、選ぶ側の全てがその段までに決まる（§11.3）ものが取られないときは
//! 動かず、ほかは、…選びによらず動く". The stage `param` comes before the samples, so a `param` argument of a part panics before a condition that is
//! evaluated at a sample, even where the condition is written above it, and the parts of the branches that a sample chooses between run
//! there in the order written. A choosing side of `param` guards the part of the branch that is not taken. Which of the conditions are
//! evaluated at all is in tests/spec/flow_semantics/if_tilde_select_order.onsa and match_tilde_select_order.onsa. The line of each part is
//! marked in the source by a comment (`// C`, `// T`, ...), and no test fixes a column.
//!
//! Each test writes one package of one file and runs `onsa test --json` on it.

use crate::test_support::*;

const KP: &str = "flow kp(x: I32 at sample, g: I32 at param) -> I32 at sample {\n  x + g\n}\n\n";

/// The package source: `KP`, the flow `f` (written in `flow`, with `x` as its `sample` input of `I32` and `d`, `e` as `param` inputs)
/// and a test that renders it over one sample `x`.
fn source(flow: &str, d: i32, e: i32, x: i32) -> String {
    format!(
        "{KP}{flow}\ntest \"t\" {{\n  let xs: [I32; 1] = [{x}]\n  let o = f.render(f.Params {{ d: {d}, e: {e} }}, xs, 8.0)\n  assert o.out.len() == 1\n}}\n"
    )
}

/// The 1-based line of the first line of `src` that ends with the comment `// <mark>`.
fn line_of(src: &str, mark: &str) -> u64 {
    let tag = format!("// {mark}");
    let at = src
        .lines()
        .position(|l| l.trim_end().ends_with(&tag))
        .unwrap_or_else(|| panic!("no line marked {tag} in:\n{src}"));
    at as u64 + 1
}

/// The line of the panic of the test `t` of the source, or `None` when the test passes.
fn panic_line(tag: &str, src: &str) -> Option<u64> {
    let d = Dir::pkg(tag);
    d.write("m.onsa", src);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    let rec = record(&doc, "m", "t");
    if str_of(rec, "status") == "ok" {
        assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
        return None;
    }
    let f = failure_of(rec);
    assert_eq!(str_of(f, "kind"), "panic", "{f}");
    Some(span_of(&f["span"]).line)
}

/// The two branches of a sample `if`: the `param` argument of the part of each runs at `param`, the first written first, whatever the
/// sample chooses.
const BRANCHES: &str = "pub flow f(x: I32 at sample, d: I32 at param, e: I32 at param) -> I32 at sample {
  if x > 0 {
    kp~(x, 100 / d) // T
  } else {
    kp~(x, 200 / e) // E
  }
}
";

/// The same for the arms of a `match` of a sample.
const ARMS: &str = "pub flow f(x: I32 at sample, d: I32 at param, e: I32 at param) -> I32 at sample {
  match x {
    1 => kp~(x, 100 / d), // T
    _ => kp~(x, 200 / e), // E
  }
}
";

#[test]
fn the_param_stage_of_the_parts_of_branches_chosen_by_a_sample_runs_in_the_order_written() {
    for (tag, flow) in [("if_stage", BRANCHES), ("match_stage", ARMS)] {
        let both = source(flow, 0, 0, 1);
        assert_eq!(panic_line(&format!("{tag}_both"), &both), Some(line_of(&both, "T")));
        // The sample chooses the first branch, and the part of the other one runs at `param` all the same.
        let other = source(flow, 1, 0, 1);
        assert_eq!(panic_line(&format!("{tag}_other"), &other), Some(line_of(&other, "E")));
        // The sample chooses the second branch, and the part of the first one runs at `param` all the same.
        let first = source(flow, 0, 1, -1);
        assert_eq!(panic_line(&format!("{tag}_first"), &first), Some(line_of(&first, "T")));
        let none = source(flow, 1, 1, 1);
        assert_eq!(panic_line(&format!("{tag}_none"), &none), None);
    }
}

/// A choosing side of `param` is decided at `param`: only the part of the branch that is taken runs there.
#[test]
fn a_choosing_side_of_param_runs_the_param_stage_of_the_taken_branch_only() {
    let flow = "pub flow f(x: I32 at sample, d: I32 at param, e: I32 at param) -> I32 at sample {
  if d != 0 {
    kp~(x, 100 / d) // T
  } else {
    kp~(x, 200 / e) // E
  }
}
";
    let other = source(flow, 1, 0, 1);
    assert_eq!(panic_line("param_side_other", &other), None);
    let taken = source(flow, 0, 0, 1);
    assert_eq!(panic_line("param_side_taken", &taken), Some(line_of(&taken, "E")));
}

/// The condition of the `if` of `param` under a sample branch is evaluated at the sample that reaches it, and the `param` argument of the
/// part under it at `param`, which comes first although it is written after the condition.
#[test]
fn the_param_stage_of_a_part_comes_before_a_condition_under_a_sample_branch() {
    let flow = "pub flow f(x: I32 at sample, d: I32 at param, e: I32 at param) -> I32 at sample {
  if x > 0 {
    if 100 / e == 1 { // C
      kp~(x, 200 / e) // A
    } else {
      x
    }
  } else {
    x
  }
}
";
    let src = source(flow, 1, 0, 1);
    assert_eq!(panic_line("condition_under_sample", &src), Some(line_of(&src, "A")));
}
