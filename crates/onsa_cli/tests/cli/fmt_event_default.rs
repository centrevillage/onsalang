//! What `onsa fmt` writes for the initial value of an event value, `default` (M11-03 U1a/t; `spec/tools.md`
//! §3.2, spec §2.2, §2.5, §11.11; S-1518).
//!
//! The case file `tests/spec/fmt/event_default.onsa` pins that the canonical forms are a fixed point of
//! `fmt`. These tests pin what `fmt` writes from other spellings, by the whole text of the output, and
//! that `fmt --check` ends with 0 and another `fmt` changes nothing.
//!
//! - one space before and after `default` ("キーワードと文脈の語（…初期値の `default`）の前後には空白を一つ置く");
//! - a form that is an error of the names stage (E0810, E0821) is formatted all the same (§3.1: only the
//!   diagnostics of the syntax stage keep `fmt` from writing);
//! - `default` is on the line of the name, the annotation or the clock (spec §2.2), and a line ends a
//!   statement after it (spec §2.5): such a file is an error of the syntax stage, and is not rewritten.

use crate::test_support;

use crate::test_support::{Dir, code, onsa};

/// The lines joined, with one line break at the end of the file.
fn src(lines: &[&str]) -> String {
    let mut s = lines.join("\n");
    s.push('\n');
    s
}

/// `(what, input, expected output)`: the whole text of a file before and after `onsa fmt`.
type Case = (&'static str, String, String);

fn case(what: &'static str, input: &[&str], expected: &[&str]) -> Case {
    (what, src(input), src(expected))
}

/// A `let` line (or lines) in the body of a flow, before and after.
fn flow_case(what: &'static str, input: &[&str], expected: &[&str]) -> Case {
    let wrap = |body: &[&str]| {
        let mut lines = vec!["pub flow f(m: U32 at event) -> U32 at sample {"];
        lines.extend_from_slice(body);
        lines.extend_from_slice(&["  m", "}"]);
        src(&lines)
    };
    (what, wrap(input), wrap(expected))
}

/// `onsa fmt` on every input gives the expected text, which is a fixed point (`test_support::fmt`).
fn expect_fmt(tag: &str, cases: &[Case]) {
    let cases: Vec<_> =
        cases.iter().map(|(what, input, expected)| (*what, input.as_str(), expected.as_str())).collect();
    test_support::fmt::expect_fmt(tag, &cases);
}

#[test]
fn default_of_a_let_has_one_space_on_each_side() {
    let cases = [
        flow_case("many spaces", &["  let   a   default   0   =   m"], &["  let a default 0 = m"]),
        flow_case("tabs", &["  let a\tdefault\t0\t=\tm"], &["  let a default 0 = m"]),
        flow_case("an annotation", &["  let a:U32   default 0=m"], &["  let a: U32 default 0 = m"]),
        flow_case(
            "tight after an array type",
            &["  let a:[U32; 2]default[0,0]=[m,m]"],
            &["  let a: [U32; 2] default [0, 0] = [m, m]"],
        ),
        flow_case(
            "tight after a tuple type",
            &["  let a:(U32,U32)default(0,0)=(m,m)"],
            &["  let a: (U32, U32) default (0, 0) = (m, m)"],
        ),
        flow_case(
            "the expression of the default is written as any expression",
            &["  let a default    0XFF+1*2=m"],
            &["  let a default 0xFF + 1 * 2 = m"],
        ),
        flow_case("the name is `default`", &["  let default   default   0=m"], &["  let default default 0 = m"]),
        flow_case(
            "a type default call",
            &["  let a   default   U32.default( )   =   m"],
            &["  let a default U32.default() = m"],
        ),
        flow_case("an attribute", &["  @mem(bulk)   let a   default 0 = m"], &["  @mem(bulk) let a default 0 = m"]),
        flow_case("a line after the `=`", &["  let a   default   0   =", "  m"], &["  let a default 0 =", "    m"]),
    ];
    expect_fmt("default_let", &cases);
}

#[test]
#[ignore = "PH2: 第 2 期、冗長な括弧の除去（`tasks/phase2.md`、W3-12 から外した）"]
fn redundant_parentheses_round_a_default_go() {
    let cases = [flow_case(
        "redundant parentheses round the default",
        &["  let a default (1 + 2) = m"],
        &["  let a default 1 + 2 = m"],
    )];
    expect_fmt("default_paren", &cases);
}

#[test]
fn default_of_an_event_input_has_one_space_on_each_side() {
    let cases = [
        case(
            "one line, with a last comma",
            &["pub flow f(a: F32 at event    default    1000.0, default:F32 at event default -6.0,)->F32 at sample{a}"],
            &["pub flow f(a: F32 at event default 1000.0, default: F32 at event default -6.0) -> F32 at sample { a }"],
        ),
        case(
            "the block form",
            &[
                "pub flow f(",
                "    a: U32 at event   default   0,",
                "  b: (U32, U32) at event default(0,0)",
                ") -> U32 at sample {",
                "  a + b.0",
                "}",
            ],
            &[
                "pub flow f(",
                "  a: U32 at event default 0,",
                "  b: (U32, U32) at event default (0, 0),",
                ") -> U32 at sample {",
                "  a + b.0",
                "}",
            ],
        ),
        case(
            "the continuation form",
            &[
                "pub flow f(a: U32 at event default 0,",
                "  b: U32 at event   default   1) -> U32 at sample {",
                "  a + b",
                "}",
            ],
            &[
                "pub flow f(a: U32 at event default 0,",
                "           b: U32 at event default 1) -> U32 at sample {",
                "  a + b",
                "}",
            ],
        ),
    ];
    expect_fmt("default_input", &cases);
}

#[test]
fn the_comments_of_lines_with_a_default_stay_and_are_in_one_column() {
    let cases = [
        flow_case(
            "comments at the ends of lines and on a line of their own",
            &["  let a   default 0 = m // one", "    // between", "  let bb: U32    default 10 = m      // two"],
            &["  let a default 0 = m        // one", "  // between", "  let bb: U32 default 10 = m // two"],
        ),
        case(
            "comments in a list of inputs",
            &[
                "pub flow f(",
                "  a: U32 at event default 0   // one",
                "  , // between",
                "  b: U32 at event   default 1      // two",
                ") -> U32 at sample {",
                "  a + b",
                "}",
            ],
            &[
                "pub flow f(",
                "  a: U32 at event default 0, // one",
                "  // between",
                "  b: U32 at event default 1, // two",
                ") -> U32 at sample {",
                "  a + b",
                "}",
            ],
        ),
    ];
    expect_fmt("default_comments", &cases);
}

#[test]
fn a_default_in_a_place_that_takes_none_is_formatted_all_the_same() {
    let cases = [
        case(
            "a sample input and the output",
            &["pub flow f(x: F32 at sample   default   0.0) -> F32 at sample   default   0.0 { x }"],
            &["pub flow f(x: F32 at sample default 0.0) -> F32 at sample default 0.0 { x }"],
        ),
        case(
            "before the clock",
            &["pub flow f(e: U32   default   3   at   event) -> U32 at sample { e }"],
            &["pub flow f(e: U32 default 3 at event) -> U32 at sample { e }"],
        ),
        case(
            "a `let`, a `var` and a tuple pattern in a function",
            &[
                "fn f(x: U32) -> U32 {",
                "  let a   default   0=x",
                "  var b:U32   default   0=a",
                "  let (c,d)   default(0,0)=(a,b)",
                "  b = c + d",
                "  b",
                "}",
            ],
            &[
                "fn f(x: U32) -> U32 {",
                "  let a default 0 = x",
                "  var b: U32 default 0 = a",
                "  let (c, d) default (0, 0) = (a, b)",
                "  b = c + d",
                "  b",
                "}",
            ],
        ),
    ];
    expect_fmt("default_misplaced", &cases);
}

/// Spec §2.2 and §2.5: on a line of its own, `default` is a name, and the statement or the element before it
/// has ended. `onsa fmt` ends with 2, reports E0002 and leaves the file.
#[test]
fn a_default_on_another_line_is_no_mark() {
    let inputs = [
        (
            "after the name",
            &["pub flow f(m: U32 at event) -> U32 at sample {", "  let a", "  default 0 = m", "  a", "}"][..],
        ),
        (
            "after the annotation",
            &["pub flow f(m: U32 at event) -> U32 at sample {", "  let a: U32", "  default 0 = m", "  a", "}"],
        ),
        (
            "after a comment",
            &["pub flow f(m: U32 at event) -> U32 at sample {", "  let a // why", "  default 0 = m", "  a", "}"],
        ),
        (
            "between `default` and its expression, outside brackets",
            &["pub flow f(m: U32 at event) -> U32 at sample {", "  let a default", "  0 = m", "  a", "}"],
        ),
        (
            "after the clock of an input, in the brackets",
            &["pub flow f(", "  e: U32 at event", "  default 3,", ") -> U32 at sample {", "  e", "}"],
        ),
    ];
    let d = Dir::bare("default_other_line");
    for (i, (what, lines)) in inputs.iter().enumerate() {
        let input = src(lines);
        let path = d.file(&format!("r{i}.onsa"), &input);
        let out = onsa(&["fmt", &path]);
        assert_eq!(code(&out), 2, "{what}: onsa fmt must refuse it: {out:?}");
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(text.contains("E0002"), "{what}: expected E0002 in the output, got:\n{text}");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), input, "{what}: the file must stay");
    }
}
