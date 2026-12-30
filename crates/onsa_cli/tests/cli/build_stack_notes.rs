//! The notes of `onsa build` on the aggregate values of 1 KiB or more that are put on the stack
//! (S-1537, which widens the notes of S-1520): the temporary of a copy that cannot be omitted, a
//! working `let`, a `var` of a function, in every stage, `init` too. A value that has a copy line has
//! one line. Their text is not promised (`spec/tools.md` §4): what is compared is the number of the
//! lines of the source, and of each the line, the name (`the value here` for a value with no name,
//! S-1538 4) and the size. The column of a line of a `let` or `var` is not fixed and is not compared.

use crate::test_support::{Dir, Out, run};

const MANIFEST: &str = "[package]\nname = \"t\"\nedition = \"2026\"\n[export]\nprefix = \"t_\"\n\
     [targets.c]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n[targets.w]\nkind = \"wasm-worklet\"\n";

fn package(tag: &str, source: &str) -> Dir {
    let d = Dir::bare(tag);
    d.write("onsa.toml", MANIFEST);
    d.write("t.onsa", source);
    d
}

/// The notes of a build that point into the source.
fn notes(d: &Dir, target: &str) -> Vec<String> {
    let out = run(d.root(), &["build", "--target", target, "--out", &d.path(target), &d.arg()]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    out.stdout.lines().filter(|l| l.starts_with("note: t.onsa:")).map(str::to_owned).collect()
}

/// As many notes as `want`, and at each line of `want` one note with the name and the size.
fn expect(got: &[String], want: &[(u32, &str, &str)]) {
    assert_eq!(got.len(), want.len(), "{got:#?}");
    for &(line, name, size) in want {
        let head = format!("note: t.onsa:{line}:");
        let at: Vec<_> = got.iter().filter(|n| n.starts_with(&head)).collect();
        assert_eq!(at.len(), 1, "line {line}: {got:#?}");
        assert!(at[0].contains(name) && at[0].contains(&format!("({size})")), "line {line}: {}", at[0]);
    }
}

/// `var` and `let` of functions that run in each stage, and a `let` of a flow read in its own stage.
const STAGES: &str = r#"rt fn in_var(x: F32) -> F32 {
  var vs = [x; 512]
  vs[U32.trunc_sat(x) % 512] = 0.5
  vs[U32.trunc_sat(x * 2.0) % 512]
}
rt fn in_let(x: F32) -> F32 {
  let ls = [x; 512]
  ls[U32.trunc_sat(x) % 512]
}
rt fn in_param(x: F32) -> F32 {
  var vp = [x; 512]
  vp[U32.trunc_sat(x) % 512] = 0.5
  vp[U32.trunc_sat(x * 2.0) % 512]
}
rt fn in_event(x: F32) -> F32 {
  var ve = [x; 512]
  ve[U32.trunc_sat(x) % 512] = 0.5
  ve[U32.trunc_sat(x * 2.0) % 512]
}
rt fn in_init(x: F32) -> F32 {
  var vi = [x; 512]
  vi[U32.trunc_sat(x) % 512] = 0.5
  vi[U32.trunc_sat(x * 2.0) % 512]
}
rt fn made(x: F32) -> [F32; 512] {
  var m = [x; 512]
  m[U32.trunc_sat(x) % 512] = 0.5
  m
}
rt fn taken(x: F32) -> F32 {
  let y = made(x)
  y[U32.trunc_sat(x * 2.0) % 512]
}
@export
pub flow smp(x: F32 at sample) -> F32 at sample {
  let fl = [x; 512]
  in_var(x) + in_let(x) + taken(x) + fl[U32.trunc_sat(x) % 512]
}
@export
pub flow prm(@param(min: 0.0, max: 100.0, default: 0.0) g: F32 at param) -> F32 at sample {
  let k = in_param(g)
  k
}
@export
pub flow evt(e: F32 at event) -> F32 at sample {
  let v = in_event(e)
  v at sample
}
@export
pub flow ini(x: F32 at sample) -> F32 at sample {
  let k = in_init(sample_rate())
  x * k
}
"#;

/// The array that `made` returns is built in the place of the caller (§12.7): `y` has a line, `m` none.
#[test]
fn each_stage_notes_the_stack_values() {
    let d = package("stack_stages", STAGES);
    let want = [
        (2, "`vs`", "2 KiB"),
        (7, "`ls`", "2 KiB"),
        (11, "`vp`", "2 KiB"),
        (16, "`ve`", "2 KiB"),
        (21, "`vi`", "2 KiB"),
        (31, "`y`", "2 KiB"),
        (36, "`fl`", "2 KiB"),
    ];
    for target in ["c", "w"] {
        expect(&notes(&d, target), &want);
    }
}

#[test]
fn an_exported_fn_notes_its_stack_values() {
    let d = package(
        "stack_export_fn",
        r#"@export
pub fn peak(x: F32) -> F32 {
  var vx = [x; 512]
  vx[U32.trunc_sat(x) % 512] = 0.5
  vx[U32.trunc_sat(x * 2.0) % 512]
}
"#,
    );
    expect(&notes(&d, "c"), &[(3, "`vx`", "2 KiB")]);
}

/// `s = rot(s)` builds in a temporary (§12.7: the callee reads the place of the result). In `sample`
/// the temporary has the line of its copy; in `init` there is no copy line and it has one still.
#[test]
fn the_temporary_of_a_copy_is_noted_in_init_too() {
    let d = package(
        "stack_temporary",
        r#"rt fn rot(a: [F32; 512]) -> [F32; 512] {
  par i in 0 ..< 512 { a[511 - i] }
}
rt fn turn_s(x: F32) -> F32 {
  var s = [x; 512]
  s[U32.trunc_sat(x) % 512] = 0.5
  s = rot(s)
  s[U32.trunc_sat(x * 2.0) % 512]
}
rt fn turn_i(x: F32) -> F32 {
  var r = [x; 512]
  r[U32.trunc_sat(x) % 512] = 0.5
  r = rot(r)
  r[U32.trunc_sat(x * 2.0) % 512]
}
@export
pub flow smp(x: F32 at sample) -> F32 at sample {
  turn_s(x)
}
@export
pub flow ini(x: F32 at sample) -> F32 at sample {
  let k = turn_i(sample_rate())
  x * k
}
"#,
    );
    let want =
        [(5, "`s`", "2 KiB"), (7, "the value here", "2 KiB"), (11, "`r`", "2 KiB"), (13, "the value here", "2 KiB")];
    expect(&notes(&d, "c"), &want);
}

/// A copy into a `let` or a `var` is one value: the line of the copy, at its place, and no other.
#[test]
fn a_copy_into_a_local_is_one_line() {
    let d = package(
        "stack_merged",
        r#"const ROW: [F32; 512] = [1.0; 512]
rt fn in_let(x: U32) -> F32 {
  let lc = ROW
  lc[x % 512]
}
rt fn in_var(x: U32) -> F32 {
  var vc = ROW
  vc[x % 512] = 0.5
  vc[(x + 1) % 512]
}
@export
pub flow f(x: U32 at sample) -> F32 at sample {
  in_let(x) + in_var(x)
}
"#,
    );
    let got = notes(&d, "c");
    expect(&got, &[(3, "`ROW`", "2 KiB"), (7, "`ROW`", "2 KiB")]);
    for head in ["note: t.onsa:3:12: ", "note: t.onsa:7:12: "] {
        assert!(got.iter().any(|n| n.starts_with(head)), "{got:#?}");
    }
}

/// One line for the replicas of `par`, the instances of a flow and the instances of a generic
/// function, with the size of the largest.
#[test]
fn replicas_and_instances_are_one_line_of_the_largest() {
    let d = package(
        "stack_replicas",
        r#"rt fn work[const N: U32](x: F32) -> F32 {
  var g = [x; N]
  g[U32.trunc_sat(x) % N] = 0.5
  g[U32.trunc_sat(x * 2.0) % N]
}
rt fn rep(x: F32) -> F32 {
  var rv = [x; 512]
  rv[U32.trunc_sat(x) % 512] = 0.5
  rv[U32.trunc_sat(x * 2.0) % 512]
}
flow voice(x: F32 at sample) -> F32 at sample {
  let vl = [x; 512]
  vl[U32.trunc_sat(x) % 512]
}
@export
pub flow many(x: F32 at sample) -> F32 at sample {
  let a = voice~(x)
  let b = voice~(x * 0.5)
  let c = par i in 0 ..< 3 { voice~(x) }
  let e = par i in 0 ..< 3 { rep(x) }
  work::[256](x) + work::[1024](x) + work::[512](x) + a + b + c[0] + e[1]
}
"#,
    );
    expect(&notes(&d, "c"), &[(2, "`g`", "4 KiB"), (7, "`rv`", "2 KiB"), (12, "`vl`", "2 KiB")]);
}

/// 1 KiB is noted and 1,020 bytes is not.
#[test]
fn a_stack_value_is_noted_from_1_kib() {
    let d = package(
        "stack_boundary",
        r#"rt fn below(x: F32) -> F32 {
  var lo = [x; 255]
  lo[U32.trunc_sat(x) % 255] = 0.5
  lo[U32.trunc_sat(x * 2.0) % 255]
}
rt fn edge(x: F32) -> F32 {
  var ed = [x; 256]
  ed[U32.trunc_sat(x) % 256] = 0.5
  ed[U32.trunc_sat(x * 2.0) % 256]
}
@export
pub flow f(x: F32 at sample) -> F32 at sample {
  below(x) + edge(x)
}
"#,
    );
    expect(&notes(&d, "c"), &[(7, "`ed`", "1 KiB")]);
}

/// No line: under 1 KiB, a `const` read in place, a delay line of the state, and what no export
/// reaches (a function, a `pub fn` and a `pub flow` without `@export`).
#[test]
fn no_note_below_1_kib_off_the_stack_or_unreached() {
    let d = package(
        "stack_none",
        r#"const ROW: [F32; 512] = [1.0; 512]
rt fn below(x: F32) -> F32 {
  var lo = [x; 255]
  lo[U32.trunc_sat(x) % 255] = 0.5
  lo[U32.trunc_sat(x * 2.0) % 255]
}
rt fn unused(x: F32) -> F32 {
  var uu = [x; 512]
  uu[U32.trunc_sat(x) % 512]
}
pub fn not_exported(x: F32) -> F32 {
  var ne = [x; 512]
  ne[U32.trunc_sat(x) % 512]
}
pub flow hidden(x: F32 at sample) -> F32 at sample {
  let hd = [x; 512]
  hd[U32.trunc_sat(x) % 512]
}
@export
pub flow f(x: F32 at sample) -> F32 at sample {
  below(x) + ROW[U32.trunc_sat(x) % 512] + delay~(x, 1024)
}
"#,
    );
    expect(&notes(&d, "c"), &[]);
}

#[test]
fn check_and_test_print_no_stack_notes() {
    let d = package(
        "stack_check_test",
        r#"rt fn in_var(x: F32) -> F32 {
  var vs = [x; 512]
  vs[U32.trunc_sat(x) % 512] = 0.5
  vs[U32.trunc_sat(x * 2.0) % 512]
}
@export
pub flow f(x: F32 at sample) -> F32 at sample {
  in_var(x)
}
test "value" {
  assert in_var(1.0) == 1.0
}
"#,
    );
    for command in ["check", "test"] {
        let Out { code, stdout, stderr } = run(d.root(), &[command, &d.arg()]);
        assert_eq!(code, 0, "{command}: {stdout}{stderr}");
        assert!(!stdout.contains("note:") && !stderr.contains("note:"), "{command}: {stdout}{stderr}");
    }
}
