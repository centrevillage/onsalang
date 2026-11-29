//! End-to-end interpreter tests over Onsa source (T3-7 to T3-9): aliasing
//! through `inout`, `const` evaluation through function calls, and flows run
//! through their generated API.

use onsa_core::verify::Broken;
use onsa_diag::SourceMap;
use onsa_interp::{Interp, Value};
use onsa_tests::normalized::Compared;

/// A one-module package `t` (no manifest, spec §15.1), as the CLI loads one.
fn load(src: &str) -> (onsa_driver::Loaded, onsa_driver::Analyzed) {
    let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", src)).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    (loaded, analyzed)
}

/// Check, lower and run every `test` of a one-module package; returns the
/// outcomes as `(name, failure message)`.
fn run(src: &str) -> (Vec<(String, Option<String>)>, SourceMap) {
    let (loaded, analyzed) = load(src);
    let sources = loaded.sources;
    assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&sources, &analyzed.diagnostics));
    let module = onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&sources)));
    let report = match onsa_driver::run_tests(&sources, &module, &onsa_driver::TestOptions::default()) {
        Ok(onsa_driver::TestRun::Ran(r)) => r,
        Ok(onsa_driver::TestRun::Unsupported(d)) => panic!("{}", onsa_diag::to_text(&sources, &d)),
        Ok(onsa_driver::TestRun::NoMatch) => panic!("no test selected without `--filter`"),
        Err(e) => panic!("{}", e.render(&sources)),
    };
    (report.tests.into_iter().map(|t| (t.name.clone(), t.message().map(str::to_string))).collect(), sources)
}

fn all_pass(src: &str) {
    let (tests, _) = run(src);
    assert!(!tests.is_empty());
    for (name, msg) in tests {
        assert!(msg.is_none(), "test {name:?} failed: {}", msg.unwrap());
    }
}

#[test]
fn inout_aliases_fields_and_elements() {
    all_pass(
        r#"
pub struct P {
  xs: [I32; 3],
  n: I32,
}

fn bump(inout x: I32) {
  x = x + 1
}

fn bump_all(inout p: P) {
  bump(inout p.n)
  bump(inout p.xs[1])
}

test "writes through inout land in the caller" {
  var p = P { xs: [0, 0, 0], n: 10 }
  bump_all(inout p)
  bump(inout p.xs[2])
  let i: U32 = 1
  let j: U32 = 2
  assert p.n == 11
  assert p.xs[i] == 1
  assert p.xs[j] == 1
}

test "value semantics copy arrays" {
  let a: [I32; 2] = [1, 2]
  var b = a
  bump(inout b[0])
  let z: U32 = 0
  assert a[z] == 1
  assert b[z] == 2
}
"#,
    );
}

#[test]
fn spans_write_through_and_builtins_work() {
    all_pass(
        r#"
fn zero_first(inout xs: Span[F32]) {
  xs[0] = 0.0
}

test "span writes reach the array" {
  var a: [F32; 3] = [1.0, 2.0, 3.0]
  zero_first(inout a)
  let z: U32 = 0
  assert a[z] == 0.0
  a.fill!(5.0)
  let one: U32 = 1
  assert a[one] == 5.0
  let b: [F32; 3] = [1.0, 1.0, 1.0]
  a.add_from!(b)
  assert a[one] == 6.0
  assert a.len() == 3
  assert a.slice(1, 3).len() == 2
  match a.get(7) {
    Some(_) => { assert false },
    None => { assert true },
  }
}
"#,
    );
}

/// S-1116 (§5.3): the tails of an `if` at a view, of other kinds and lengths, each converted on its
/// own (an array, a partial view, a `Buf`, the whole of a longer array; a planar literal, an array
/// of arrays and of `Buf`s, a `const`, a call and a repetition bound to a temporary, a binding of
/// the arm), and a planar argument that is no place written at the argument itself.
#[test]
fn view_tails_of_other_kinds_run() {
    all_pass(
        r#"
pub fn take(s: Span[F32]) -> F32 { s[0] + F32.round_from(s.len()) }
pub fn two(xs: [Span[F32]; 2]) -> F32 { xs[0][0] + xs[1][0] + F32.round_from(xs[0].len() + xs[1].len()) }
const PS: [[F32; 4]; 2] = [[1.0; 4], [2.0; 4]]
fn mk2(v: F32) -> [[F32; 4]; 2] { [[v; 4], [v + 1.0; 4]] }
pub fn span_mixed(k: U32, x: [F32; 4], y: [F32; 8], b: Buf[F32]) -> F32 {
  take(if k == 0 { x } else if k == 1 { y.slice(2, 4) } else if k == 2 { b } else { y })
}
pub fn planar_mixed(k: U32, x: [F32; 4], y: [F32; 8], ps: [[F32; 4]; 2], bs: [Buf[F32]; 2]) -> F32 {
  two(if k == 0 { [x, y.slice(1, 3)] } else if k == 1 { ps } else if k == 2 { bs } else if k == 3 { PS } else if k == 4 { mk2(5.0) } else if k == 5 { [x; 2] } else {
    let t = mk2(7.0)
    t
  })
}
pub fn planar_temp(v: F32) -> F32 { two(mk2(v)) + two(PS) + two([[v; 2]; 2]) }
test "each tail is passed as the view" {
  let x = [1.0; 4]
  var y = [0.0; 8]
  for i in 0..<8 { y[i] = F32.round_from(i) }
  let b = Buf.zeroed(3)
  assert span_mixed(0, x, y, b) == 5.0
  assert span_mixed(1, x, y, b) == 4.0
  assert span_mixed(2, x, y, b) == 3.0
  assert span_mixed(3, x, y, b) == 8.0
  let ps = [[3.0; 4], [4.0; 4]]
  let bs = [Buf.zeroed(1), Buf.zeroed(2)]
  assert planar_mixed(0, x, y, ps, bs) == 8.0
  assert planar_mixed(1, x, y, ps, bs) == 15.0
  assert planar_mixed(2, x, y, ps, bs) == 3.0
  assert planar_mixed(3, x, y, ps, bs) == 11.0
  assert planar_mixed(4, x, y, ps, bs) == 19.0
  assert planar_mixed(5, x, y, ps, bs) == 10.0
  assert planar_mixed(6, x, y, ps, bs) == 23.0
  assert planar_temp(5.0) == 44.0
}
"#,
    );
}

#[test]
fn const_initializers_run_through_the_interpreter() {
    all_pass(
        r#"
const N: U32 = 4
const TABLE: [F32; 4] = make_table()
const HALF: F32 = half_of(3.0)

fn make_table() -> [F32; 4] {
  var t: [F32; 4] = [0.0; 4]
  for i in 0..<N {
    t[i] = F32.round_from(i) * 2.0
  }
  t
}

fn half_of(x: F32) -> F32 {
  x / 2.0
}

test "consts computed by functions" {
  let three: U32 = 3
  assert TABLE[three] == 6.0
  assert HALF == 1.5
}
"#,
    );
}

#[test]
fn panics_report_their_position() {
    let (tests, sources) = run(r#"
test "boom" {
  let xs: [I32; 1] = [0]
  let i: U32 = 3
  assert xs[i] == 0
}
"#);
    assert_eq!(tests.len(), 1);
    let msg = tests[0].1.as_deref().unwrap();
    assert!(msg.contains("out of range"), "{msg}");
    let _ = sources;
}

#[test]
fn flows_render_through_the_generated_api() {
    all_pass(
        r#"
use std.math.{exp, cos}
use std.math.{sum}
use std.dsp.test.{impulse, energy}

const UNISON: U32 = 4

pub flow saw(f0: F32 at block) -> F32 at sample {
  let phase = wrap01(prev~(^phase) + (f0 / sample_rate()))
  (2.0 * phase) - 1.0
}

pub rt fn wrap01(x: F32) -> F32 {
  x - (F32.round_from(I32.trunc_sat_from(x)))
}

pub rt fn spread(i: U32, n: U32) -> F32 {
  (F32.round_from(i) / F32.round_from(n - 1)) - 0.5
}

pub flow unison(f0: F32 at block, detune: F32 at block) -> F32 at sample {
  let saws = par~ i in 0..<UNISON {
    saw~(f0 * (1.0 + (detune * spread(i, UNISON))))
  }
  sum(saws) * 0.25
}

pub flow resonator(x: F32 at sample, fc: F32 at block, bw: F32 at block) -> F32 at sample {
  let r  = exp(-(F32.PI * bw) / sample_rate())
  let w  = (2.0 * F32.PI * fc) / sample_rate()
  let b1 = 2.0 * r * cos(w)
  let b2 = r * r
  let y1 = prev~(^y)
  let y2 = prev~(y1)
  let y  = ((1.0 - r) * x) + (b1 * y1) - (b2 * y2)
  y
}

test "unison produces a signal in range" {
  let o = unison.render(unison.Params { f0: 110.0, detune: 0.01 }, 4800, 48000.0)
  let e = energy(o.out, 0, 4800)
  assert e > 0.0
  assert e < 4800.0
}

test "resonator rings then decays" {
  let o = resonator.render(resonator.Params { fc: 500.0, bw: 100.0 }, impulse(48000), 48000.0)
  assert energy(o.out, 0, 1000) > 0.0
  assert energy(o.out, 47000, 48000) < 1.0e-12
}

test "process runs block by block with reset" {
  var st = resonator.init(48000.0)
  var input: [F32; 8] = [0.0; 8]
  input[0] = 1.0
  var out: [F32; 8] = [0.0; 8]
  let p = resonator.Params { fc: 500.0, bw: 100.0 }
  resonator.process(inout st, p, input, inout out)
  let z: U32 = 0
  let one: U32 = 1
  assert out[z] > 0.0
  assert out[one] > 0.0
  resonator.reset(inout st)
  var silence: [F32; 8] = [0.0; 8]
  resonator.process(inout st, p, silence, inout out)
  assert out[z] == 0.0
}
"#,
    );
}

#[test]
fn interp_api_calls_functions_directly() {
    let (_, analyzed) = load("pub fn twice(x: I32) -> I32 { x * 2 }\n");
    let module = onsa_driver::lower_core(&analyzed).unwrap();
    // The interpreter runs on the stack of a command (R-05).
    onsa_diag::stack::run(|| {
        let interp = Interp::new(&module);
        let f = interp.fn_by_name("t.twice").expect("fn");
        let v = interp.call(f, vec![Value::I32(21)]).unwrap();
        assert_eq!(v.to_i128(), Some(42));
    });
}

// ---- the normalization keeps what the tests record (W8-03, part 1 2.8, C1) ----------------------

/// The records of the tests of `src` (of the file `path`) normalized and
/// not are the same ([`onsa_tests::normalized::compare`]); the tests compared.
fn compare_normalized(path: &str, src: &str) -> usize {
    let name = path.rsplit('/').next().expect("a file name");
    let input = onsa_driver::PackageInput::single_file(name, src);
    match onsa_diag::stack::run(|| onsa_tests::normalized::compare(path, input, false)) {
        Ok(Compared::Ran(n)) => n,
        Ok(found) => panic!("{path}: {found:?}"),
        Err(e) => panic!("{e}"),
    }
}

/// [`onsa_tests::normalized::cases`].
fn cases() -> Vec<onsa_tests::case::Case> {
    onsa_tests::normalized::cases(&onsa_tests::case::repo_root()).unwrap_or_else(|e| panic!("{e}"))
}

/// Compare the cases `pick` selects of `cases`; the cases and the tests
/// compared, and the cases whose check reports a diagnostic.
fn compare_cases(
    cases: &[onsa_tests::case::Case],
    pick: impl Fn(&onsa_tests::case::Case) -> bool,
) -> (usize, usize, usize) {
    let (mut compared, mut tests, mut checked, mut failures) = (0, 0, 0, Vec::new());
    for c in cases.iter().filter(|c| pick(c)) {
        let input = c.setup.as_ref().expect("read").input.clone();
        match onsa_diag::stack::run(|| onsa_tests::normalized::compare(&c.path, input, false)) {
            Ok(Compared::Ran(n)) => (compared, tests) = (compared + 1, tests + n),
            Ok(Compared::Checked) => checked += 1,
            Ok(found) => failures.push(format!("{}: {found:?}", c.path)),
            Err(e) => failures.push(e),
        }
    }
    assert!(failures.is_empty(), "{} cases differ:\n{}", failures.len(), failures.join("\n"));
    assert!(compared > 0 && tests > 0, "no case compared");
    (compared, tests, checked)
}

/// The Core normalized and the Core lowered without the stage run their
/// tests to the same records (W8-03, part 1 2.8): each test passes or fails
/// in both, with the same message at the same position. Every run: the
/// cases of the order of evaluation and a few others ([`onsa_tests::normalized::sampled`]).
#[test]
fn the_normalization_keeps_the_records_of_the_tests() {
    let cases = cases();
    // Each name of the list is a case still (a renamed one is never dropped silently).
    for n in onsa_tests::normalized::SAMPLED {
        assert_eq!(cases.iter().filter(|c| c.name == *n).count(), 1, "`{n}` of `SAMPLED`: one case of that name");
    }
    let (compared, tests, _) = compare_cases(&cases, onsa_tests::normalized::sampled);
    eprintln!("compared {compared} cases, {tests} tests");
}

/// [`the_normalization_keeps_the_records_of_the_tests`] over every case of
/// `mode = "test"` (C1, the net (a)).
#[test]
#[ignore = "heavy: every case of `mode = \"test\"` lowered and run twice; the gate item `heavy` runs it"]
fn heavy_the_normalization_keeps_the_records_of_every_case() {
    let (compared, tests, checked) = compare_cases(&cases(), |_| true);
    eprintln!("compared {compared} cases, {tests} tests; {checked} cases report a diagnostic at the check");
}

/// The first error of the normal form of the Core of `input` lowered by
/// the normalization of the default, if any (`normal_errors`, W8-03 C2).
fn first_normal_error(path: &str, input: onsa_driver::PackageInput) -> Result<Option<Broken>, String> {
    let mut loaded = onsa_driver::Loaded::from_input(input).map_err(|e| format!("{path}: {e}"))?;
    let analyzed =
        onsa_driver::analyze_loaded(&mut loaded).map_err(|e| format!("{path}: {}", e.render(&loaded.sources)))?;
    if !analyzed.diagnostics.is_empty() {
        return Ok(None);
    }
    match onsa_driver::lower_core(&analyzed) {
        Ok(m) => Ok(onsa_core::verify::normal_errors(&m).into_iter().next()),
        Err(onsa_driver::LowerError::Diagnostics(_)) => Ok(None),
        Err(e) => Err(format!("{path}: {}", e.render(&loaded.sources))),
    }
}

/// The cases `pick` selects of `cases` through the new normalization (C3a0:
/// its entry runs the normalization of the default, its Core verified in
/// the normal form): a case whose Core is broken there is one whose Core of
/// the default has an error of the normal form, the same first; any other
/// runs its tests to the records of the Core not normalized, and its Core
/// of the default has no such error. The cases compared and broken, and
/// the broken by rule, tree and what the message names.
fn compare_next(cases: &[onsa_tests::case::Case], pick: impl Fn(&onsa_tests::case::Case) -> bool) -> (usize, usize) {
    let (mut compared, mut broken, mut by, mut failures) = (0, 0, std::collections::BTreeMap::new(), Vec::new());
    for c in cases.iter().filter(|c| pick(c)) {
        let input = c.setup.as_ref().expect("read").input.clone();
        let found = onsa_diag::stack::run(|| {
            let first = first_normal_error(&c.path, input.clone())?;
            onsa_tests::normalized::compare(&c.path, input, true).map(|r| (r, first))
        });
        match found {
            Ok((Compared::Ran(_), None)) => compared += 1,
            Ok((Compared::Checked, _)) => {}
            Ok((Compared::Broken(e), Some(b))) if b.error == e => {
                broken += 1;
                *by.entry((e.rule.to_string(), b.unit, b.rhs, e.message.split(" in ").next().map(str::to_string)))
                    .or_insert(0) += 1;
            }
            Ok((r, first)) => failures.push(format!("{}: {r:?}, of the default {first:?}", c.path)),
            Err(e) => failures.push(e),
        }
    }
    assert!(failures.is_empty(), "{} cases differ:\n{}", failures.len(), failures.join("\n"));
    assert!(compared > 0, "no case compared");
    eprintln!("compared {compared} cases, broken {broken}: {by:?}");
    (compared, broken)
}

/// The nets above through the new normalization (W8-03 C3, [`compare_next`]):
/// the cases of [`onsa_tests::normalized::sampled`].
#[test]
fn the_next_normalization_keeps_the_records_of_the_tests() {
    compare_next(&cases(), onsa_tests::normalized::sampled);
}

/// [`the_next_normalization_keeps_the_records_of_the_tests`] over every case of `mode = "test"`.
#[test]
#[ignore = "heavy: every case of `mode = \"test\"` lowered three times; the gate item `heavy` runs it"]
fn heavy_the_next_normalization_keeps_the_records_of_every_case() {
    compare_next(&cases(), |_| true);
}

/// A reproduction input of the review (not a case): the forms of the order
/// of evaluation of R-93, with the edits that make it pass the checks
/// (E0020 at lines 27 and 28, E0309 at line 78).
#[test]
fn the_normalization_keeps_the_records_of_r93() {
    let path = "tests/review-phase1/parent/r93.onsa";
    let mut src = std::fs::read_to_string(onsa_tests::case::repo_root().join(path)).expect("r93");
    for (from, to) in [("  pub x: F32,\n  pub y: F32,", "  x: F32,\n  y: F32,"), ("let v = false", "let _ = false")] {
        assert_eq!(src.matches(from).count(), 1, "{path}: the text `{from}` to edit");
        src = src.replacen(from, to, 1);
    }
    assert!(compare_normalized(path, &src) > 0, "{path}: no test ran");
}

/// The elements of a literal at a destination keep their order (§3.5, the
/// H1 of the review of U7a2a): each of the 343 tuples of three of seven
/// elements (an index of an aggregate or of a scalar out of range, a
/// division by zero, a call, a call that panics, a literal), a test of one
/// source, normalized and not to the same records.
#[test]
fn the_normalization_keeps_the_order_of_the_elements_of_a_tuple() {
    // The text of each element and whether it is an aggregate.
    const KINDS: [(&str, bool); 7] = [
        ("ps[i]", true),
        ("ps[k]", true),
        ("xs[j]", false),
        ("(1 / z)", false),
        ("mkp(xs[l], 0)", true),
        ("pa(7)", false),
        ("5", false),
    ];
    let mut src = String::from(
        "pub struct P {\n  a: U32,\n  b: U32,\n}\n\nfn mkp(a: U32, b: U32) -> P {\n  P { a: a, b: b }\n}\n\nfn pa(v: U32) -> U32 {\n  if v == 7 { panic(\"pa\") }\n  v\n}\n",
    );
    let read = |n: usize, k: usize| if KINDS[k].1 { format!("t.{n}.a") } else { format!("t.{n}") };
    for n in 0..KINDS.len().pow(3) {
        let ks = [n / 49, n / 7 % 7, n % 7];
        let elems = ks.map(|k| KINDS[k].0).join(", ");
        let sum = (0..3).map(|e| read(e, ks[e])).collect::<Vec<_>>().join(" + ");
        src += &format!(
            "\ntest \"tuple {n}\" {{\n  let ps = [P {{ a: 1, b: 2 }}, P {{ a: 3, b: 4 }}]\n  let xs: [U32; 2] = [1, 2]\n  let (i, j, k, l, z): (U32, U32, U32, U32, U32) = (7, 8, 9, 6, 0)\n  let t = ({elems})\n  assert {sum} + ps[0].a + xs[0] + i + j + k + l + z == 0\n}}\n"
        );
    }
    assert_eq!(compare_normalized("tuples.onsa", &src), 343, "the tests");
}
