//! The errors of a name in a pair of parentheses, and what the parentheses do not change (W8-23; S-1314, S-1315,
//! S-1316; §3.1, §18.1): the text of the candidates of the errors in a pair of parentheses, as the decisions write
//! them, and the text of a failed `assert` that has parentheses. The texts are written by hand from the decisions
//! (S-1316 (b): "当てた後に括弧が名前の経路を書く位置に来る候補は括弧も除く", "括弧の中だけを直す候補は括弧を残す"), not
//! taken from an output. The cases of `tests/spec` check the codes and the contract of the candidates; the full text a
//! candidate leaves is not written in a case (it is the copy `.fixK` of the implementation), so what a candidate
//! writes is checked here: one line of the body of a function, after the candidate is applied.
//!
//! The forms are in two tests: the forms without the parentheses (the controls: the same candidates today, as the
//! parenthesized forms have to give them) and the parenthesized forms, which wait for W8-23.

use serde_json::Value;

use super::redundant_parens::{applied, run};

/// The declarations the forms use.
const PRELUDE: &str = "\
pub struct P {
  a: I32,
}

impl P {
  pub fn new(v: I32) -> P {
    P { a: v }
  }

  pub fn get(self) -> I32 {
    self.a
  }
}

pub enum E {
  A,
  B(I32),
}

pub struct Wrap[T] {
  v: T,
}

impl[T] Wrap[T] {
  pub const TAG: U32 = 1

  pub fn new(v: T) -> Wrap[T] {
    Wrap { v: v }
  }
}

pub fn inc(x: I32) -> I32 {
  x + 1
}

pub fn idf[T](x: T) -> T {
  x
}

pub fn count[const N: U32]() -> U32 {
  N
}

pub rt fn g(v: F32) -> F32 {
  v
}
";

/// A form: the head of a function that has the line as its body, the line, the code of the error on the line, and
/// the line that each candidate leaves (the number of the candidates is their count).
struct Form {
    head: &'static str,
    line: &'static str,
    code: &'static str,
    leaves: &'static [&'static str],
}

const fn form(head: &'static str, line: &'static str, code: &'static str, leaves: &'static [&'static str]) -> Form {
    Form { head, line, code, leaves }
}

/// The lines the candidates of `f` leave: the diagnostics of the code on the line of the body, each with its
/// candidates applied, in the order of the output.
fn candidates(f: &Form) -> Result<Vec<String>, String> {
    let top = format!("{PRELUDE}\n{} {{\n", f.head);
    let at = top.matches('\n').count() as u64 + 1;
    let text = format!("{top}  {}\n}}\n", f.line);
    let (_, out) = run("check --json", "t.onsa", &text);
    let doc: Value = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {out}"));
    let diagnostics = doc["diagnostics"].as_array().expect("diagnostics");
    let here: Vec<&Value> =
        (diagnostics.iter()).filter(|d| d["code"] == f.code && d["span"]["line"].as_u64() == Some(at)).collect();
    if here.len() != 1 {
        let codes: Vec<&Value> = diagnostics.iter().map(|d| &d["code"]).collect();
        return Err(format!("{} diagnostics of {} on the line (all the codes: {codes:?})", here.len(), f.code));
    }
    let fixes = here[0]["fixes"].as_array().map_or(&[][..], Vec::as_slice);
    Ok(fixes
        .iter()
        .map(|x| applied(&text, x).lines().nth(at as usize - 1).expect("the line").trim().to_string())
        .collect())
}

fn check(forms: &[Form]) {
    let wrong: Vec<String> = (forms.iter())
        .filter_map(|f| {
            let got = candidates(f);
            (got.as_deref().map(|g| g.iter().map(String::as_str).collect::<Vec<_>>()) != Ok(f.leaves.to_vec()))
                .then(|| format!("`{}` ({}): {got:?}, expected {:?}", f.line, f.code, f.leaves))
        })
        .collect();
    assert!(wrong.is_empty(), "{} of {} forms differ:\n{}", wrong.len(), forms.len(), wrong.join("\n"));
}

const FN: &str = "pub fn t() -> I32";
const FLOW: &str = "pub flow t(x: F32 at sample) -> F32 at sample";

/// The forms without the parentheses (§6.1, §4.5, §15.1): the candidates they have today and keep.
#[test]
fn the_candidates_of_the_forms_without_parentheses() {
    check(&[
        form(FN, "inc.(1)", "E0020", &["inc(1)"]),
        form("pub fn t() -> P", "P.new.(1)", "E0020", &["P.new(1)"]),
        form("pub fn t() -> E", "E.B.(1)", "E0020", &["E.B(1)"]),
        form("pub fn t() -> U8", "idf::[U8].(1)", "E0020", &["idf::[U8](1)"]),
        form("pub fn t() -> Option[I32]", "Some.(1)", "E0020", &["Some(1)"]),
        form(FLOW, "g.(x)", "E0806", &["g(x)"]),
        form("pub fn t() -> Wrap[U8]", "Wrap[U8].new(5)", "E0020", &["Wrap::[U8].new(5)"]),
        form("pub fn t() -> U32", "Wrap[U8].TAG", "E0020", &["Wrap::[U8].TAG"]),
        form("pub fn t() -> U32", "count[3]()", "E0020", &["count::[3]()"]),
        form("pub fn t(p: P) -> I32", "P.get(p)", "E0308", &["p.get()"]),
        form(
            "pub fn t(c: Bool, p: P, q: P) -> I32",
            "P.get(if c { p } else { q })",
            "E0308",
            &["(if c { p } else { q }).get()"],
        ),
        form("pub fn t() -> fn(U8) -> U8", "let h = idf[U8]", "E0020", &["let h = idf::[U8]"]),
        form("pub fn t() -> U8", "idf[U8].(1)", "E0020", &[]),
    ]);
}

/// A name in a pair of parentheses has the candidates of the name without them, and a pair that the candidate
/// would leave in a place that writes a path of names goes with the name; a pair that holds only what the candidate
/// writes stays (S-1316 (b), S-1315, §3.1).
#[test]
fn the_candidates_of_the_forms_in_parentheses() {
    check(&[
        // An item called with `.(`: the call is written `f(x)` and the pair is taken out.
        form(FN, "(inc).(1)", "E0020", &["inc(1)"]),
        form("pub fn t() -> P", "(P.new).(1)", "E0020", &["P.new(1)"]),
        form("pub fn t() -> E", "(E.B).(1)", "E0020", &["E.B(1)"]),
        form("pub fn t() -> U8", "(idf::[U8]).(1)", "E0020", &["idf::[U8](1)"]),
        form("pub fn t() -> Option[I32]", "(Some).(1)", "E0020", &["Some(1)"]),
        form("pub fn t(y: F32) -> F64", "(F64.round_from).(y)", "E0020", &["F64.round_from(y)"]),
        form(FLOW, "(g).(x)", "E0806", &["g(x)"]),
        // The type arguments of another language after a name in a pair: `::` before the `[`, and the pair is
        // taken out because `(Wrap)::[U8]` is an error of the syntax stage.
        form("pub fn t() -> Wrap[U8]", "(Wrap)[U8].new(5)", "E0020", &["Wrap::[U8].new(5)"]),
        form("pub fn t() -> fn(U8) -> U8", "let h = (idf)[U8]", "E0020", &["let h = idf::[U8]"]),
        // The type arguments inside a pair: `::` inside it, and the pair stays.
        form("pub fn t() -> Wrap[U8]", "(Wrap[U8]).new(5)", "E0020", &["(Wrap::[U8]).new(5)"]),
        form("pub fn t() -> U32", "(Wrap[U8]).TAG", "E0020", &["(Wrap::[U8]).TAG"]),
        // A pair in the type arguments: the candidate writes `::` before the `[`, and the pair stays.
        form("pub fn t() -> U32", "count[(3)]()", "E0020", &["count::[(3)]()"]),
        form("pub fn t() -> U8", "idf[(U8)](1)", "E0020", &["idf::[(U8)](1)"]),
        // A method called on a type in a pair: the candidate calls it on the first argument, in the pair of the receiver.
        form("pub fn t(p: P) -> I32", "(P).get(p)", "E0308", &["(p).get()"]),
        // A first argument in a pair takes `.` as it is, whatever is in it (§3.1).
        form(
            "pub fn t(c: Bool, p: P, q: P) -> I32",
            "P.get((if c { p } else { q }))",
            "E0308",
            &["(if c { p } else { q }).get()"],
        ),
        // The type arguments after an item, with no candidate without the pair: none with it.
        form("pub fn t() -> U8", "(idf)[U8].(1)", "E0020", &[]),
    ]);
}

/// The range and the text (`found`) of the error of a chain of names with a name in parentheses are those of the
/// chain as written, from the node of its last name (W8-23 U2, S-1316: not from the first name to the last, which
/// would cross a parenthesis, `Int).checked_add`), and the candidates that take a qualifier off or write a `-`
/// before a type take or keep its parentheses whole (`(Option).None` is `None`, `(F32).MIN` is `-(F32).MAX`).
#[test]
fn a_chain_with_a_name_in_parentheses_is_reported_as_written() {
    let text = "pub fn f() -> I32 {\n  (Int).checked_add(1, 2)\n}\n\npub fn g() -> F32 {\n  ((F32)).MIN + 1.0\n}\n\n\
                pub fn h() -> I32 {\n  (Option).None\n  1\n}\n";
    let (_, out) = run("check --json", "t.onsa", text);
    let doc: Value = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {out}"));
    let got: Vec<(String, u64, u64, String, Vec<String>)> =
        (doc["diagnostics"].as_array().expect("diagnostics").iter())
            .map(|d| {
                let line = d["span"]["line"].as_u64().expect("a line");
                let fixed = d["fixes"].as_array().map_or(&[][..], Vec::as_slice).iter();
                let fixed =
                    fixed.map(|x| applied(text, x).lines().nth(line as usize - 1).expect("the line").trim().into());
                let found = d["found"].as_str().unwrap_or_default().to_string();
                (
                    d["code"].as_str().expect("a code").into(),
                    line,
                    d["span"]["col"].as_u64().expect("a column"),
                    found,
                    fixed.collect(),
                )
            })
            .collect();
    let want = |code: &str, line, col, found: &str, fixed: &[&str]| {
        (code.to_string(), line, col, found.to_string(), fixed.iter().map(|f| f.to_string()).collect::<Vec<_>>())
    };
    assert_eq!(
        got,
        [
            want("E0308", 2, 3, "(Int).checked_add", &[]),
            want("E0302", 6, 11, "MIN", &["-((F32)).MAX + 1.0"]),
            want("E0302", 10, 12, "None", &["None"]),
        ]
    );
}

/// The text of a failed `assert` is its source, parentheses included (§18.1: `message` is `assert <the source>`),
/// the same in the Core of `dump --core`, and the values of its two sides are shown (S-1261) through the outer
/// parentheses: the parentheses of an expression are not read away from the text of an `assert`.
#[test]
fn an_assert_keeps_the_parentheses_of_its_source() {
    let forms = [
        ("assert (x > 0)", true),
        ("assert ((x > 0))", true),
        ("assert (x) > 0", true),
        ("assert x > (0)", true),
        ("assert x > 0", true),
        ("assert (x == 0 && x > 0)", false),
    ];
    let mut text = String::from("pub fn zero() -> I32 {\n  0\n}\n");
    for (k, (line, _)) in forms.iter().enumerate() {
        text.push_str(&format!("\ntest \"t{k}\" {{\n  let x = zero()\n  {line}\n}}\n"));
    }
    let (_, out) = run("test --json", "t.onsa", &text);
    let doc: Value = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {out}"));
    let tests = doc["tests"].as_array().expect("tests");
    let (_, core) = run("dump --core", "t.onsa", &text);
    for (k, (line, shows)) in forms.iter().enumerate() {
        let name = format!("t{k}");
        let t = tests.iter().find(|t| t["name"] == name.as_str()).unwrap_or_else(|| panic!("no result of {name}"));
        assert_eq!(t["status"], "failed", "{line}");
        assert_eq!(t["failure"]["kind"], "assert", "{line}");
        assert_eq!(t["failure"]["message"], *line, "{line}");
        if *shows {
            assert_eq!(
                (&t["failure"]["left"], &t["failure"]["right"]),
                (&Value::from("0"), &Value::from("0")),
                "{line}"
            );
        }
        let panic = format!("panic(\"{line}\"");
        assert!(core.contains(&panic), "the Core of `dump --core` has no `{panic}`:\n{core}");
    }
}
