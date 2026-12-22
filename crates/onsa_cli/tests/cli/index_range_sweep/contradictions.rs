//! R-647 (§3.5, §9.2). A loop hides C until const evaluation. The same
//! source goes through both proofs, then the interpreter checks its values.
use super::{diagnostics, doc_of, run_texts, str_of, tests_of};
use std::fmt::Write as _;

const HEAD: &str = "fn num(n: U32) -> U32 {
  var a: U32 = 0
  for _ in 0 ..< n {
    a = a + 1
  }
  a
}
enum E { A, B }
const T: [U32; 4] = [10, 11, 12, 13]
const T2: [[U32; 4]; 2] = [[1, 2, 1, 2], [2, 1, 2, 1]]
";

type Condition = (&'static str, fn(u32, u32) -> bool);
const CONDITIONS: [Condition; 9] = [
    ("x < C", |x, k| x < k),
    ("x >= C", |x, k| x >= k),
    ("x > C", |x, k| x > k),
    ("x <= C", |x, k| x <= k),
    ("x == C", |x, k| x == k),
    ("x + 1 < C", |x, k| x + 1 < k),
    ("x < 2 && x > C", |x, k| x < 2 && x > k),
    ("x < C || x < 1", |x, k| x < k || x < 1),
    ("!(x < C)", |x, k| x >= k),
];

// At x = 1, with the condition G and the first arm selected by y = 0 or E.A.
// Err is an early exit from the function, by return or panic.
type Value = Result<u32, Option<u32>>;
fn shapes(g: bool, first: bool) -> [(&'static str, Value); 17] {
    let ret = Err(Some(77));
    let take = if g { Ok(2) } else { ret };
    let panic = if g { Ok(2) } else { Err(None) };
    let choose = if g { Ok(2) } else { Ok(1) };
    let skip = if g { ret } else { Ok(2) };
    let arm = |a| if first { a } else { Ok(1) };
    [
        ("if G { 2 } else { return 77 }", take),
        ("if G { return 77 } else { 2 }", skip),
        ("if G { 2 } else { panic(\"no\") }", panic),
        ("if G { 2 } else { 1 }", choose),
        ("if G { let w = 2\nw } else { 1 }", choose),
        ("if G { let t = T2[0]\nt[x & 3] } else { 1 }", choose),
        ("if G { let ys = T.slice(0, 2)\nys.len() } else { 1 }", choose),
        ("{ if G { return 77 }\n2 }", skip),
        ("{ if G {} else { return 77 }\nlet w = 2\nw }", take),
        ("match y { _ if G => 2, _ => 1 }", choose),
        ("match y { _ if G => { let w = 2\nw }, _ => 1 }", choose),
        ("match y { 0 => (if G { 2 } else { return 77 }), _ => 1 }", arm(take)),
        ("match y { 0 => (if G { 2 } else { panic(\"no\") }), _ => 1 }", arm(panic)),
        ("match y { 0 => { if G {} else { return 77 }\nlet w = 2\nw }, _ => 1 }", arm(take)),
        (
            "match e { E.A => { if G { return 77 }\n2 }, E.B => { if G { return 77 }\n1 } }",
            if g { ret } else { arm(Ok(2)) },
        ),
        ("match e { E.A => { if G { return 77 }\n2 }, E.B => 1 }", arm(skip)),
        ("if x < 3 { if G { 2 } else { return 77 } } else { 1 }", take),
    ]
}

fn uses(v: Value, g: bool, first: bool) -> [(&'static str, Value); 11] {
    let read = v.map(|i| 10 + i);
    [
        ("T[F]", read),
        ("let v = F\nT[v]", read),
        ("T[(F) - 1]", read.map(|t| t - 1)),
        ("let v = (F) + 1\nT[v]", read.map(|t| t + 1)),
        ("if x < (F) { T[x] } else { 0 }", v.map(|i| if i > 1 { 11 } else { 0 })),
        ("let v = if x >= 1 { F } else { 0 }\nT[v]", read),
        ("let v = match y { 0 => (F), _ => 0 }\nT[v]", if first { read } else { Ok(10) }),
        ("let n = F\nvar r: U32 = 0\nfor k in 0 ..< n { r = r + T[k] }\nr", v.map(|i| if i == 1 { 10 } else { 21 })),
        (
            "var r: U32 = 0\nfor _ in 0 ..< 2 { if G { break }\nr = r + T[F] }\nr",
            if g { Ok(0) } else { read.map(|t| t * 2) },
        ),
        ("var r: U32 = 0\nwhile G { r = T[F]\nbreak }\nr", if g { read } else { Ok(0) }),
        ("let v = F\nT[x] + T[x - 1] + v", v.map(|i| 21 + i)),
    ]
}

fn sweep((guard, eval): Condition, k: u32) {
    let mut text = format!("{HEAD}const C: U32 = num({k})\n");
    let mut calls = Vec::new();
    let g = eval(1, k);
    for (y, e) in ["A", "B"].into_iter().enumerate() {
        for (i, (shape, v)) in shapes(g, y == 0).into_iter().enumerate() {
            for (j, (usage, result)) in uses(v, g, y == 0).into_iter().enumerate() {
                let name = format!("f{i}_{j}");
                if y == 0 {
                    let body = usage.replace('F', shape).replace('G', guard);
                    writeln!(text, "fn {name}(x: U32, y: U32, e: E) -> U32 {{\nif x >= 3 {{ return 0 }}\n{body}\n}}")
                        .unwrap();
                }
                let call = format!("{name}(1, {y}, E.{e})");
                let want = result.map_or_else(|exit| exit, Some);
                let stmt = match want {
                    Some(n) => format!("assert {call} == {n}"),
                    None => format!("let _ = {call}"),
                };
                writeln!(text, "test \"{name}_{y}\" {{\n{stmt}\n}}").unwrap();
                calls.push((format!("{name}_{y}"), want));
            }
        }
    }
    let out = run_texts(&["test", "--json"], &text);
    let label = format!("{guard}, C = {k}");
    assert_eq!(out.code, i32::from(calls.iter().any(|c| c.1.is_none())), "{label}: {}", out.stderr);
    let doc = doc_of(&out);
    assert!(diagnostics(&doc).is_empty(), "{label}: {:?}", diagnostics(&doc).first());
    let records = tests_of(&doc);
    assert_eq!(records.len(), calls.len());
    for (name, want) in calls {
        let rec = records.iter().find(|r| str_of(r, "name") == name).expect("test ran");
        match want {
            Some(n) => assert_eq!(str_of(rec, "status"), "ok", "{label}: {name} expected {n}: {rec}"),
            None => assert_eq!(rec["failure"]["kind"], "panic", "{label}: {name}: {rec}"),
        }
    }
}

#[test]
fn joins_across_const_evaluation() {
    for k in [0, 3] {
        sweep(CONDITIONS[0], k);
    }
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_joins_across_const_evaluation() {
    for cond in CONDITIONS {
        for k in 0..=5 {
            sweep(cond, k);
        }
    }
}
