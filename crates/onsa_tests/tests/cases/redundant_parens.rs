//! The net of the redundant parentheses (R-570; §0.5.1 P2, §3.1, `spec/tools.md` §3.3): a pair of parentheses that
//! only groups, put around an expression of a case, changes nothing of `check --json` (the codes, the messages, the
//! notes, the candidates by their texts applied), the results of `test` and the Core of `dump --core`, but for what the
//! parentheses alone change (the parentheses in the texts, the columns, the underlines). The sites are those of the
//! break side's sweep (`target/notes/227/paren/lib/sites.py`), found on the CST: one in [`ONE_IN`] single-file cases
//! from [`SEED`], [`PER_GROUP`] sites of each group (family, kind, class of the expression) of them, and [`ROOTS`];
//! but [`LEFT_OUT`]. The runs are in this process on texts ([`onsa_tests::serve::answer`]).

use std::collections::BTreeMap;

use onsa_syntax::cst::{Cst, NodeId, NodeKind as K};
use onsa_syntax::token::TokenKind as T;
use onsa_tests::serve::{Request, answer};
use serde_json::Value;

const SEED: u64 = 570;
/// One in this many single-file cases is drawn (of about 4,400, about 110).
const ONE_IN: u64 = 40;
/// The sites drawn of each group.
const PER_GROUP: usize = 2;

/// The sites the sweep found a difference at, kept by R-570 (`target/notes/227/paren/facts.md`): the case, the
/// family of the site, the start of the text of the expression put in parentheses, and the root.
const ROOTS: &[(&str, &str, &str, &str)] = &[
    ("tests/spec/flow_semantics/delay_receiver_values.onsa", "let", "par~ i in 0 ..< 2 { prev~(x *", "B"),
    ("tests/spec/values/view_tail_mixed_planar.onsa", "repeat", "8", "C"),
    ("tests/spec/values/wild_match_run.onsa", "armbody", "{\n      if n == 3 {", "D"),
    ("tests/spec/negative/binding_static_affine_type_plain.onsa", "let", "(None, 1)", "E"),
    ("tests/spec/effects/closure_scope_rt_value_call_kept.onsa", "let", "fn(y: U32)", "F"),
    ("tests/spec/negative/flow_affine_alloc_order_e0805.onsa", "arg", "mkbuf()", "G"),
    ("tests/spec/flow_clock/e0815_event_delay_candidates_clean.onsa", "arg", "m.note + bend", "H4"),
    ("tests/spec/negative/param_value_type_mismatch.onsa", "prefix", "60", "H5"),
    ("tests/spec/fixes/e0801_callee_no_candidate.onsa", "recv", "b", "H6"),
    ("tests/spec/fixes/e0401_lambda_move_mark.onsa", "arg", "fn(e: Low)", "H7"),
];

/// A site drawn: its family and kind (`sites.py`), the CST kind of the expression, its bytes, and whether the
/// expression is a name path (`a`, `a.b`, `a[T]`), is in the callee of a call, and starts its line.
#[derive(Clone, Debug)]
struct Site {
    family: &'static str,
    sub: &'static str,
    kind: K,
    at: (usize, usize),
    name_path: bool,
    in_callee: bool,
    line_head: bool,
}

type Left = (&'static str, fn(&Site) -> bool);

/// The sites left out of the draw: the forms of the gaps not decided (R-570 3; remove a row when it is decided), and
/// one whose parentheses change the text a candidate is of.
const LEFT_OUT: &[Left] = &[
    // S-1314: a type, a namespace, a module or a flow named in parentheses before `.` (`(F32).round_from(x)`).
    ("S-1314", |s| s.family == "recv" && s.name_path),
    // S-1315, S-1316: a callee in parentheses or a part of it (`(f).(x)`, `(idf)[U8](1)`, `count[(k)]()`), and a
    // name path with `[…]` (`(parse)[I32]`, `ops[(I32)]`).
    ("S-1315", |s| s.in_callee || (matches!(s.family, "indexbase" | "index") && s.name_path)),
    // §2.5, §6.1: the E0418 of `1` before a line `-b` has the candidate that joins the `-` to it (S-127), and none
    // before `(-b)`, whose line starts with no operator.
    ("§2.5", |s| s.line_head && s.kind == K::PrefixExpr),
];

/// Whether `k` is an expression.
#[rustfmt::skip]
fn expr(k: K) -> bool {
    use K::*;
    matches!(k, Literal | HoleExpr | PathExpr | ParenExpr | TupleExpr | ArrayExpr | RepeatExpr | Block
        | IfExpr | MatchExpr | ClosureExpr | HandleExpr | UnsafeExpr | ParExpr | MoveExpr | BinaryExpr | RangeExpr
        | CastExpr | AtExpr | FeedbackExpr | PrefixExpr | CallExpr | FieldExpr | TupleIndexExpr | TypeArgsExpr
        | IndexExpr | TryExpr | StructLit)
}

/// Whether `k` binds as a postfix does (§3.1): the operand of an operator takes it with no parentheses.
#[rustfmt::skip]
fn atomic(k: K) -> bool {
    use K::*;
    matches!(k, Literal | PathExpr | ParenExpr | TupleExpr | ArrayExpr | RepeatExpr | CallExpr
        | FieldExpr | TupleIndexExpr | TypeArgsExpr | IndexExpr | TryExpr | HoleExpr | StructLit)
}

fn blocklike(k: K) -> bool {
    matches!(k, K::Block | K::IfExpr | K::MatchExpr | K::ClosureExpr | K::HandleExpr | K::UnsafeExpr | K::ParExpr)
}

/// The class of the expression `k` in a group of the draw.
fn class(k: K) -> &'static str {
    match k {
        K::ClosureExpr => "closure",
        _ if blocklike(k) => "block",
        K::ArrayExpr | K::TupleExpr | K::StructLit | K::RepeatExpr => "aggr",
        K::CallExpr => "call",
        K::PathExpr | K::Literal | K::HoleExpr => "atom",
        _ => "other",
    }
}

fn has(cst: &Cst, n: NodeId, t: T) -> bool {
    cst.child_tokens(n).any(|x| cst.token(x).kind == t)
}

/// The callee of the call `call` (`sites.py`): called with `.(`, a path, a name, a method, or another.
fn callee_sub(cst: &Cst, call: NodeId, src: &str) -> &'static str {
    let Some(c) = cst.child_nodes(call).next() else { return "other" };
    match (has(cst, call, T::Dot), has(cst, call, T::Tilde), cst.kind(c)) {
        (true, _, _) => "value",
        (_, false, K::PathExpr) if cst.span(c).text_in(src).contains('.') => "path",
        (_, false, K::PathExpr) => "name",
        (_, true, K::PathExpr) => "name~",
        (_, _, K::FieldExpr) => "method",
        _ => "other",
    }
}

/// The family and its kind of the expression `n` in its place, none where no redundant parentheses go
/// (`sites.py`, the places of `spec/tools.md` §3.3).
fn family(cst: &Cst, n: NodeId, src: &str) -> Option<(&'static str, &'static str)> {
    let p = cst.parent(n)?;
    let ex: Vec<NodeId> = cst.child_nodes(p).filter(|&c| expr(cst.kind(c))).collect();
    let idx = ex.iter().position(|&c| c == n)?;
    let (first, last, k) = (idx == 0, idx + 1 == ex.len(), cst.kind(n));
    let operand = |f: &'static str| atomic(k).then_some((f, ""));
    let plain = |f: &'static str| Some((f, ""));
    match cst.kind(p) {
        K::Arg if has(cst, p, T::KwInout) || has(cst, p, T::KwMove) => None,
        K::Arg => {
            let call = cst.parent(p).filter(|&l| cst.kind(l) == K::ArgList).and_then(|l| cst.parent(l));
            Some(("arg", call.filter(|&c| cst.kind(c) == K::CallExpr).map_or("other", |c| callee_sub(cst, c, src))))
        }
        K::LetStmt if last => plain("let"),
        K::VarStmt if last => plain("var"),
        K::Const if last => plain("const"),
        K::FieldDefault => plain("fielddefault"),
        K::AssignStmt if idx == 1 => plain("assign"),
        K::ArrayExpr => plain("array"),
        K::TupleExpr => plain("tuple"),
        K::RepeatExpr => Some(("repeat", if first { "val" } else { "len" })),
        K::ReturnStmt => plain("return"),
        K::BreakStmt => plain("break"),
        K::IfExpr if first => plain("ifhead"),
        K::WhileStmt if first => plain("whilehead"),
        K::MatchExpr if first => plain("matchhead"),
        K::ForStmt if has(cst, p, T::KwMove) || k == K::RangeExpr || idx + 2 != ex.len() => None,
        K::ForStmt => plain("forhead"),
        K::AssertStmt => plain("assert"),
        K::ExprStmt => plain("stmt"),
        K::FieldExpr if first => {
            let gp = cst.parent(p).filter(|&g| cst.kind(g) == K::CallExpr);
            let method = gp.is_some_and(|g| cst.child_nodes(g).next() == Some(p));
            atomic(k).then_some(("recv", if method { "method" } else { "field" }))
        }
        K::TupleIndexExpr if first => operand("tupidx"),
        K::CallExpr if first && has(cst, p, T::Dot) => operand("valcallee"),
        K::TryExpr => operand("try"),
        K::IndexExpr if first => operand("indexbase"),
        K::IndexExpr => plain("index"),
        K::StructLitField if last => plain("structfield"),
        K::BinaryExpr => operand("binop"),
        K::PrefixExpr => operand("prefix"),
        K::CastExpr | K::AtExpr if first => operand("cast"),
        K::MoveExpr => operand("moveop"),
        K::RangeExpr if matches!(k, K::RangeExpr | K::CastExpr | K::AtExpr) || blocklike(k) => None,
        K::RangeExpr => plain("rangeend"),
        K::MatchArm => plain(if last { "armbody" } else { "armguard" }),
        K::ParenExpr => plain("paren"),
        K::ArrayType => plain("arrlen"),
        K::ConstArg => plain("constarg"),
        _ => None,
    }
}

/// Whether `n` is a name path: a name, a field of one, or one with `[…]` or `::[…]` after it.
fn name_path(cst: &Cst, n: NodeId) -> bool {
    match cst.kind(n) {
        K::PathExpr => true,
        K::FieldExpr | K::IndexExpr | K::TypeArgsExpr => cst.child_nodes(n).next().is_some_and(|b| name_path(cst, b)),
        _ => false,
    }
}

/// Whether `n` is the callee of a call or in it, through the bases and the `[…]` of the callee.
fn in_callee(cst: &Cst, mut n: NodeId) -> bool {
    while let Some(p) = cst.parent(n) {
        match cst.kind(p) {
            K::CallExpr => return cst.child_nodes(p).next() == Some(n),
            K::IndexExpr | K::TypeArgsExpr => n = p,
            K::FieldExpr if cst.child_nodes(p).next() == Some(n) => n = p,
            _ => return false,
        }
    }
    false
}

/// Every site of the text `src`, none where it has a syntax error.
fn sites(src: &str) -> Vec<Site> {
    let parsed = onsa_syntax::parse(onsa_diag::FileId(0), src);
    if parsed.syntax_errors() {
        return Vec::new();
    }
    let cst = &parsed.cst;
    let (mut out, mut stack) = (Vec::new(), vec![cst.root()]);
    while let Some(n) = stack.pop() {
        stack.extend(cst.child_nodes(n));
        let Some((family, sub)) = expr(cst.kind(n)).then(|| family(cst, n, src)).flatten() else { continue };
        let span = cst.span(n);
        if span.start < span.end {
            let (name_path, in_callee) = (name_path(cst, n), in_callee(cst, n));
            let at = (span.start as usize, span.end as usize);
            let line_head = src[..at.0].rsplit('\n').next().is_some_and(|l| l.trim().is_empty());
            out.push(Site { family, sub, kind: cst.kind(n), at, name_path, in_callee, line_head });
        }
    }
    out.sort_by_key(|s| s.at);
    out
}

/// splitmix64 of `x`.
fn mix(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// A number of the text `s` from [`SEED`].
fn hash(s: &str) -> u64 {
    s.bytes().fold(mix(SEED), |h, b| mix(h ^ u64::from(b)))
}

/// A case drawn: its path, its text, and whether `test` runs its tests.
struct File {
    path: String,
    text: String,
    test: bool,
}

/// The cases drawn, and the copies to compare: [`PER_GROUP`] sites of each group of the sites of the cases (the
/// family, its kind, the class of the expression), and the sites of [`ROOTS`]; each the index of its case and the site.
fn draw() -> (Vec<File>, Vec<(usize, Site)>) {
    let roots: Vec<&str> = ROOTS.iter().map(|r| r.0).collect();
    let keep = |p: &str| hash(p) % ONE_IN == 0 || roots.contains(&p);
    let (cases, errors) = onsa_tests::case::collect_files(&onsa_tests::case::repo_root(), &keep);
    assert!(errors.is_empty(), "{errors:?}");
    let files: Vec<File> = (cases.into_iter())
        .filter_map(|c| {
            let setup = c.setup.ok()?;
            let ([file], mode) = (setup.input.files.as_slice(), setup.test.mode) else { return None };
            let (text, test) = (file.text.clone(), mode == onsa_tests::Mode::Test);
            (mode != onsa_tests::Mode::None).then_some(File { path: c.path, text, test })
        })
        .collect();
    let sites = onsa_tests::single_files::on_stacks(files.len(), |i| sites(&files[i].text));
    let (mut out, mut groups) = (Vec::new(), BTreeMap::<_, Vec<(usize, Site)>>::new());
    for (i, (f, sites)) in files.iter().zip(sites).enumerate() {
        for s in sites {
            let text = &f.text[s.at.0..s.at.1];
            if ROOTS.iter().any(|r| r.0 == f.path && r.1 == s.family && text.starts_with(r.2)) {
                out.push((i, s));
            } else if !roots.contains(&f.path.as_str()) && !LEFT_OUT.iter().any(|(_, left)| left(&s)) {
                groups.entry((s.family, s.sub, class(s.kind))).or_default().push((i, s));
            }
        }
    }
    for r in ROOTS {
        assert!(out.iter().any(|(i, _)| files[*i].path == r.0), "the root {} at {}: no site", r.3, r.0);
    }
    for (key, list) in groups {
        let (first, n) = (hash(&format!("{key:?}")) as usize, list.len());
        out.extend((0..PER_GROUP.min(n)).map(|k| list[(first + k * n / PER_GROUP) % n].clone()));
    }
    (files, out)
}

/// What a command of `onsa` ends with on the file `name` of the text `text`: its exit code and standard output.
pub(super) fn run(words: &str, name: &str, text: &str) -> (u8, String) {
    let a = answer(&Request { words: words.into(), files: vec![(name.into(), text.as_bytes().to_vec())] });
    (a.code, String::from_utf8_lossy(&a.out).into_owned())
}

fn strip(s: &str) -> String {
    s.replace(['(', ')'], "")
}

/// The byte of the line and the column (of characters) `span` gives in `text`.
fn offset(text: &str, line: u64, col: u64) -> usize {
    let start = text.split_inclusive('\n').take(line as usize - 1).map(str::len).sum::<usize>();
    text[start..].char_indices().nth(col as usize - 1).map_or(text.len(), |(i, _)| start + i)
}

/// `text` with the edits of the candidate `fix` applied.
pub(super) fn applied(text: &str, fix: &Value) -> String {
    let n = |s: &Value, k: &str| s[k].as_u64().expect("a number");
    let mut edits: Vec<(usize, usize, &str)> = (fix["edits"].as_array().expect("edits").iter())
        .map(|e| {
            let s = &e["span"];
            let (a, b) = (offset(text, n(s, "line"), n(s, "col")), offset(text, n(s, "end_line"), n(s, "end_col")));
            (a, b, e["replace"].as_str().expect("a text"))
        })
        .collect();
    edits.sort();
    let mut out = text.to_string();
    for (a, b, r) in edits.into_iter().rev() {
        out.replace_range(a..b, r);
    }
    out
}

/// `v` with no parentheses in its texts, a span as its lines, a candidate as its text applied to `text` (the parentheses
/// of the text taken out) and whether the whole text read with the candidate applied has an error of the syntax stage: a
/// candidate that leaves `(inc(1)` in the copy where the original leaves `inc(1)` is the same text once the parentheses
/// are taken out, and not the same candidate.
fn norm(v: &Value, text: &str) -> Value {
    match v {
        Value::String(s) => Value::String(strip(s)),
        Value::Array(xs) => Value::Array(xs.iter().map(|x| norm(x, text)).collect()),
        Value::Object(m) if m.contains_key("end_line") => Value::Array(vec![m["line"].clone(), m["end_line"].clone()]),
        Value::Object(m) if m.contains_key("edits") => {
            let full = applied(text, v);
            let syntax = onsa_syntax::parse(onsa_diag::FileId(0), &full).syntax_errors();
            serde_json::json!({"title": norm(&m["title"], text), "applied": strip(&full), "syntax": syntax})
        }
        Value::Object(m) => Value::Object(m.iter().map(|(k, x)| (k.clone(), norm(x, text))).collect()),
        x => x.clone(),
    }
}

/// The output `s` of a command that ended with `code`, its columns taken off (`:line:col`) and the parentheses of a
/// line with the text of an `assert` (§11.8); of a failure (or `all`), its lines that quote no source, with none.
fn text_norm(code: u8, s: &str, all: bool) -> String {
    let lines = columns_off(s);
    let lines = lines.lines().map(|l| if l.contains("\"assert ") { strip(l) } else { l.to_string() });
    if code == 0 && !all {
        return lines.collect::<Vec<_>>().join("\n");
    }
    strip(&lines.filter(|l| !l.starts_with([' ', '\t']) && !l.trim().is_empty()).collect::<Vec<_>>().join("\n"))
}

/// `s` with the column of each `:<line>:<col>` taken off.
fn columns_off(s: &str) -> String {
    let parts: Vec<&str> = s.split(':').collect();
    let mut out = parts[0].to_string();
    for (w, p) in parts.iter().enumerate().skip(1) {
        let line = w >= 2 && !parts[w - 1].is_empty() && parts[w - 1].bytes().all(|c| c.is_ascii_digit());
        out.push(':');
        out.push_str(if line { p.trim_start_matches(|c: char| c.is_ascii_digit()) } else { p });
    }
    out
}

/// The outputs of the case `text` compared: those of `check --json`, and with no diagnostic those of `dump
/// --core` and (of `test`) of `test` with no line of a failure's detail.
fn outputs(name: &str, text: &str, test: bool) -> Vec<(u8, Value)> {
    let (code, out) = run("check --json", name, text);
    let doc: Value = serde_json::from_str(&out).unwrap_or(Value::String(strip(&out)));
    let mut all = vec![(code, norm(&doc["diagnostics"], text))];
    if code == 0 {
        let (c, core) = run("dump --core", name, text);
        all.push((c, Value::String(text_norm(c, &core, false))));
        if test {
            let (c, out) = run("test", name, text);
            all.push((c, Value::String(text_norm(c, &out, true))));
        }
    }
    all
}

/// A pair of redundant parentheses changes no diagnostic, no result of `test` and no Core (R-570).
#[test]
fn redundant_parentheses_change_nothing() {
    let started = std::time::Instant::now();
    let (files, copies) = draw();
    let name = |f: &File| f.path.rsplit('/').next().expect("a name").to_string();
    let used: Vec<usize> = copies.iter().map(|c| c.0).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
    let base = onsa_tests::single_files::on_stacks(used.len(), |k| {
        let f = &files[used[k]];
        outputs(&name(f), &f.text, f.test)
    });
    let base: BTreeMap<usize, Vec<(u8, Value)>> = used.into_iter().zip(base).collect();
    let found = onsa_tests::single_files::on_stacks(copies.len(), |k| {
        let (f, s) = (&files[copies[k].0], &copies[k].1);
        let (before, inner, after) = (&f.text[..s.at.0], &f.text[s.at.0..s.at.1], &f.text[s.at.1..]);
        let copy = format!("{before}({inner}){after}");
        if onsa_syntax::parse(onsa_diag::FileId(0), &copy).syntax_errors() {
            return None;
        }
        let got = outputs(&name(f), &copy, f.test);
        let line = before.matches('\n').count() + 1;
        let theirs = &base[&copies[k].0];
        let short = |v: &[(u8, Value)]| format!("{v:?}").chars().take(600).collect::<String>();
        Some(
            (&got != theirs)
                .then(|| format!("{}:{line} {} `({inner})`\n  {}\n  {}", f.path, s.family, short(theirs), short(&got))),
        )
    });
    let syntax = found.iter().filter(|f| f.is_none()).count();
    let differ: Vec<String> = found.into_iter().flatten().flatten().collect();
    let compared = copies.len() - syntax;
    eprintln!("{compared} copies of {} cases ({syntax} of a syntax error) in {:?}", base.len(), started.elapsed());
    assert!(compared > 50, "{compared} copies compared");
    assert!(differ.is_empty(), "{} of {compared} copies differ:\n{}", differ.len(), differ.join("\n"));
}

/// The net tells a candidate that leaves `(inc(1)` from the one of the text without the parentheses that leaves
/// `inc(1)`: the two texts are the same once the parentheses are taken out, and only the read of the whole text with
/// the candidate applied tells that the first has an error of the syntax stage (a candidate of a callee in parentheses
/// that took out the `.` and not the pair, S-1316 (b)).
#[test]
fn a_candidate_that_leaves_an_open_parenthesis_is_not_the_candidate_of_the_form_without_it() {
    let fix = |col: u64, end: u64| {
        serde_json::json!({"title": "call the item without `.`", "edits": [
            {"span": {"line": 2, "col": col, "end_line": 2, "end_col": end}, "replace": ""}]})
    };
    let (bare, paren) = ("pub fn f() -> I32 {\n  inc.(1)\n}\n", "pub fn f() -> I32 {\n  (inc).(1)\n}\n");
    let (without, open) = (norm(&fix(6, 7), bare), norm(&fix(7, 9), paren));
    assert_eq!(without["applied"], open["applied"], "the same once the parentheses are taken out");
    assert_eq!((&without["syntax"], &open["syntax"]), (&Value::Bool(false), &Value::Bool(true)));
    assert_ne!(without, open);
}
