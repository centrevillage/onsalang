//! The net of the redundant parentheses (R-570; §0.5.1 P2, §3.1, `spec/tools.md` §3.3, S-1317): a pair of parentheses that
//! only groups, put around an expression, a type or a pattern of a case, changes nothing of `check --json` (the codes, the
//! messages, the notes, the candidates by their texts applied), the results of `test` and the Core of `dump --core`, but
//! for what the parentheses alone change (the parentheses in the texts, and the ranges: [`map`] puts a range of the case
//! where the copy has it, `found` is the text of the range). The sites are those of the break side's sweep
//! (`target/notes/227/paren/lib/sites.py`), found on the CST, and the places of a type and of a pattern that a pair
//! groups (a parameter, a result, the annotation of a `let`; the pattern of a `let`, of an arm, of a `for`): one in
//! [`ONE_IN`] single-file cases from [`SEED`], [`PER_GROUP`] sites of each group (family, kind, class of the expression)
//! of them, and [`ROOTS`]; but [`LEFT_OUT`]. A file with an error of the syntax stage has its sites too, and a copy is
//! compared when it has the codes of the syntax stage that the case has. The runs are in this process on texts
//! ([`onsa_tests::serve::answer`]).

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

/// The sites the sweep found a difference at, kept by R-570 (`target/notes/227/paren/facts.md`), and the forms of the
/// cases of W8-18 C4 (`tests/spec/*/paren_range_*.onsa`: a range, a note, a candidate that a pair of parentheses at the
/// edge of a form changes, in the text the case has with no pair): the case, the family of the site, the start of the
/// text of the expression, the type or the pattern put in parentheses, and the root.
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
    ("tests/spec/fixes/paren_range_type_clock.onsa", "ptype", "F32", "R-571 the type of a parameter"),
    ("tests/spec/fixes/paren_range_type_clock.onsa", "rtype", "F32", "R-571 the type of a result"),
    ("tests/spec/fixes/paren_range_type_clock_binding.onsa", "ltype", "F32", "R-571 the type of a binding"),
    ("tests/spec/negative/paren_range_types.onsa", "ptype", "F32", "the type of an input with no clock"),
    ("tests/spec/negative/paren_range_types.onsa", "rtype", "F32", "the type of an output with no clock"),
    (
        "tests/spec/negative/paren_range_patterns.onsa",
        "lpat",
        "(p, q)",
        "the pattern of a `let` that does not come back",
    ),
    ("tests/spec/negative/paren_range_patterns.onsa", "apat", "Some(y)", "the pattern of an arm of another type"),
    ("tests/spec/negative/paren_range_patterns.onsa", "lpat", "Some(y)", "the pattern of a `let` of another type"),
    ("tests/spec/negative/paren_range_expressions.onsa", "let", "true", "an initializer of another type"),
    ("tests/spec/negative/paren_range_expressions.onsa", "arg", "true", "an argument of another type"),
    ("tests/spec/negative/types.onsa", "stmt", "_", "a typed hole"),
    ("tests/spec/fixes/paren_range_par_head.onsa", "let", "par~ i in 0", "the head of a `par~` that holds no state"),
    (
        "tests/spec/fixes/paren_range_par_head.onsa",
        "let",
        "par i in 0 ..< 2 { prev~",
        "the head of a `par` that holds state",
    ),
    (
        "tests/spec/effects/paren_range_closure_note.onsa",
        "arg",
        "fn(y: U32)",
        "the note of an anonymous function in an argument",
    ),
    (
        "tests/spec/effects/paren_range_closure_note.onsa",
        "let",
        "fn(y: U32)",
        "the note of an anonymous function bound",
    ),
    ("tests/spec/flow/paren_range_delay_one.onsa", "stmt", "delay~(x, 1)", "the name of a call of `delay~` of 1"),
    (
        "tests/spec/flow/paren_range_delay_one.onsa",
        "arg",
        "delay~(x, 1)",
        "the name of a call of `delay~` of 1 in an argument",
    ),
    ("tests/spec/fixes/paren_range_if_match_tilde.onsa", "stmt", "if~ c", "the `~` of an `if~` that holds no state"),
    ("tests/spec/fixes/paren_range_if_match_tilde.onsa", "stmt", "if~ c { 1 }", "the head of an `if~` outside a flow"),
    ("tests/spec/fixes/paren_range_unit_variant.onsa", "stmt", "E.V()", "the parentheses of a unit variant called"),
    (
        "tests/spec/fixes/paren_range_type_args_square.onsa",
        "stmt",
        "Wrap[U8].new(5)",
        "the type arguments of a name that has a pair",
    ),
    ("tests/spec/flow/paren_range_feedback_caret.onsa", "arg", "^y", "the `^` of a name visible in a delay"),
    ("tests/spec/fixes/paren_range_prefix_stack.onsa", "stmt", "! ! b", "a stack of prefix operators"),
    ("tests/spec/fixes/paren_range_as_chain.onsa", "stmt", "x as I32 as I64", "a chain of `as`"),
    (
        "tests/spec/fixes/paren_range_operator_groups.onsa",
        "stmt",
        "a & b + c",
        "operators of groups with no strength between them",
    ),
    ("tests/spec/fixes/paren_range_cast_candidates.onsa", "stmt", "a as I32", "an `as` that is no conversion"),
];

/// A site drawn: its family and kind (`sites.py`), the CST kind of the expression, its bytes, and whether the
/// expression starts its line.
#[derive(Clone, Debug)]
pub(super) struct Site {
    pub(super) family: &'static str,
    sub: &'static str,
    kind: K,
    pub(super) at: (usize, usize),
    line_head: bool,
}

type Left = (&'static str, fn(&Site) -> bool);

/// The sites left out of the draw: the forms of the gaps not decided (R-570 3; remove a row when it is decided), and
/// one whose parentheses change the text a candidate is of.
const LEFT_OUT: &[Left] = &[
    // §2.5, §6.1: the E0418 of `1` before a line `-b` has the candidate that joins the `-` to it (S-127), and none
    // before `(-b)`, whose line starts with no operator.
    ("§2.5", |s| s.line_head && s.kind == K::PrefixExpr),
];

/// The sites of single cases left out of the draw where the pair changes what the syntax stage reads of an error that
/// the case has (a candidate or a message of an error of the syntax stage is of what stands after it or in the form
/// that is wrong): the case, the family, the start of the text, and why.
const LEFT_OUT_AT: &[(&str, &str, &str, &str)] = &[
    (
        "tests/spec/negative/clock_on_binding_move_flow.onsa",
        "var",
        "move a",
        "the E0002 of a clock written on the binding of a `move` value: its notes and candidates read what the value is",
    ),
    (
        "tests/spec/negative/field_default_error_two_structs.onsa",
        "fielddefault",
        "1.0 +",
        "the E0002 of an operand that is missing: the token it found is the `)` of the pair, not the `,` after it",
    ),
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

/// Whether `k` is a type (`Path` is the path of one, `ConstArg` is an expression).
fn ty(k: K) -> bool {
    matches!(k, K::PathType | K::UnitType | K::TupleType | K::ParenType | K::ArrayType | K::FnType)
}

/// Whether `k` is a pattern.
fn pat(k: K) -> bool {
    use K::*;
    matches!(
        k,
        WildPat | LitPat | NegLitPat | TuplePat | ParenPat | BindPat | PathPat | TupleStructPat | StructPat | OrPat
    )
}

/// The class of the expression, the type or the pattern `k` in a group of the draw.
fn class(k: K) -> &'static str {
    match k {
        K::PathType => "type",
        _ if ty(k) => "type_form",
        K::WildPat | K::LitPat | K::BindPat | K::PathPat => "pat",
        _ if pat(k) => "pat_form",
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

/// The family of the type `n` in its place, none where a pair of parentheses is no grouping of a type (§2.4: the type
/// of a parameter, the type of a result, the annotation of a `let` or a `var`); `wide` is every place of a type
/// (the net of the candidates: the type of a `const` and of a constant parameter, of a field, of an alias, in the
/// type arguments and in another type).
fn type_family(cst: &Cst, n: NodeId, wide: bool) -> Option<(&'static str, &'static str)> {
    let family = match cst.kind(cst.parent(n)?) {
        K::Param => "ptype",
        K::Fn | K::Flow | K::ClosureExpr => "rtype",
        K::LetStmt | K::VarStmt => "ltype",
        K::Const if wide => "consttype",
        K::ConstParam if wide => "constparam",
        _ if wide => "type",
        _ => return None,
    };
    Some((family, ""))
}

/// The family of the pattern `n` in its place: the first pattern of a `let`, of an arm and of a `for`; `wide` is
/// every place of a pattern.
fn pat_family(cst: &Cst, n: NodeId, wide: bool) -> Option<(&'static str, &'static str)> {
    let p = cst.parent(n)?;
    let first = cst.child_nodes(p).find(|&c| pat(cst.kind(c))) == Some(n);
    let family = match cst.kind(p) {
        K::LetStmt if first => "lpat",
        K::MatchArm if first => "apat",
        K::ForStmt if first => "fpat",
        _ if wide => "pat",
        _ => return None,
    };
    Some((family, ""))
}

/// Every site of the text `src` that a pair of parentheses can group (§2.4), the types and the patterns in every
/// place of one, none where it has a syntax error.
pub(super) fn sites_wide(src: &str) -> Vec<Site> {
    if onsa_syntax::parse(onsa_diag::FileId(0), src).syntax_errors() { Vec::new() } else { all_sites(src, true) }
}

/// Every site of the text `src`, a text with a syntax error too (the copy of it is compared where its codes of the syntax stage are the case's);
/// `wide` is the types and the patterns in every place of one, not in the places the net of the redundant parentheses draws.
fn all_sites(src: &str, wide: bool) -> Vec<Site> {
    let parsed = onsa_syntax::parse(onsa_diag::FileId(0), src);
    let cst = &parsed.cst;
    let (mut out, mut stack) = (Vec::new(), vec![cst.root()]);
    while let Some(n) = stack.pop() {
        stack.extend(cst.child_nodes(n));
        let k = cst.kind(n);
        let found = if expr(k) {
            family(cst, n, src)
        } else if ty(k) {
            type_family(cst, n, wide)
        } else if pat(k) {
            pat_family(cst, n, wide)
        } else {
            None
        };
        let Some((family, sub)) = found else { continue };
        let span = cst.span(n);
        if span.start < span.end {
            let at = (span.start as usize, span.end as usize);
            let line_head = src[..at.0].rsplit('\n').next().is_some_and(|l| l.trim().is_empty());
            out.push(Site { family, sub, kind: k, at, line_head });
        }
    }
    out.sort_by_key(|s| s.at);
    out
}

/// splitmix64 of `x`.
pub(super) fn mix(x: u64) -> u64 {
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
    let sites = onsa_tests::single_files::on_stacks(files.len(), |i| all_sites(&files[i].text, false));
    let (mut out, mut groups) = (Vec::new(), BTreeMap::<_, Vec<(usize, Site)>>::new());
    for (i, (f, sites)) in files.iter().zip(sites).enumerate() {
        for s in sites {
            let text = &f.text[s.at.0..s.at.1];
            if ROOTS.iter().any(|r| r.0 == f.path && r.1 == s.family && text.starts_with(r.2)) {
                out.push((i, s));
            } else if !roots.contains(&f.path.as_str())
                && !LEFT_OUT.iter().any(|(_, left)| left(&s))
                && !LEFT_OUT_AT.iter().any(|r| r.0 == f.path && r.1 == s.family && text.starts_with(r.2))
            {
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

/// `v` with no parentheses in its texts, no span (the ranges are [`Diag`]'s), a candidate as its text applied to `text`
/// (the parentheses of the text taken out) and the codes of the syntax stage of the whole text read with the candidate
/// applied: a candidate that leaves `(inc(1)` in the copy where the original leaves `inc(1)` is the same text
/// once the parentheses are taken out, and not the same candidate.
fn norm(v: &Value, text: &str) -> Value {
    match v {
        Value::String(s) => Value::String(strip(s)),
        Value::Array(xs) => Value::Array(xs.iter().map(|x| norm(x, text)).collect()),
        Value::Object(m) if m.contains_key("end_line") => Value::Null,
        Value::Object(m) if m.contains_key("edits") => {
            let full = applied(text, v);
            let syntax = syntax_codes(&full);
            serde_json::json!({"title": norm(&m["title"], text), "applied": strip(&full), "syntax": syntax})
        }
        Value::Object(m) => Value::Object(m.iter().map(|(k, x)| (k.clone(), norm(x, text))).collect()),
        x => x.clone(),
    }
}

/// The codes of the diagnostics that point at a name (S-1341, provisional: the text of the name, so the pair around a
/// name that is the whole of an expression, a type or a pattern is not in the range): the name of a path (E0302,
/// E0303), of a binding (E0304, E0309), of a declaration (E0320), of a field or a method (E0413), of a name of a flow
/// body read before its line (E0801). A code that is not here has its range put by [`map`], and what it does not meet
/// is a difference the net tells.
const NAME_CODES: &[&str] = &["E0302", "E0303", "E0304", "E0309", "E0320", "E0413", "E0801"];

/// Where the range `r` of the text of a case is in its copy, whose node `at` (the whole of an expression, a type or a
/// pattern) is in a pair of parentheses (S-1317: the range of a node is its written text, the pair included): a range
/// that holds the whole node holds the pair, one that is in the node is after the `(`, and what is before or after
/// the node moves by what is before it. An empty range (a place to insert at) at the start is before the `(`, and at
/// the end after the `)`.
fn map(r: (usize, usize), at: (usize, usize)) -> (usize, usize) {
    let ((s, e), (a, b)) = (r, at);
    if s == e {
        let q = if s <= a {
            s
        } else if s < b {
            s + 1
        } else {
            s + 2
        };
        return (q, q);
    }
    let start = if s < a || (s == a && e >= b) {
        s
    } else if s < b {
        s + 1
    } else {
        s + 2
    };
    let end = if e > b || (e == b && s <= a) {
        e + 2
    } else if e > a {
        e + 1
    } else {
        e
    };
    (start, end)
}

/// The range the copy has of a diagnostic of the code `code` whose range in the case is `r`: [`map`], but for a name
/// that is the whole node ([`NAME_CODES`]), whose range is the name.
fn expect(code: &str, r: (usize, usize), at: (usize, usize)) -> (usize, usize) {
    if NAME_CODES.contains(&code) && r == at { (at.0 + 1, at.1 + 1) } else { map(r, at) }
}

/// A diagnostic of `check --json`, as the net compares two of them: what no pair of parentheses changes (`key`, with
/// the code, the message, the notes and the candidates), and the ranges in the bytes of the text, of the diagnostic and
/// of its notes (none for one in another file, which `key` holds).
struct Diag {
    key: Value,
    code: String,
    span: Option<(usize, usize)>,
    found: Option<String>,
    notes: Vec<Option<(usize, usize)>>,
}

/// The range of the span `s` in `text`.
fn range(text: &str, s: &Value) -> (usize, usize) {
    let n = |k: &str| s[k].as_u64().expect("a number");
    (offset(text, n("line"), n("col")), offset(text, n("end_line"), n("end_col")))
}

/// The diagnostics of the document `doc` that `check --json` printed for the file `name` of the text `text`, in an
/// order of their own (the ranges that a pair moves can change the order of the output).
fn diags(doc: &Value, name: &str, text: &str) -> Vec<Diag> {
    let here = |s: &Value| s["file"].as_str() == Some(name);
    let mut out: Vec<Diag> = (doc["diagnostics"].as_array().into_iter().flatten())
        .map(|d| {
            let notes: Vec<&Value> = d["notes"].as_array().into_iter().flatten().collect();
            let elsewhere: Vec<&Value> = std::iter::once(&d["span"])
                .chain(notes.iter().map(|n| &n["span"]))
                .filter(|s| s.is_object() && !here(s))
                .collect();
            let mut key = norm(d, text);
            key["elsewhere"] = serde_json::json!(elsewhere);
            Diag {
                key,
                code: d["code"].as_str().unwrap_or_default().to_string(),
                span: here(&d["span"]).then(|| range(text, &d["span"])),
                found: d["found"].as_str().map(str::to_string),
                notes: notes.iter().map(|n| here(&n["span"]).then(|| range(text, &n["span"]))).collect(),
            }
        })
        .collect();
    out.sort_by_key(|d| (d.key.to_string(), d.span));
    out
}

/// What the copy `copy` of the case `base` (the node `at` of it in a pair) differs in: the diagnostics, then each range
/// of a diagnostic and of a note where [`map`] puts it, and `found` that is the text of the range of its diagnostic.
fn compare(base: &[Diag], base_text: &str, copy: &[Diag], copy_text: &str, at: (usize, usize)) -> Vec<String> {
    if base.len() != copy.len() {
        return vec![format!("{} diagnostics, and {} in the copy", base.len(), copy.len())];
    }
    if let Some((a, b)) =
        base.iter().zip(copy).map(|(a, b)| (a.key.to_string(), b.key.to_string())).find(|(a, b)| a != b)
    {
        // Where the two texts part, with what is round it.
        let at =
            a.char_indices().zip(b.chars()).find(|((_, x), y)| x != y).map_or(a.len().min(b.len()), |((i, _), _)| i);
        let window = |t: &str| t.chars().skip(a[..at].chars().count().saturating_sub(80)).take(240).collect::<String>();
        return vec![format!("a diagnostic differs:\n    {}\n    {}", window(&a), window(&b))];
    }
    let mut problems = Vec::new();
    for (a, b) in base.iter().zip(copy) {
        let text = |t: &str, r: (usize, usize)| t.get(r.0..r.1).unwrap_or("?").to_string();
        if let (Some(r0), Some(r1)) = (a.span, b.span) {
            let want = expect(&a.code, r0, at);
            if r1 != want {
                problems.push(format!(
                    "{} the range of `{}` is `{}`, and the pair puts it at `{}`",
                    a.code,
                    text(base_text, r0),
                    text(copy_text, r1),
                    text(copy_text, want)
                ));
            }
            if a.found.as_deref() == Some(&text(base_text, r0)) && b.found.as_deref() != Some(&text(copy_text, r1)) {
                problems.push(format!(
                    "{} `found` is {:?}, not the text of its range `{}`",
                    a.code,
                    b.found,
                    text(copy_text, r1)
                ));
            }
        }
        for (n0, n1) in a.notes.iter().zip(&b.notes) {
            if let (Some(r0), Some(r1)) = (*n0, *n1) {
                let want = map(r0, at);
                if r1 != want {
                    problems.push(format!(
                        "{} a note on `{}` is on `{}`, and the pair puts it on `{}`",
                        a.code,
                        text(base_text, r0),
                        text(copy_text, r1),
                        text(copy_text, want)
                    ));
                }
            }
        }
    }
    problems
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

/// What the run of a case `text` gives, as the net compares it.
struct Out {
    /// The exit code of `check --json`.
    code: u8,
    diags: Vec<Diag>,
    /// With no diagnostic, those of `dump --core` and (of `test`) of `test` with no line of a failure's detail.
    rest: Vec<(u8, Value)>,
}

fn outputs(name: &str, text: &str, test: bool) -> Out {
    let (code, out) = run("check --json", name, text);
    let doc: Result<Value, _> = serde_json::from_str(&out);
    let mut rest = Vec::new();
    let diags = match &doc {
        Ok(doc) => diags(doc, name, text),
        Err(_) => {
            rest.push((code, Value::String(strip(&out))));
            Vec::new()
        }
    };
    if code == 0 {
        let (c, core) = run("dump --core", name, text);
        rest.push((c, Value::String(text_norm(c, &core, false))));
        if test {
            let (c, out) = run("test", name, text);
            rest.push((c, Value::String(text_norm(c, &out, true))));
        }
    }
    Out { code, diags, rest }
}

/// The codes of the syntax stage of the text `text`, in order.
fn syntax_codes(text: &str) -> Vec<String> {
    let parsed = onsa_syntax::parse(onsa_diag::FileId(0), text);
    let mut codes: Vec<String> = parsed
        .diagnostics
        .iter()
        .filter(|d| d.stage == onsa_diag::Stage::Syntax)
        .map(|d| d.code.as_str().to_string())
        .collect();
    codes.sort();
    codes
}

/// A pair of redundant parentheses changes no diagnostic but in the parentheses and the ranges, no result of `test` and
/// no Core (R-570, S-1317).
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
    let base: BTreeMap<usize, Out> = used.into_iter().zip(base).collect();
    let found = onsa_tests::single_files::on_stacks(copies.len(), |k| {
        let (f, s) = (&files[copies[k].0], &copies[k].1);
        let (before, inner, after) = (&f.text[..s.at.0], &f.text[s.at.0..s.at.1], &f.text[s.at.1..]);
        let copy = format!("{before}({inner}){after}");
        let codes = syntax_codes(&f.text);
        // A pair is a level more: the limit of the nesting (E0006, §2.5) is met a level earlier.
        if codes != syntax_codes(&copy) || codes.iter().any(|c| c == "E0006") {
            return None;
        }
        let (got, theirs) = (outputs(&name(f), &copy, f.test), &base[&copies[k].0]);
        let line = before.matches('\n').count() + 1;
        let short = |v: &[(u8, Value)]| format!("{v:?}").chars().take(600).collect::<String>();
        let mut problems = Vec::new();
        if (got.code, &got.rest) != (theirs.code, &theirs.rest) {
            problems.push(format!("the results differ:\n    {}\n    {}", short(&theirs.rest), short(&got.rest)));
        }
        problems.extend(compare(&theirs.diags, &f.text, &got.diags, &copy, s.at));
        Some(
            (!problems.is_empty())
                .then(|| format!("{}:{line} {} `({inner})`\n  {}", f.path, s.family, problems.join("\n  "))),
        )
    });
    let syntax = found.iter().filter(|f| f.is_none()).count();
    let differ: Vec<String> = found.into_iter().flatten().flatten().collect();
    let compared = copies.len() - syntax;
    eprintln!(
        "{compared} copies of {} cases ({syntax} of another syntax stage) in {:?}",
        base.len(),
        started.elapsed()
    );
    assert!(compared > 50, "{compared} copies compared");
    assert!(differ.is_empty(), "{} of {compared} copies differ:\n{}", differ.len(), differ.join("\n"));
}

/// [`map`] puts a range where a pair of parentheses around the node `[4, 9)` puts it (S-1317).
#[test]
fn a_range_is_put_where_the_pair_puts_it() {
    let at = (4, 9);
    let cases: [((usize, usize), (usize, usize)); 14] = [
        ((4, 9), (4, 11)),   // the node itself: the pair is in it
        ((2, 9), (2, 11)),   // from before to the end of the node: all of it
        ((4, 12), (4, 14)),  // from the start of the node to after it
        ((2, 12), (2, 14)),  // the node in the middle of it
        ((4, 6), (5, 7)),    // a part at the start: after the `(`
        ((6, 9), (7, 10)),   // a part at the end: before the `)`
        ((5, 7), (6, 8)),    // a part inside
        ((0, 4), (0, 4)),    // before it: not moved
        ((9, 12), (11, 14)), // after it: by the two of the pair
        ((2, 6), (2, 7)),    // from before into it: the end is after the `(`
        ((6, 12), (7, 14)),  // from inside to after it: the start is after the `(`
        ((4, 4), (4, 4)),    // an insertion before the node: before the `(`
        ((9, 9), (11, 11)),  // an insertion after the node: after the `)`
        ((6, 6), (7, 7)),    // an insertion inside
    ];
    for (r, want) in cases {
        assert_eq!(map(r, at), want, "the range {r:?}");
    }
    assert_eq!(expect("E0302", (4, 9), at), (5, 10), "a name that is the whole node: its text");
    assert_eq!(expect("E0302", (4, 6), at), (5, 7), "a name in the node");
    assert_eq!(expect("E0401", (4, 9), at), (4, 11), "a code that is no name's");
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
    assert_eq!(without["syntax"], serde_json::json!([]));
    assert!(
        !open["syntax"].as_array().expect("codes").is_empty(),
        "the read of the text has an error of the syntax stage"
    );
    assert_ne!(without, open);
}
