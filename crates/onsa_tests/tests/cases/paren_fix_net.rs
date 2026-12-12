//! The net of the candidates of a parenthesized input (W8-23 H-1, W8-18 C4c; §3.1, §18.1, S-1317): a pair of
//! parentheses that only groups, put around an expression, a type or a pattern at an end of an edit of a candidate
//! of a case, does not make the candidates of the copy that have the code and the title of that candidate (the text
//! of its `` ` `` taken out) break what the contract of §18.1 and the grouping ask of a candidate. The pair is the
//! two characters the net put, so its place in the copy is known, and the candidates of the copy near it are judged
//! by three properties, with no table of the candidates that take a pair off:
//!
//! - **S**: when the candidate of the case keeps the contract of §18.1, the candidates of the copy keep it too. The
//!   judge is the one of the cases and of `onsa_cases --fix-contract`
//!   ([`onsa_tests::fix_contract::check_candidate`]): a candidate that leaves `(x` or a `()` with the error kept
//!   breaks it, whether or not the syntax stage sees it.
//! - **D1**: no edit of a candidate covers the pair from end to end and writes something (a node in a pair put
//!   whole in another text: `-(3)` to `-3.0`, `(I32)` to `U32`). The edit has to change the tokens that change, and the
//!   pair is not one. An edit that covers more than the pair, and one that takes the whole pair off, are not it.
//! - **D2**: no candidate takes off one of the two characters and leaves the other. A candidate that takes both
//!   off (`(Wrap)[U8]` to `Wrap::[U8]`, `let (p)` to `var p`, §3.1: "括弧も除く"), swallows both in one edit (` as (F32)`
//!   replaced by the `)` of a call), or touches neither (an insertion before or after the pair, inside it, at its
//!   edge) is not it. One form is let by: the edit that takes the `(` off and all that is in the pair, and nothing
//!   else, ends just before the `)` (` as (I32` of ` as (I32)` taken out, the least edit of §18.1 and S-251: the
//!   last token of the edit is the same before and after, so it is not in the edit), and the `)` stays to close
//!   the call. The form of the other side (the `)` taken off, the `(` left) is not let by, and a candidate that
//!   takes off the `(` and part of what is in the pair is not either; a syntax error left after the candidate is
//!   applied is S's.
//!
//! The candidates are those the run of the cases checked in single files ([`onsa_tests::run::CaseRun::single`]), so
//! the net checks no case but its copies. Of each key, the code and the title with the text of its `` ` `` taken
//! out, [`PICKED`] candidates are drawn from [`SEED`], and of each the nodes whose start or end is an end of one of
//! its edits (the ones an edit covers from end to end first), at most [`PER_KEY`] copies of a key; and the nodes of
//! [`ROOTS`]. The nodes are the places of the net of the redundant parentheses
//! ([`super::redundant_parens::sites_wide`]): the expressions of its draw, and the types and the patterns in every
//! place a pair groups them (§2.4). The case is checked once for all its copies. The whole sweep stays the break
//! side's (`fixsweep.py`).

use std::collections::{BTreeMap, BTreeSet};

use onsa_diag::{Code, Fix};
use onsa_tests::fix_contract::{TextCheck, check_candidate, check_text};
use onsa_tests::run::Report;

use super::redundant_parens::{Site, mix, sites_wide};

const SEED: u64 = 823;
/// The candidates drawn of each key.
const PICKED: usize = 2;
/// The copies of each key, of the candidates drawn.
const PER_KEY: usize = 16;
/// How near an end of an edit the start or the end of the pair is, in bytes (the candidates of a copy that are judged).
const NEAR: usize = 2;

/// The roots, each at a site of a case: the case, the family of the site, the start of its text, the code of the
/// candidate, and the root. The roots of H-1 (`target/notes/228/w823/h1adv_report.md`), the forms of W8-18 C4 (the
/// text the cases `tests/spec/*/paren_range_*.onsa` have with no pair), and the forms that the first net let by:
/// the delay of an event value with the call cut and its pair left, the number of an `@param` and the type of a
/// constant written again with the pair they were in, the type that a rate wraps, the call that is lifted.
const ROOTS: &[(&str, &str, &str, &str, &str)] = &[
    ("tests/spec/fixes/e0821_at_expression.onsa", "cast", "x", "E0821", "1 the clock taken off"),
    ("tests/spec/negative/e0806_right_operand.onsa", "stmt", "match x > 0.0", "E0806", "1 a new `let`"),
    ("tests/spec/fixes/e0503_reread_candidate_kept.onsa", "stmt", "0", "E0503", "1 the last item"),
    ("tests/spec/negative/fixed_str_write_to_neg.onsa", "arg", "out", "E0703", "1 `inout`"),
    ("tests/spec/fixes/e0418_joined_reread_kept.onsa", "prefix", "n", "E0418", "1 the line joined"),
    ("tests/spec/fixes/e0418_joined_reread_kept.onsa", "stmt", "-n", "E0418", "2 `(-x)` joined"),
    ("tests/spec/flow_clock/e0815_event_delay_slow_candidates_clean.onsa", "binop", "m.note", "E0815", "3 `at`"),
    ("tests/spec/types/type_args_prelude_qualified.onsa", "recv", "Option::[I32]", "E0302", "4 take off"),
    // W8-18 C4: the forms of a candidate at the edge of a form, in the text that `tests/spec/*/paren_range_*.onsa` has with no pair.
    ("tests/spec/fixes/paren_range_type_clock.onsa", "ptype", "F32", "E0821", "R-571 the clock of a parameter"),
    ("tests/spec/fixes/paren_range_type_clock.onsa", "rtype", "F32", "E0821", "R-571 the clock of a result"),
    ("tests/spec/fixes/paren_range_if_match_tilde.onsa", "stmt", "if~ c { x }", "E0812", "the `~` of an `if~`"),
    ("tests/spec/fixes/paren_range_if_match_tilde.onsa", "let", "if c { lp~(x) }", "E0811", "the `~` after `if`"),
    (
        "tests/spec/flow/paren_range_delay_one.onsa",
        "stmt",
        "delay~(x, 1)",
        "E0807",
        "the name and the length of a `delay~` of 1",
    ),
    (
        "tests/spec/fixes/paren_range_unit_variant.onsa",
        "stmt",
        "E.V()",
        "E0412",
        "the parentheses of a unit variant called",
    ),
    (
        "tests/spec/fixes/paren_range_type_args_square.onsa",
        "indexbase",
        "Wrap",
        "E0020",
        "the `::` of the type arguments of a name",
    ),
    ("tests/spec/flow/paren_range_feedback_caret.onsa", "arg", "^y", "E0020", "the `^` of a name visible in a delay"),
    (
        "tests/spec/fixes/e0020_caret_in_parentheses_closing.onsa",
        "paren",
        "^a",
        "E0020",
        "the `)` of `prev~(` just after the name, inside the pair, whatever lies before the `)` of the pair",
    ),
    ("tests/spec/fixes/paren_range_cast_candidates.onsa", "stmt", "a as I32", "E0411", "an `as` that is no conversion"),
    // W8-18 C4c/t: the forms whose candidates the first net let by (`target/notes/237/reports/`).
    (
        "tests/spec/flow_clock/e0815_event_delay_slow_candidates_clean.onsa",
        "arg",
        "m.note + l4",
        "E0815",
        "F1 the call cut with the pair that groups its argument",
    ),
    (
        "tests/spec/flow_clock/e0815_event_delay_candidates_clean.onsa",
        "arg",
        "m.note + bend",
        "E0815",
        "F1 the same at the clock `sample`",
    ),
    (
        "tests/spec/fixes/param_value_candidates.onsa",
        "prefix",
        "3",
        "E0401",
        "F2b the number of an `@param` after a `-`",
    ),
    (
        "tests/spec/negative/param_value_type_mismatch.onsa",
        "prefix",
        "60",
        "E0401",
        "F2b the number of an `@param` after a `-`, in a string key's case",
    ),
    (
        "tests/spec/types/length_const_type_alias.onsa",
        "consttype",
        "I32",
        "E0401",
        "F2c the type of a constant that a length reads",
    ),
    (
        "tests/spec/types/const_param_type_paren.onsa",
        "constparam",
        "I32",
        "E0200",
        "F2c the type of a constant parameter",
    ),
    (
        "tests/spec/fixes/e0020_sig_rate.onsa",
        "ptype",
        "Sig[F32]",
        "E0020",
        "R-598 the type that the rate of an input wraps",
    ),
    (
        "tests/spec/fixes/e0020_sig_rate.onsa",
        "rtype",
        "Sig[F32]",
        "E0020",
        "R-598 the type that the rate of an output wraps",
    ),
    (
        "tests/spec/fixes/paren_range_if_match_tilde.onsa",
        "stmt",
        "lp~(x)",
        "E0811",
        "the call of a branch lifted to a new `let`",
    ),
];

/// A candidate: the code of its diagnostic and its title, the text of its `` ` `` taken out.
type Key = (Code, String);

fn key(code: Code, fix: &Fix) -> Key {
    let mut title = String::new();
    let mut quoted = false;
    for c in fix.title().chars() {
        match (c, quoted) {
            ('`', _) => {
                quoted = !quoted;
                title.push(c);
            }
            (_, false) => title.push(c),
            _ => {}
        }
    }
    (code, title)
}

/// Whether an edit of `fix` has an end within [`NEAR`] bytes of the start or the end of `at`.
fn near(fix: &Fix, at: (usize, usize)) -> bool {
    let near = |x: usize, y: u32| x.abs_diff(y as usize) <= NEAR;
    fix.edits().iter().any(|e| [e.span.start, e.span.end].iter().any(|&y| near(at.0, y) || near(at.1, y)))
}

/// How a node `at` lies at the edits of a candidate: 0 when an edit covers it from end to end, 1 when its start or
/// end is an end of an edit, none when neither.
fn at_an_end(fix: &Fix, at: (usize, usize)) -> Option<u8> {
    let ends = |y: usize| fix.edits().iter().any(|e| e.span.start as usize == y || e.span.end as usize == y);
    if fix.edits().iter().any(|e| (e.span.start as usize, e.span.end as usize) == at) {
        Some(0)
    } else {
        (ends(at.0) || ends(at.1)).then_some(1)
    }
}

/// The edits of a candidate, as (start, end, replacement).
fn edits(fix: &Fix) -> Vec<(usize, usize, &str)> {
    fix.edits().iter().map(|e| (e.span.start as usize, e.span.end as usize, e.replace.as_str())).collect()
}

/// What an edit set does to the pair `[pair.0, pair.1)` (`(` at the start, `)` at the last byte) that the net put, as
/// the properties D1 and D2 of the module's documentation tell: the first thing wrong, none when nothing is.
fn pair_problem(edits: &[(usize, usize, &str)], pair: (usize, usize)) -> Option<String> {
    if let Some((_, _, r)) = edits.iter().find(|&&(s, e, r)| (s, e) == pair && !r.is_empty()) {
        return Some(format!("an edit covers the pair from end to end and writes `{r}` (D1)"));
    }
    let covering = |at: usize| edits.iter().position(|&(s, e, _)| s <= at && at < e);
    // One edit that covers both characters swallows the pair with what is in it (it is no candidate that leaves one).
    if covering(pair.0).is_some() && covering(pair.0) == covering(pair.1 - 1) {
        return None;
    }
    let off = |at: usize, c: char| edits.iter().any(|&(s, e, r)| s <= at && at < e && !r.contains(c));
    // The `)` is used again: an edit that takes the `(` and all that is in the pair out ends just before the `)`.
    let reused = edits.iter().any(|&(s, e, r)| s <= pair.0 && pair.0 < e && e == pair.1 - 1 && r.is_empty());
    match (off(pair.0, '('), off(pair.1 - 1, ')')) {
        (true, false) if reused => None,
        (true, false) => Some("the `(` of the pair is taken off and the `)` is left (D2)".to_string()),
        (false, true) => Some("the `)` of the pair is taken off and the `(` is left (D2)".to_string()),
        _ => None,
    }
}

/// The single files whose candidates the run checked: their paths, texts and candidates.
type Files<'r> = Vec<(&'r str, &'r str, &'r [(Code, Fix)])>;

/// A copy to compare: the file, the node the pair is put around, and the key of the candidate.
struct Copy {
    file: usize,
    site: Site,
    key: Key,
}

/// The copies to compare (the module's documentation).
fn draw(files: &Files) -> (Vec<Copy>, usize) {
    let found = onsa_tests::single_files::on_stacks(files.len(), |i| sites_wide(files[i].1));
    let (mut out, mut keys) = (Vec::new(), BTreeMap::<Key, Vec<(usize, usize)>>::new());
    for (i, (path, text, candidates)) in files.iter().enumerate() {
        for (c, (code, fix)) in candidates.iter().enumerate() {
            let k = key(*code, fix);
            for s in found[i].iter().filter(|s| near(fix, s.at)) {
                let named = |r: &&(&str, &str, &str, &str, &str)| {
                    r.0 == *path && r.1 == s.family && r.3 == code.as_str() && text[s.at.0..].starts_with(r.2)
                };
                if ROOTS.iter().any(|r| named(&r)) {
                    out.push(Copy { file: i, site: s.clone(), key: k.clone() });
                }
            }
            keys.entry(k).or_default().push((i, c));
        }
    }
    for r in ROOTS {
        let named = |c: &Copy| files[c.file].0 == r.0 && c.key.0.as_str() == r.3;
        assert!(out.iter().any(named), "the root {} at {}: no site", r.4, r.0);
    }
    let key_count = keys.len();
    for (k, list) in keys {
        let h = format!("{k:?}").bytes().fold(mix(SEED), |h, b| mix(h ^ u64::from(b)));
        let (n, mut taken) = (list.len(), BTreeSet::new());
        let picked: Vec<(usize, usize)> = (0..PICKED.min(n))
            .map(|j| (h as usize + j * n / PICKED) % n)
            .filter(|&p| taken.insert(p))
            .map(|p| list[p])
            .collect();
        let mut drawn: Vec<(u8, u64, usize, Site)> = Vec::new();
        for (i, c) in picked {
            let fix = &files[i].2[c].1;
            for s in &found[i] {
                if let Some(rank) = at_an_end(fix, s.at) {
                    let tie = mix(h ^ ((i as u64) << 32) ^ s.at.0 as u64 ^ ((s.at.1 as u64) << 16));
                    drawn.push((rank, tie, i, s.clone()));
                }
            }
        }
        drawn.sort_by_key(|d| (d.0, d.1));
        out.extend(drawn.into_iter().take(PER_KEY).map(|(_, _, i, site)| Copy { file: i, site, key: k.clone() }));
    }
    out.sort_by(|a, b| (a.file, a.site.at, &a.key).cmp(&(b.file, b.site.at, &b.key)));
    out.dedup_by(|a, b| (a.file, a.site.at, &a.key) == (b.file, b.site.at, &b.key));
    (out, key_count)
}

/// The verdict of the contract on each candidate of a case that is of a key a copy of it is drawn for: the key, the
/// candidate and the verdict (`Err` is the first line of what breaks it, or why it cannot be checked).
type Verdicts = Vec<(Key, Fix, Result<(), String>)>;

/// The verdicts of the candidates of the case `text` whose keys are `keys`, the case checked once.
fn verdicts(text: &str, keys: &BTreeSet<&Key>) -> Verdicts {
    let Ok(run) = check_text(text) else { return Vec::new() };
    let mut out = Vec::new();
    for d in &run.analyzed.diagnostics {
        for fix in d.fixes.iter().filter(|f| keys.contains(&key(d.code, f))) {
            let problems = check_candidate(&run, d, fix).map_or_else(|e| vec![e], |c| c.problems);
            let verdict = problems.first().map_or(Ok(()), |p| Err(p.lines().next().unwrap_or_default().to_string()));
            out.push((key(d.code, fix), fix.clone(), verdict));
        }
    }
    out
}

/// What the candidates of `key` of `run` near the pair `at` come to: none when it has no such candidate, else the
/// first of the problems of its candidates (S: the contract of §18.1; D1 and D2: the pair `at`).
fn judge(run: &TextCheck, key: &Key, at: (usize, usize)) -> Option<Result<(), (&'static str, String)>> {
    let mut found = None;
    for d in &run.analyzed.diagnostics {
        for fix in d.fixes.iter().filter(|f| self::key(d.code, f) == *key && near(f, at)) {
            let wrong = pair_problem(&edits(fix), at).map(|p| ("D", p)).or_else(|| {
                let problems = check_candidate(run, d, fix).map_or_else(|e| vec![e], |c| c.problems);
                problems.first().map(|p| ("S", p.lines().next().unwrap_or_default().to_string()))
            });
            found = Some(match wrong {
                Some(w) => Err(w),
                None => found.unwrap_or(Ok(())),
            });
        }
    }
    found
}

/// A pair of redundant parentheses near an edit of a candidate does not make it break the contract of §18.1 or take
/// the pair apart: what is broken, a line each, and a line of the counts.
pub(super) fn check(report: &Report) -> (Vec<String>, String) {
    let started = std::time::Instant::now();
    let files: Files = (report.cases.iter())
        .filter_map(|c| c.run.single.as_ref().map(|(text, list)| (c.run.path.as_str(), text.as_str(), &list[..])))
        .collect();
    let (copies, key_count) = draw(&files);
    let used: Vec<usize> = copies.iter().map(|c| c.file).collect::<BTreeSet<_>>().into_iter().collect();
    let before = onsa_tests::single_files::on_stacks(used.len(), |u| {
        let keys: BTreeSet<&Key> = copies.iter().filter(|c| c.file == used[u]).map(|c| &c.key).collect();
        verdicts(files[used[u]].1, &keys)
    });
    let before: BTreeMap<usize, Verdicts> = used.into_iter().zip(before).collect();
    let found = onsa_tests::single_files::on_stacks(copies.len(), |c| {
        let Copy { file, site: s, key: k } = &copies[c];
        let (path, text, _) = &files[*file];
        let (before_it, inner, after) = (&text[..s.at.0], &text[s.at.0..s.at.1], &text[s.at.1..]);
        let copy = format!("{before_it}({inner}){after}");
        if onsa_syntax::parse(onsa_diag::FileId(0), &copy).syntax_errors() {
            return None;
        }
        let at = (s.at.0, s.at.1 + 2);
        let theirs = {
            let mut got = None;
            for (key, fix, verdict) in &before[file] {
                if key == k && near(fix, s.at) {
                    got = Some(match (verdict, got) {
                        (Err(e), _) => Err(e.clone()),
                        (Ok(()), Some(Err(e))) => Err(e),
                        (Ok(()), _) => Ok(()),
                    });
                }
            }
            got
        };
        let ours = check_text(&copy).map_or_else(|e| Some(Err(("S", e))), |run| judge(&run, k, at));
        let line = before_it.matches('\n').count() + 1;
        Some(match (ours, theirs) {
            // The copy breaks what the property D asks of any candidate; the candidate of the case need not keep it.
            (Some(Err(("D", e))), _) => Some(format!("{path}:{line} {} `{}` `({inner})`: {e}", k.0.as_str(), k.1)),
            (Some(Err((_, e))), Some(Ok(()))) => {
                Some(format!("{path}:{line} {} `{}` `({inner})`: {e} (S)", k.0.as_str(), k.1))
            }
            _ => None,
        })
    });
    let syntax = found.iter().filter(|f| f.is_none()).count();
    let mut broken: Vec<String> = found.into_iter().flatten().flatten().collect();
    if copies.len() - syntax < 50 {
        broken.push(format!("{} copies compared, fewer than 50", copies.len() - syntax));
    }
    let counts = format!(
        "paren-fix-net: {} copies of {} files and {key_count} keys ({syntax} of a syntax error) in {:?}",
        copies.len() - syntax,
        before.len(),
        started.elapsed()
    );
    (broken, counts)
}

#[cfg(test)]
mod tests {
    use super::{judge, key, pair_problem};
    use onsa_diag::{Code, FileId, Fix, Span};
    use onsa_tests::fix_contract::check_text;

    const PAIR: (usize, usize) = (1, 7);

    fn problem(edits: &[(usize, usize, &str)]) -> bool {
        pair_problem(edits, PAIR).is_some()
    }

    /// The candidate of `(Wrap)[U8]`: both characters of the pair go, one to nothing and one to `::` (§3.1: a pair
    /// at a place that writes a path goes with the candidate), and the form `let (p)` that becomes `var p`: both
    /// go and the keyword changes. A pair left whole, and an insertion at its edges or inside it (`prev~((^c))` for
    /// the E0801 of `(^c)`), are no problem.
    #[test]
    fn a_candidate_that_takes_off_the_pair_or_leaves_it_alone_is_not_a_problem() {
        assert!(!problem(&[(1, 2, ""), (6, 7, "::")]), "`(Wrap)[U8]` to `Wrap::[U8]`");
        assert!(!problem(&[(0, 1, "var"), (1, 2, ""), (6, 7, "")]), "`let (p)` to `var p`: the keyword and the pair");
        assert!(!problem(&[(1, 1, "prev~("), (7, 7, ")")]), "an insertion before and after the pair");
        assert!(!problem(&[(2, 2, "("), (6, 6, " at (s / 4))")]), "an insertion inside the pair");
        assert!(!problem(&[(2, 6, "U32")]), "an edit inside the pair, the pair left");
        assert!(!problem(&[]), "no edit");
        assert!(!problem(&[(1, 7, "")]), "the node and its pair taken off whole");
        assert!(!problem(&[(0, 9, "y")]), "an edit that covers more than the pair, with no parenthesis written");
        assert!(
            !problem(&[(0, 9, ")")]),
            "an edit that covers the pair and more and writes a `)` (` as (F32)` to the `)` of a call)"
        );
    }

    /// D1: an edit that covers the pair from end to end and writes something (`-(3)` to `-3.0`, `(I32)` to `U32`, the
    /// call in a pair of a branch to the name of a new `let`, `prev~((m.note + l4))` cut with the pair).
    #[test]
    fn an_edit_that_writes_a_text_for_the_whole_pair_is_a_problem() {
        assert!(problem(&[(1, 7, "3.0")]), "`(3)` to `3.0`");
        assert!(problem(&[(1, 7, "U32")]), "`(I32)` to `U32`");
        assert!(problem(&[(1, 7, "lp_0")]), "`(lp~(x))` to the name of the new `let`");
        assert!(problem(&[(1, 7, "(U32)")]), "the pair written again with the text in it is the whole pair written");
        assert!(problem(&[(0, 0, "let a = 1\n"), (1, 7, "a")]), "the edit is one of two");
    }

    /// D2: a candidate that takes off one of the two characters of the pair and leaves the other (`(x` or `x)`).
    #[test]
    fn a_candidate_that_takes_off_one_of_the_pair_is_a_problem() {
        assert!(problem(&[(1, 2, "")]), "the `(` goes, the `)` is left");
        assert!(problem(&[(6, 7, "")]), "the `)` goes, the `(` is left");
        assert!(problem(&[(1, 2, ""), (6, 7, ")")]), "the `)` is written again");
        assert!(problem(&[(0, 4, "y")]), "a wide edit that covers the `(` and writes none, the `)` is left");
        assert!(!problem(&[(0, 4, "(y")]), "a wide edit that covers the `(` and writes a `(` leaves it");
        assert!(problem(&[(0, 2, "y"), (6, 8, ")")]), "the `)` is covered and written again, the `(` is not");
        assert!(!problem(&[(1, 2, ""), (6, 7, "")]), "both go");
        assert!(!problem(&[(1, 2, "("), (6, 7, ")")]), "both written again");
    }

    /// D2 lets by the least edit that uses the `)` of the pair again (` as (I32)` to `)`: the edit takes ` as (I32` out
    /// and ends just before the `)`, S-251), and nothing near it.
    #[test]
    fn the_edit_that_ends_before_the_close_and_takes_all_in_the_pair_is_let_by() {
        assert!(!problem(&[(0, 6, "")]), "` as (I32` taken out, the `)` is the close of the call");
        assert!(!problem(&[(1, 6, "")]), "the `(` and what is in the pair, from the `(`");
        assert!(!problem(&[(0, 0, "let a = 1\n"), (0, 6, "")]), "with an edit that is elsewhere");
        assert!(problem(&[(0, 5, "")]), "part of what is in the pair is left before the `)`");
        assert!(problem(&[(1, 5, "")]), "the same, from the `(`");
        assert!(problem(&[(0, 6, "x")]), "the edit writes something in the place of the `(` and what is in the pair");
        assert!(problem(&[(0, 4, "")]), "the `(` and a part of what is in the pair taken, the rest and the `)` left");
        assert!(problem(&[(2, 7, "")]), "the other side: what is in the pair and the `)` taken, the `(` left");
        assert!(!problem(&[(0, 6, ""), (6, 7, "")]), "both go, in two edits");
    }

    /// The key of a candidate leaves the text of its `` ` `` out, and keeps the rest of the title.
    #[test]
    fn the_key_of_a_candidate_leaves_the_quoted_text_out() {
        let fix = |title: &str| Fix::replace(title.to_string(), Span { file: FileId(0), start: 0, end: 1 }, "x");
        let code = Code::E0401;
        assert_eq!(key(code, &fix("write `3.0`")), (code, "write ``".to_string()));
        assert_eq!(key(code, &fix("write `60.0`")), key(code, &fix("write `3.0`")));
        assert_eq!(key(code, &fix("make `N` a `U32`")).1, "make `` a ``");
        assert_ne!(key(code, &fix("write `x`")), key(code, &fix("take off `x`")));
        assert_eq!(key(code, &fix("take off the `(`")).1, "take off the ``");
    }

    /// S: the judge of the copy asks the contract of §18.1 of each candidate near the pair, and has no word for a pair with
    /// no problem of D. The candidate of `^y` (E0020) that takes the `^` off keeps the contract; the one that writes a `(` in
    /// its place leaves an open parenthesis, which breaks it. The pair is put after the `^`, so no edit touches it (D has
    /// nothing to say).
    #[test]
    fn the_contract_of_a_candidate_is_judged_where_the_pair_has_no_problem() {
        let text = "pub flow f(x: F32 at sample) -> F32 at sample {\n  let y = x * 0.5\n  ^y + x\n}\n";
        let mut run = check_text(text).expect("the text checks");
        let caret = text.find("^y").expect("the caret");
        let span = Span { file: FileId(0), start: caret as u32, end: caret as u32 + 1 };
        let (kept, broken) = (
            Fix::replace("take the `^` off".to_string(), span, ""),
            Fix::replace("write a `(`".to_string(), span, "("),
        );
        let d = run.analyzed.diagnostics.iter_mut().find(|d| d.code == Code::E0020).expect("the E0020");
        d.fixes = vec![kept.clone(), broken.clone()];
        let at = (caret + 1, caret + 3);
        assert_eq!(judge(&run, &key(Code::E0020, &kept), at), Some(Ok(())), "the candidate that keeps the contract");
        assert!(
            matches!(judge(&run, &key(Code::E0020, &broken), at), Some(Err(("S", _)))),
            "the one that leaves a `(`"
        );
    }
}
