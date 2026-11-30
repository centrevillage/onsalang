//! The edits of the candidates that move code up to the line before it
//! ([`move_up`], S-216: the parser's E0003 and the rows), that write a word
//! next to code (R-205) and that take code out between two tokens
//! ([`apart`]), and whether such an edit joins two tokens ([`joining`]): the
//! one place of each.

use onsa_diag::{Diagnostic, Edit, FileId, Fix, Span};

use crate::token::{Token, TokenKind};

/// The candidate that moves `next` up to the line that ends at `end`, with
/// `sep` between them (S-216: the E0003 of `else`, the line break before a
/// postfix opener). With only blanks and line breaks between, they become
/// `sep`. Comments between and after it are kept and keep their order: the code of
/// `next`'s line (up to a comment or the end of the line) moves to `end`,
/// before the comment of that line, and the line of `next` is removed when
/// nothing else is left on it (W3-02/b 4). None when that code holds a
/// literal that does not close on its line: moved before the comment, it
/// would take the comment in (`f:: //` and `[2])"` on the next line).
pub(crate) fn move_up(
    file: FileId,
    text: &str,
    all: &[Token],
    title: &str,
    end: u32,
    next: Token,
    sep: &str,
) -> Option<Fix> {
    let at = all.partition_point(|t| t.span.start < next.span.start);
    let comment = |t: &Token| t.kind.is_line_comment();
    let between = all[..at].iter().rev().take_while(|t| t.span.start >= end);
    let rest = &all[at..];
    let after = rest.iter().take_while(|t| !matches!(t.kind, TokenKind::Newline | TokenKind::Eof));
    if !between.clone().any(comment) && !after.clone().any(comment) {
        return Some(Fix::replace(title, Span::new(file, end, next.span.start), sep));
    }
    // The code of `next`'s line: up to a comment, a newline or the end.
    let code_len = rest
        .iter()
        .position(|t| matches!(t.kind, TokenKind::Newline | TokenKind::Eof) || t.kind.is_line_comment())
        .unwrap_or(rest.len());
    let code_end =
        rest[..code_len].iter().rev().find(|t| t.kind != TokenKind::Whitespace).map_or(next.span.end, |t| t.span.end);
    let moved = &text[next.span.start as usize..code_end as usize];
    if crate::lex(file, moved).literals.unclosed_in(0, moved.len() as u32) {
        return None;
    }
    let own = (sep.len() as u32, (sep.len() + moved.len()) as u32);
    Some(lifted(file, all, title, (end, format!("{sep}{moved}"), Some(own)), (at, at + code_len, code_end)))
}

/// The candidate that moves the token `all[at]` at the head of its line up
/// to `end`, written there as `written` (a symbol, which holds no literal:
/// ` +` after a blank for a binary operator, ` ..<` for `..`, S-124, S-335),
/// as [`move_up`] moves code: what follows it on its line stays there. The
/// symbol written as it is in `text` (blanks before it aside) is the writer's
/// text moved (S-1187); one written as another (` ..<` for `..`) is not.
pub(crate) fn move_token_up(
    file: FileId,
    text: &str,
    all: &[Token],
    title: &str,
    end: u32,
    at: usize,
    written: &str,
) -> Fix {
    let stop = at + 1 + usize::from(all.get(at + 1).is_some_and(|t| t.kind == TokenKind::Whitespace));
    let symbol = written.trim_start();
    let own = (text.get(all[at].span.start as usize..all[at].span.end as usize) == Some(symbol))
        .then(|| ((written.len() - symbol.len()) as u32, written.len() as u32));
    lifted(file, all, title, (end, written.to_string(), own), (at, stop, all[at].span.end))
}

/// The candidate that writes `written` at `end` and takes out the code
/// `all[at..stop]` (to `code_end`, the blanks after it to `stop`) from the
/// head of its line: the line, its indentation and its newline when nothing
/// else is on it, else the code and the blanks (a comment or code after it
/// stays, after the indentation). The part `own` of `written` is that code,
/// the writer's text ([`Edit::writers`]): the candidate moves it
/// (`Fix::moves`, S-475). The one removal of [`move_up`] and
/// [`move_token_up`].
fn lifted(
    file: FileId,
    all: &[Token],
    title: &str,
    (end, written, own): (u32, String, Option<(u32, u32)>),
    (at, stop, code_end): (usize, usize, u32),
) -> Fix {
    let removed = whole_line(file, all, (at, stop, code_end))
        .unwrap_or_else(|| Span::new(file, all[at].span.start, all.get(stop).map_or(code_end, |t| t.span.start)));
    let put = Edit::insert(file, end, written).with_writers(own.as_slice());
    Fix::new(title, vec![put, Edit::delete(removed)])
}

/// The line of the code `all[at..stop]` at the head of its line (to
/// `code_end`, the blanks after it to `stop`) when nothing else is on it:
/// its indentation, the code, the blanks and its newline (at the end of the
/// file, to the end). The one judgment of a line a symbol leaves empty, for
/// the candidates that move code up ([`lifted`]) and down
/// (`foreign::edits::taken_down`).
pub(crate) fn whole_line(file: FileId, all: &[Token], (at, stop, code_end): (usize, usize, u32)) -> Option<Span> {
    let after = all.get(stop).copied();
    if after.is_some_and(|t| !matches!(t.kind, TokenKind::Newline | TokenKind::Eof)) {
        return None;
    }
    let line_start = match at.checked_sub(1).map(|p| all[p]) {
        Some(t) if t.kind == TokenKind::Whitespace => t.span.start,
        _ => all[at].span.start,
    };
    Some(Span::new(file, line_start, after.map_or(code_end, |t| t.span.end)))
}

/// The candidate that takes out the blanks `blanks` on the line of a postfix
/// symbol after its operand (a `(` or `[` that opens a list, a `?`, a member
/// `.`; §2.5, S-89, S-203): only the blanks change (§18.1, R-214). The one
/// place of those candidates.
pub(crate) fn take_out_blanks(title: &str, blanks: Vec<Span>) -> Fix {
    Fix::new(title, blanks.into_iter().map(Edit::delete).collect())
}

/// The insertions of the candidates that write a word next to code
/// ([`insert_apart`]), by place and text: [`apart`] puts the blanks they
/// need in a candidate that a check reports.
#[derive(Debug, Default)]
pub(crate) struct Insertions(std::collections::BTreeSet<(u32, String)>);

impl Insertions {
    fn holds(&self, e: &Edit) -> bool {
        e.span.is_empty() && self.0.contains(&(e.span.start, e.replace.clone()))
    }
}

/// The edit that inserts `s` at `offset` apart from the tokens around it,
/// marked in `marks`: a blank goes between `s` and a token it would join
/// ([`apart`]; R-205: ` at a` before `e` would read as ` at ae`). The one
/// insertion of the candidates that write a word next to code. The judgment
/// waits for the candidates a check reports: a line may hold many
/// diagnostics, of which one is reported.
pub(crate) fn insert_apart(file: FileId, offset: u32, s: &str, marks: &mut Insertions) -> Edit {
    marks.0.insert((offset, s.to_string()));
    Edit::insert(file, offset, s)
}

/// The candidate `fix` kept to its promise on the reading outside the edits
/// (§18.1), for every candidate of the syntax stage that a check reports
/// (`crate::operands::complete`). `joining` reads the candidate once; for
/// an edit that joins the tokens round it (`tokens` are those of the file
/// `text`):
///
/// - One that takes text out becomes a blank (`impl[]S` is `impl S`, not
///   `implS`; `Some()if` is `Some if`; `0 /& //` is `0 / //`, not the doc
///   comment `///`).
/// - An insertion of [`insert_apart`] (`marks`) takes a blank on the side
///   where it joins.
/// - Any other edit has no such way: no candidate (`None`). `assert.0` would
///   read as `assert0.0`, `(~= 1)` as `(!= 1)` (R-228, R-235, R-333).
///
/// When two or more edits join, each of them in turn, the others as they
/// stand, is read again as it was: one whose tokens join only through
/// another edit stays as it was (`@ export()pub`: the removal of the
/// arguments joins `export` and `pub`, not the removal of the blank after
/// `@`, R-413). The last form is read once more, and a candidate in which
/// an edit still joins is none. The cost is the edits that join times their
/// lines.
///
/// The one place of it.
pub(crate) fn apart(file: FileId, text: &str, tokens: &[Token], fix: Fix, marks: &Insertions) -> Option<Fix> {
    let joins = joining(file, text, tokens, fix.edits());
    let joined: Vec<usize> = (0..joins.len()).filter(|&k| joins[k].any()).collect();
    if joined.is_empty() {
        return Some(fix);
    }
    let apart_edit = |e: &Edit, j: Joins| match () {
        _ if e.replace.is_empty() => Some(Edit::replace(e.span, " ")),
        _ if marks.holds(e) => {
            let mut e = e.clone();
            e.put(e.replace.len(), if j.after { " " } else { "" });
            e.put(0, if j.before { " " } else { "" });
            Some(e)
        }
        _ => None,
    };
    let (original, mut edits) = (fix.edits(), fix.edits().to_vec());
    // Each edit that joins apart, one with no such way as it is until read again.
    for &k in &joined {
        edits[k] = apart_edit(&original[k], joins[k]).unwrap_or_else(|| edits[k].clone());
    }
    for &k in &joined {
        // With one edit that joins, the others stand as they were: it joins.
        let j = match joined.len() {
            1 => joins[k],
            _ => {
                edits[k] = original[k].clone();
                joining(file, text, tokens, &edits)[k]
            }
        };
        if j.any() {
            edits[k] = apart_edit(&original[k], j)?;
        }
    }
    // The last form read once more: no edit joins in it.
    joining(file, text, tokens, &edits).iter().all(|j| !j.any()).then(|| Fix::new(fix.title(), edits))
}

/// Which of the tokens right at an edit a candidate joins to the text round
/// them ([`joining`]).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Joins {
    /// The token that ends where the edit starts.
    pub before: bool,
    /// The token that starts where the edit ends.
    pub after: bool,
}

impl Joins {
    pub(crate) fn any(self) -> bool {
        self.before || self.after
    }
}

/// The tokens of `tokens` but blanks and line breaks that end where `e`
/// starts and that start where it ends: a comment too, whose kind an edit
/// may change (`/` before `//` is `///`, R-392).
fn around(tokens: &[Token], e: &Edit) -> (Option<Token>, Option<Token>) {
    let code = |t: &&Token| !matches!(t.kind, TokenKind::Whitespace | TokenKind::Newline | TokenKind::Eof);
    let l = tokens.get(tokens.partition_point(|t| t.span.end < e.span.start));
    let r = tokens.get(tokens.partition_point(|t| t.span.start < e.span.end));
    (
        l.filter(|t| t.span.end == e.span.start).filter(code).copied(),
        r.filter(|t| t.span.start == e.span.end).filter(code).copied(),
    )
}

/// For each of `edits` (a candidate's, of the file `text` whose tokens of
/// all kinds are `all`), whether the token of code that ends where it starts
/// and the one that starts where it ends ([`around`]) are no longer read as
/// they were, alone and of their kind, after all the edits: whether they
/// join. The one judgment of whether two tokens join (D-15), for every
/// candidate reported ([`apart`]) and the blanks round a member `.`.
///
/// The lexer itself reads the text after the edits, in its own context (a
/// tuple index after a `.` too): from the first token of the line of an edit
/// ([`crate::lexer::line_of`]) to the line break that ends the line of the
/// last edit of a run of edits whose lines meet, each run once. A token that
/// another edit changes is not asked about. [`lexed`] counts the bytes of
/// those lines or of the text lexed, the longer: the cost is linear in them
/// and in the edits.
pub(crate) fn joining(file: FileId, text: &str, all: &[Token], edits: &[Edit]) -> Vec<Joins> {
    let mut out = vec![Joins::default(); edits.len()];
    let mut order: Vec<usize> = (0..edits.len()).filter(|&i| edits[i].span.file == file).collect();
    order.sort_by_key(|&i| (edits[i].span.start, edits[i].span.end));
    // The end of the line break after `at` (or of the text).
    let line_end = |at: u32| {
        let k = all.partition_point(|t| t.span.start < at);
        all[k..]
            .iter()
            .find(|t| matches!(t.kind, TokenKind::Newline | TokenKind::Eof))
            .map_or(text.len() as u32, |t| t.span.end)
    };
    let mut i = 0;
    while i < order.len() {
        // A run of edits whose lines meet: the lines of the first to the end of the last.
        let first = &edits[order[i]];
        let start = all[crate::lexer::line_of(all, all.partition_point(|t| t.span.end < first.span.start))].span.start;
        let mut end = start;
        let mut j = i;
        while j < order.len() && (j == i || edits[order[j]].span.start < end) {
            let e = &edits[order[j]];
            let reach = around(all, e).1.map_or(e.span.end, |r| r.span.end);
            if reach >= end {
                end = line_end(reach);
            }
            j += 1;
        }
        let run = &order[i..j];
        i = j;
        let local: Vec<Edit> = run
            .iter()
            .map(|&k| {
                Edit::replace(
                    Span::new(file, edits[k].span.start - start, edits[k].span.end - start),
                    &edits[k].replace,
                )
            })
            .collect();
        // Edits that overlap: the check of the candidates reports them.
        let Ok(after) = onsa_diag::apply_text(&text[start as usize..end as usize], &local.iter().collect::<Vec<_>>())
        else {
            continue;
        };
        LEXED.set(LEXED.get() + after.len().max((end - start) as usize));
        let read: Vec<(u32, u32, TokenKind)> =
            crate::lex(file, &after).tokens.iter().map(|t| (t.span.start, t.span.end, t.kind)).collect();
        let kept = |t: Token, at: u32| {
            let len = t.span.len();
            read.binary_search_by_key(&at, |&(a, _, _)| a).is_ok_and(|k| read[k] == (at, at + len, t.kind))
        };
        // The shift of the text from the start of the run, before each edit.
        let mut shift: i64 = -(start as i64);
        for (n, &k) in run.iter().enumerate() {
            let e = &edits[k];
            let (l, r) = around(all, e);
            let prev_end = n.checked_sub(1).map(|p| edits[run[p]].span.end);
            let next_start = run.get(n + 1).map(|&q| edits[q].span.start);
            let moved = |at: u32, by: i64| (at as i64 + by) as u32;
            let after_e = shift + e.replace.len() as i64 - e.span.len() as i64;
            out[k] = Joins {
                before: l.is_some_and(|l| {
                    prev_end.is_none_or(|p| p <= l.span.start) && !kept(l, moved(l.span.start, shift))
                }),
                after: r.is_some_and(|r| {
                    next_start.is_none_or(|q| r.span.end <= q) && !kept(r, moved(r.span.start, after_e))
                }),
            };
            shift = after_e;
        }
    }
    out
}

thread_local! {
    /// The bytes [`joining`] read on this thread ([`lexed`]).
    static LEXED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The bytes [`joining`] has read on this thread, the lines and the text
/// lexed: [`crate::parse`] puts those of a file in
/// [`crate::CandidateReads::lexed`], the rows' (a blank round a `.`) and
/// those of the candidates reported alike.
pub(crate) fn lexed() -> usize {
    LEXED.get()
}

/// The candidates of the error `d` in the string literal at `lit` of the
/// file `text`: an edit inside the literal, which is one token, becomes the
/// replacement of the literal with the edits inside it (§18.1). One that
/// does not close may end at an edit (R-545). The one place for the lexer's
/// errors of a hole (R-290) and the names stage's.
pub fn in_literal(mut d: Diagnostic, lit: Span, text: &str) -> Diagnostic {
    let inside = |e: &Edit| e.span.file == lit.file && lit.start < e.span.start && e.span.end <= lit.end;
    for fix in &mut d.fixes {
        let (inner, mut edits): (Vec<Edit>, Vec<Edit>) = fix.edits().iter().cloned().partition(inside);
        if inner.is_empty() {
            continue;
        }
        let (mut out, mut pos, mut writers) = (String::new(), lit.start as usize, Vec::new());
        for e in &inner {
            out.push_str(&text[pos..e.span.start as usize]);
            let at = out.len() as u32;
            writers.extend(e.writers().iter().map(|&(a, b)| (a + at, b + at)));
            out.push_str(&e.replace);
            pos = e.span.end as usize;
        }
        out.push_str(&text[pos..lit.end as usize]);
        edits.push(Edit::replace(lit, out).with_writers(&writers));
        *fix = Fix::new(fix.title(), edits);
    }
    d
}
