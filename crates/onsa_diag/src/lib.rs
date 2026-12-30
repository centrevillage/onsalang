//! Diagnostics for Onsa: codes, spans, fix candidates, JSON and human-readable output.
//!
//! The JSON form is the one in spec §18.1. Spans are byte offsets (D-02);
//! lines and columns are computed from a [`LineIndex`] when rendering, with
//! columns in characters (Unicode scalar values), by [`SourceFile::line_col`]
//! only.
//!
//! A fix candidate ([`Fix`]) is a title and edits; an edit replaces a range
//! with a string, and an insertion replaces an empty range (§18.1, S-81). The
//! edits of one candidate do not overlap ([`overlap`], the one rule that
//! [`Fix::new`] and [`apply`] share), may cross files, and are applied
//! together. Their ranges come from the tokens of the CST (R-86): both ends of
//! an edit lie on token boundaries, which [`contract`] checks.

mod bare;
mod codes;
pub mod hash;
pub mod internal;
mod quote;
mod repeat;
mod source;
pub mod stack;
pub mod timing;
pub mod unsupported;

use std::collections::BTreeMap;

pub use bare::Bare;
pub use codes::{Category, Code, FixRule, NoteRule, Stage};
pub use quote::cut;
pub use repeat::{first_repeat, repeated};
pub use source::{FileId, LineCol, LineIndex, SHARED_BASE, SharedFiles, SourceFile, SourceMap};

use serde::{Deserialize, Serialize};

/// C through C23 and C++ through C++23 (§14.2, E0320).
pub static C_KEYWORDS: std::sync::LazyLock<std::collections::HashSet<&str>> = std::sync::LazyLock::new(|| {
    let words = "auto break case char const continue default do double else enum extern float
        for goto if inline int long register restrict return short signed sizeof static struct switch typedef union
        unsigned void volatile while bool true false
        _Alignas _Alignof _Atomic _BitInt _Bool _Complex _Decimal128 _Decimal32 _Decimal64 _Generic _Imaginary
        _Noreturn _Static_assert _Thread_local alignas alignof and and_eq asm bitand bitor catch char8_t char16_t
        char32_t class co_await co_return co_yield compl concept const_cast consteval constexpr constinit decltype
        delete dynamic_cast explicit export friend mutable namespace new noexcept not not_eq nullptr operator or or_eq
        private protected public reinterpret_cast requires static_assert static_cast template this thread_local throw
        try typeid typename typeof typeof_unqual using virtual wchar_t xor xor_eq";
    words.split_ascii_whitespace().collect()
});

/// A byte range `[start, end)` in one file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(file: FileId, start: u32, end: u32) -> Span {
        debug_assert!(start <= end);
        Span { file, start, end }
    }

    /// The empty range at `offset` (where an insertion goes).
    pub fn empty(file: FileId, offset: u32) -> Span {
        Span { file, start: offset, end: offset }
    }

    pub fn len(self) -> u32 {
        self.end - self.start
    }

    pub fn is_empty(self) -> bool {
        self.start == self.end
    }

    /// The smallest span covering both (same file).
    pub fn to(self, other: Span) -> Span {
        debug_assert_eq!(self.file, other.file);
        Span::new(self.file, self.start.min(other.start), self.end.max(other.end))
    }

    pub fn contains(self, offset: u32) -> bool {
        self.start <= offset && offset < self.end
    }

    /// The text of the span in `text`, the text of its file: the `found` of
    /// a diagnostic at it.
    pub fn text_in(self, text: &str) -> &str {
        &text[self.start as usize..self.end as usize]
    }
}

/// One edit of a fix candidate: the range `span` is replaced by `replace`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Edit {
    pub span: Span,
    pub replace: String,
    /// The ranges of `replace` (sorted, apart, not empty) that write the
    /// writer's text as it is, where the check did not read it (S-475): an
    /// attribute moved to the head, the `_` moved last, an end of a range
    /// copied into a guard. The check after the candidate reports an error in
    /// them, not the candidate (§18.1: "候補が写すか動かす部分"). No part of
    /// the JSON (§18.1).
    #[serde(skip)]
    writers: Vec<(u32, u32)>,
}

impl Edit {
    pub fn replace(span: Span, text: impl Into<String>) -> Edit {
        Edit { span, replace: text.into(), writers: Vec::new() }
    }

    /// An insertion: the replacement of the empty range at `offset`.
    pub fn insert(file: FileId, offset: u32, text: impl Into<String>) -> Edit {
        Edit::replace(Span::empty(file, offset), text)
    }

    pub fn delete(span: Span) -> Edit {
        Edit::replace(span, String::new())
    }

    /// The edit with `parts` of its replacement marked as the writer's text
    /// ([`Edit::writers`]; [`contract`] checks them).
    pub fn with_writers(mut self, parts: &[(u32, u32)]) -> Edit {
        self.writers.extend_from_slice(parts);
        self.writers.sort_unstable();
        self
    }

    /// The ranges of the replacement that are the writer's text, unchecked there.
    pub fn writers(&self) -> &[(u32, u32)] {
        &self.writers
    }

    /// The same edit at `span`.
    pub fn with_span(&self, span: Span) -> Edit {
        Edit { span, ..self.clone() }
    }

    /// `text` put into the replacement at the byte `at`: the marks after it
    /// move, and one it falls inside is two (the text put is not the writer's).
    pub fn put(&mut self, at: usize, text: &str) {
        self.replace.insert_str(at, text);
        let (at, n) = (at as u32, text.len() as u32);
        let mut out = Vec::with_capacity(self.writers.len() + 1);
        for &(a, b) in &self.writers {
            match () {
                _ if b <= at => out.push((a, b)),
                _ if at <= a => out.push((a + n, b + n)),
                _ => out.extend([(a, at), (at + n, b + n)]),
            }
        }
        self.writers = out;
    }
}

/// A fix candidate: a short title and the edits applied together (§18.1).
/// The edits are sorted by position and do not overlap (checked when made).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Fix {
    title: String,
    edits: Vec<Edit>,
}

impl Fix {
    /// A candidate of several edits, kept in the order of [`sort_edits`]. No
    /// edit or overlapping edits break the rules of diagnostics: [`contract`]
    /// reports them (in debug builds the driver stops on them, W3-02 D11).
    pub fn new(title: impl Into<String>, mut edits: Vec<Edit>) -> Fix {
        sort_edits(&mut edits);
        Fix { title: title.into(), edits }
    }

    /// Whether the candidate moves text the writer wrote: each edit takes
    /// text out (leaving blanks at most) or inserts the writer's text
    /// ([`Edit::writers`]) with nothing but blanks and `,` round it, and one
    /// inserts. A later candidate that takes out what it inserted undoes no
    /// step of a walk of the candidates (`onsa_tests::fix_loop`, S-475).
    pub fn moves(&self) -> bool {
        let takes = |e: &Edit| !e.span.is_empty() && e.replace.trim().is_empty();
        let marked = |e: &Edit, i: usize| e.writers.iter().any(|&(a, b)| (a as usize..b as usize).contains(&i));
        let moved_in = |e: &Edit| {
            let rest = |(i, c): (usize, char)| c.is_whitespace() || c == ',' || marked(e, i);
            e.span.is_empty() && !e.writers.is_empty() && e.replace.char_indices().all(rest)
        };
        self.edits.iter().any(moved_in) && self.edits.iter().all(|e| takes(e) || moved_in(e))
    }

    /// One edit that replaces `span` with `text`.
    pub fn replace(title: impl Into<String>, span: Span, text: impl Into<String>) -> Fix {
        Fix::new(title, vec![Edit::replace(span, text)])
    }

    /// One edit that inserts `text` at `offset` of `file`.
    pub fn insert(title: impl Into<String>, file: FileId, offset: u32, text: impl Into<String>) -> Fix {
        Fix::new(title, vec![Edit::insert(file, offset, text)])
    }

    /// One edit that removes `span`.
    pub fn delete(title: impl Into<String>, span: Span) -> Fix {
        Fix::new(title, vec![Edit::delete(span)])
    }

    pub fn title(&self) -> &str {
        &self.title
    }

    pub fn edits(&self) -> &[Edit] {
        &self.edits
    }
}

/// The order of edits: by file, start and end (the one place of it).
pub fn sort_edits<E: std::borrow::Borrow<Edit>>(edits: &mut [E]) {
    edits.sort_by_key(|e| {
        let s = e.borrow().span;
        (s.file, s.start, s.end)
    });
}

/// The first pair of edits that overlap, as indexes into `edits` (in any
/// order: it sorts a copy itself). Two edits overlap when the first ends
/// after the second starts, or when both insert at the same position (the
/// order of the two insertions would be undecided). Edits that only touch do
/// not overlap. The one rule of [`apply`], [`contract`] and the test runner
/// (§18.1).
pub fn overlap(edits: &[&Edit]) -> Option<(usize, usize)> {
    let mut order: Vec<usize> = (0..edits.len()).collect();
    order.sort_by_key(|&i| {
        let s = edits[i].span;
        (s.file, s.start, s.end)
    });
    for w in order.windows(2) {
        let (a, b) = (edits[w[0]].span, edits[w[1]].span);
        if a.file != b.file {
            continue;
        }
        if a.end > b.start || (a.is_empty() && b.is_empty() && a.start == b.start) {
            return Some((w[0], w[1]));
        }
    }
    None
}

/// A note of a diagnostic: a related position ("bound here") or, without a
/// position, the correct rule (S-114).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Note {
    pub span: Option<Span>,
    pub message: String,
}

impl Note {
    pub fn at(span: Span, message: impl Into<String>) -> Note {
        Note { span: Some(span), message: message.into() }
    }

    pub fn rule(message: impl Into<String>) -> Note {
        Note { span: None, message: message.into() }
    }
}

/// One diagnostic. Errors only; Onsa has no warnings (lints are errors).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: Code,
    /// The stage that reported it (not in the JSON).
    pub stage: Stage,
    pub message: String,
    pub span: Span,
    /// The offending source text, when it helps the reader.
    pub found: Option<String>,
    /// The fix candidates, in the order the rule of the code gives (§18.1).
    pub fixes: Vec<Fix>,
    pub notes: Vec<Note>,
    /// Of an E0200, its feature: set by [`unsupported::Feature::diagnostic`]
    /// only, the one place that makes one (not in the JSON).
    #[serde(skip)]
    pub feature: Option<unsupported::Feature>,
    /// §18.1 when the primary span points outside the unit being checked.
    #[serde(skip)]
    pub unit_start: Option<u32>,
}

impl Diagnostic {
    /// A diagnostic of `code` reported by `stage`. A stage the registry does
    /// not list for the code breaks the rules of diagnostics ([`contract`]):
    /// debug builds stop here at once, so that the trace names the stage;
    /// release builds report the diagnostic (W3-02 D11).
    pub fn new(stage: Stage, code: Code, span: Span, message: impl Into<String>) -> Diagnostic {
        if cfg!(debug_assertions) && !code.stages().contains(&stage) {
            internal::bug(
                Some(span),
                format!(
                    "{} is reported by the {} stage, which the registry does not list",
                    code.as_str(),
                    stage.name()
                ),
            );
        }
        Diagnostic {
            code,
            stage,
            message: message.into(),
            span,
            found: None,
            fixes: Vec::new(),
            notes: Vec::new(),
            feature: None,
            unit_start: None,
        }
    }

    /// The order of the diagnostics of one file: the part of [`printed_order`]
    /// in one file (§18.1, S-234, S-281): start, end, code, message.
    pub fn order_in_file(&self) -> (u32, u32, &str, &str) {
        (self.span.start, self.span.end, self.code.as_str(), self.message.as_str())
    }

    /// The order in which the first of the diagnostics of one unit is chosen
    /// (§18.1): [`Diagnostic::order_in_file`] with the place of
    /// [`Diagnostic::place`]. Of the diagnostics of one unit, the driver
    /// reports the first in this order (`onsa_driver::reduce`), also when one
    /// failure of the parser is read as more than one form.
    pub fn choice_order(&self, bare: &Bare) -> (u32, u32, &str, &str) {
        let (start, end) = Self::place(self.span, bare);
        (start, end, self.code.as_str(), self.message.as_str())
    }

    /// The part of [`Diagnostic::choice_order`] a place decides (§18.1,
    /// S-1317): the start and the end of `span`, where the parentheses of an
    /// expression of `bare` at them are not counted (`(mk(x).k) at param`
    /// starts where `mk(x)` does). The one definition of it.
    fn place(span: Span, bare: &Bare) -> (u32, u32) {
        if bare.file != Some(span.file) {
            return (span.start, span.end);
        }
        let start = Bare::find(&bare.starts, span.start).unwrap_or(span.start);
        (start, Bare::find(&bare.ends, span.end).unwrap_or(span.end))
    }

    /// Whether every diagnostic at `a` comes before every one at `b` in
    /// [`Diagnostic::choice_order`], whatever their codes and messages: a
    /// check that keeps the first need not make one at `b`.
    pub fn place_before(a: Span, b: Span, bare: &Bare) -> bool {
        Self::place(a, bare) < Self::place(b, bare)
    }

    /// The order of the diagnostics of one unit (§18.1, S-214): the earliest
    /// check stage, wherever it is, then [`Diagnostic::choice_order`]; a
    /// diagnostic of no check stage is last. A check reports the first of a
    /// unit in this order (`onsa_syntax::units::Units::choose`), and a stage
    /// that keeps one diagnostic of an item keeps the first in it.
    pub fn unit_order(&self, bare: &Bare) -> (usize, (u32, u32, &str, &str)) {
        (self.stage.check_rank().unwrap_or(usize::MAX), self.choice_order(bare))
    }

    /// The first of `self` and `other` in [`Diagnostic::choice_order`];
    /// `self` of two at one place. The one test of the order of two.
    pub fn earlier(self, other: Diagnostic, bare: &Bare) -> Diagnostic {
        if other.choice_order(bare) < self.choice_order(bare) { other } else { self }
    }

    /// Keeps in `slot` the first of its diagnostic and `d` (§18.1), its own
    /// of two at one place: a check that walks on past an error reports the
    /// first.
    pub fn keep_first(slot: &mut Option<Diagnostic>, d: Diagnostic, bare: &Bare) {
        *slot = Some(match slot.take() {
            Some(old) => old.earlier(d, bare),
            None => d,
        });
    }

    /// The first of `ds` in [`Diagnostic::choice_order`] (§18.1), the
    /// earlier in `ds` of two at one place.
    pub fn first_in_file(ds: impl IntoIterator<Item = Diagnostic>, bare: &Bare) -> Option<Diagnostic> {
        ds.into_iter().reduce(|a, b| a.earlier(b, bare))
    }

    pub fn with_found(mut self, found: impl Into<String>) -> Diagnostic {
        self.found = Some(found.into());
        self
    }

    pub fn with_fix(mut self, fix: Fix) -> Diagnostic {
        self.fixes.push(fix);
        self
    }

    /// A note at a related position.
    pub fn with_note(mut self, span: Span, note: impl Into<String>) -> Diagnostic {
        self.notes.push(Note::at(span, note));
        self
    }

    /// A note with the correct rule, without a position (S-114).
    pub fn with_rule(mut self, rule: impl Into<String>) -> Diagnostic {
        self.notes.push(Note::rule(rule));
        self
    }
}

/// Apply edits to the files of `sources` at once. Returns the new text of
/// every file an edit touches. Fails on overlapping edits ([`overlap`]), a
/// range outside its file, or an end that is not at a character boundary.
/// The texts of [`apply_mapped`].
pub fn apply<'a>(
    sources: &SourceMap,
    edits: impl IntoIterator<Item = &'a Edit>,
) -> Result<BTreeMap<FileId, String>, String> {
    apply_mapped(sources, edits).map(|a| a.texts)
}

/// Edits applied ([`apply_mapped`]): the new texts, and where each edit and
/// each place of the original texts went.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Applied {
    /// The new text of every file an edit touches.
    pub texts: BTreeMap<FileId, String>,
    /// For each edit, in the order given: the range its replacement takes in
    /// the new text of its file (empty for a deletion).
    pub ranges: Vec<Span>,
    /// Per file, each edit as (old start, old end, new start, new end), in
    /// the order of the text ([`Applied::map_span`]).
    moves: BTreeMap<FileId, Vec<[u32; 4]>>,
}

impl Applied {
    /// Where the range `span` of an original text is after the edits: each
    /// end moves by the edits before it; an end inside an edited range goes
    /// to that end of its replacement, and an insertion at either end of
    /// `span` goes inside it (the start stays before the inserted text, the
    /// end goes after it). So an empty `span` at an insertion covers the
    /// inserted text.
    pub fn map_span(&self, span: Span) -> Span {
        let Some(moves) = self.moves.get(&span.file) else { return span };
        let shift = |at: u32, start: bool| -> u32 {
            let mut delta: i64 = 0;
            for &[os, oe, ns, ne] in moves {
                // Wholly before `at` (an insertion at `at` is before the end, not the start).
                if oe < at || (oe == at && (os < oe || !start)) {
                    delta = ne as i64 - oe as i64;
                } else if os < at || (start && os == at && os < oe) {
                    // `at` is inside the edited range.
                    return if start { ns } else { ne };
                } else {
                    break;
                }
            }
            (at as i64 + delta) as u32
        };
        Span { file: span.file, start: shift(span.start, true), end: shift(span.end, false) }
    }

    /// The edits of `file` (`text`), those of `edits` at `idx`, applied.
    fn add(&mut self, file: FileId, text: &str, edits: &[&Edit], idx: &[usize]) -> Result<(), String> {
        let mine: Vec<&Edit> = idx.iter().map(|&i| edits[i]).collect();
        let (text, ranges) = apply_text_mapped(text, &mine, None)?;
        let mut moves = Vec::with_capacity(idx.len());
        for (k, &i) in idx.iter().enumerate() {
            self.ranges[i] = Span::new(file, ranges[k].0, ranges[k].1);
            moves.push([edits[i].span.start, edits[i].span.end, ranges[k].0, ranges[k].1]);
        }
        moves.sort();
        self.moves.insert(file, moves);
        self.texts.insert(file, text);
        Ok(())
    }
}

/// Apply edits to the files of `sources` at once, as [`apply`] (the one place
/// of applying them, W3-17), keeping where each replacement lies in the new
/// texts and where the places of the original texts went.
pub fn apply_mapped<'a>(sources: &SourceMap, edits: impl IntoIterator<Item = &'a Edit>) -> Result<Applied, String> {
    let edits: Vec<&Edit> = edits.into_iter().collect();
    let mut out = Applied { ranges: edits.iter().map(|e| e.span).collect(), ..Applied::default() };
    for (file, idx) in by_file(sources, &edits)? {
        out.add(file, sources.file(file).text(), &edits, &idx)?;
    }
    Ok(out)
}

/// [`apply_mapped`] on one text, `text` of the file `file` of all `edits`:
/// for a part of a file read again on its own (a unit, `onsa_syntax`).
pub fn apply_text_moved(file: FileId, text: &str, edits: &[&Edit]) -> Result<Applied, String> {
    let mut out = Applied { ranges: edits.iter().map(|e| e.span).collect(), ..Applied::default() };
    out.add(file, text, edits, &(0..edits.len()).collect::<Vec<_>>())?;
    Ok(out)
}

/// The indexes of `edits` by their files; an edit in a file not of `sources`
/// is an error.
fn by_file(sources: &SourceMap, edits: &[&Edit]) -> Result<BTreeMap<FileId, Vec<usize>>, String> {
    let mut by_file: BTreeMap<FileId, Vec<usize>> = BTreeMap::new();
    for (i, e) in edits.iter().enumerate() {
        if sources.get(e.span.file).is_none() {
            return Err(format!("an edit in an unknown file: {:?}", e.span));
        }
        by_file.entry(e.span.file).or_default().push(i);
    }
    Ok(by_file)
}

/// Apply edits of one file to its `text` at once (the rule of [`apply`]).
pub fn apply_text(text: &str, edits: &[&Edit]) -> Result<String, String> {
    apply_text_mapped(text, edits, None).map(|(t, _)| t)
}

/// [`apply_text`], with the range each replacement takes in the new text (in
/// the order of `edits`): of the part of `text` in `window` (all of it when
/// none), which holds the edits.
fn apply_text_mapped(
    text: &str,
    edits: &[&Edit],
    window: Option<std::ops::Range<usize>>,
) -> Result<(String, Vec<(u32, u32)>), String> {
    let window = window.unwrap_or(0..text.len());
    let mut order: Vec<usize> = (0..edits.len()).collect();
    order.sort_by_key(|&i| {
        let s = edits[i].span;
        (s.file, s.start, s.end)
    });
    if let Some((a, b)) = overlap(edits) {
        return Err(format!("edits overlap: {:?} and {:?}", edits[a].span, edits[b].span));
    }
    let mut out = String::with_capacity(window.len());
    let mut ranges = vec![(0, 0); edits.len()];
    let mut pos = window.start;
    // Front to back: the text before each edit, then its replacement.
    for i in order {
        let e = edits[i];
        let (s, t) = (e.span.start as usize, e.span.end as usize);
        if s > t || t > text.len() || !text.is_char_boundary(s) || !text.is_char_boundary(t) {
            return Err(format!("an edit outside its file or inside a character: {:?}", e.span));
        }
        out.push_str(&text[pos..s]);
        let start = out.len() as u32;
        out.push_str(&e.replace);
        ranges[i] = (start, out.len() as u32);
        pos = t;
    }
    out.push_str(&text[pos..window.end]);
    Ok((out, ranges))
}

/// Whether `edits` change the files of `sources`, applied as [`apply`] does
/// (its errors) to the part of each file from its first edit to the end of
/// its last: the candidates of a file cost their edits, not the file each
/// (R-398).
fn changes(sources: &SourceMap, edits: &[Edit]) -> Result<bool, String> {
    let edits: Vec<&Edit> = edits.iter().collect();
    let mut changed = false;
    for (file, idx) in by_file(sources, &edits)? {
        let mine: Vec<&Edit> = idx.iter().map(|&i| edits[i]).collect();
        let text = sources.file(file).text();
        let from = mine.iter().map(|e| e.span.start as usize).min().unwrap_or(0);
        let to = mine.iter().map(|e| e.span.end as usize).max().unwrap_or(0);
        #[cfg(test)]
        WINDOWS.set(WINDOWS.get() + to.saturating_sub(from));
        changed |= apply_text_mapped(text, &mine, Some(from..to))?.0 != text[from..to];
    }
    Ok(changed)
}

#[cfg(test)]
thread_local! {
    /// The bytes of the parts [`changes`] applied edits to on this thread.
    static WINDOWS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The rules every diagnostic follows, as messages (empty when it follows
/// them; plan D-04, W3-02 D11). The tests run it on every diagnostic of every
/// case, and the driver on every diagnostic it returns in debug builds.
/// `is_boundary(file, offset)` says whether a token of the file starts or ends
/// at `offset` (the lexer is not in this crate).
///
/// - The stage is one the registry lists for the code.
/// - A code whose fix is required has a candidate; a code whose rule note is
///   required (E0020, S-114) has a note without a position.
/// - A candidate's title is one line and not empty (S-345: its length is
///   outside the contract).
/// - A candidate has edits; they do not overlap, lie in their file on token
///   boundaries (R-86), and change the source.
/// - The writer's text of an edit ([`Edit::writers`]) is in its replacement,
///   not empty, apart, and in the text the edits of its candidate take out.
pub fn contract(d: &Diagnostic, sources: &SourceMap, is_boundary: &dyn Fn(FileId, u32) -> bool) -> Vec<String> {
    let mut out = Vec::new();
    let code = d.code.as_str();
    if !d.code.stages().contains(&d.stage) {
        out.push(format!("{code} from the {} stage, which the registry does not list", d.stage.name()));
    }
    if d.code.fix_required(d.stage) && d.fixes.is_empty() {
        out.push(format!("{code} has no fix candidate (the registry requires one)"));
    }
    if d.code.note_rule() == NoteRule::Rule && !d.notes.iter().any(|n| n.span.is_none()) {
        out.push(format!("{code} has no note with the correct rule (a note without a position, S-114)"));
    }
    for f in &d.fixes {
        let title = f.title();
        if title.trim().is_empty() || title.contains(['\n', '\r']) {
            out.push(format!("{code}: the title {title:?} is not one line that is not empty"));
        }
        if f.edits().is_empty() {
            out.push(format!("{code}: `{title}` has no edit"));
        }
        let taken =
            |e: &Edit| sources.get(e.span.file).and_then(|f| f.text().get(e.span.start as usize..e.span.end as usize));
        for e in f.edits() {
            let mut end = 0;
            for &(a, b) in e.writers() {
                let part = e.replace.get(a as usize..b as usize).filter(|_| end <= a && a < b);
                end = b;
                if !part.is_some_and(|p| f.edits().iter().filter_map(taken).any(|t| t.contains(p))) {
                    out.push(format!(
                        "{code}: the writer's text {a}..{b} of an edit of `{title}` is not in it or not taken out"
                    ));
                }
            }
        }
        for e in f.edits() {
            if sources.get(e.span.file).is_none_or(|f| e.span.end as usize > f.text().len()) {
                out.push(format!("{code}: the edit {:?} of `{title}` is outside its file", e.span));
                continue;
            }
            for at in [e.span.start, e.span.end] {
                if !is_boundary(e.span.file, at) {
                    out.push(format!("{code}: the edit {:?} of `{title}` does not end on a token boundary", e.span));
                    break;
                }
            }
        }
        match changes(sources, f.edits()) {
            Err(e) => out.push(format!("{code}: `{title}` cannot be applied: {e}")),
            Ok(false) => out.push(format!("{code}: `{title}` does not change the source")),
            Ok(true) => {}
        }
    }
    out
}

/// JSON shape of a span (spec §18.1): `end_line` is always there. The one
/// shape of a position in every `--json` document ([`json_span`]).
#[derive(Debug, Clone, Serialize)]
pub struct JsonSpan<'a> {
    file: std::borrow::Cow<'a, str>,
    line: u32,
    col: u32,
    end_line: u32,
    end_col: u32,
}

impl JsonSpan<'_> {
    pub fn range(&self) -> [u32; 4] {
        [self.line, self.col, self.end_line, self.end_col]
    }

    /// Keep a position in an interface after the source map is dropped.
    pub fn into_owned(self) -> JsonSpan<'static> {
        JsonSpan { file: self.file.into_owned().into(), ..self }
    }
}

impl std::fmt::Display for JsonSpan<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}:{}:{}", self.file, self.line, self.col)
    }
}

#[derive(Debug, Serialize)]
struct JsonDiagnostic<'a> {
    code: &'static str,
    message: &'a str,
    span: JsonSpan<'a>,
    #[serde(skip_serializing_if = "Option::is_none")]
    found: Option<&'a str>,
    /// Always there, also when empty; so is `notes` (§18.1, S-213).
    fixes: Vec<JsonFix<'a>>,
    notes: Vec<JsonNote<'a>>,
}

/// The one object `--json` prints, for every command (§18.1, S-215): the
/// diagnostics are its `diagnostics` array, an empty one when there is none;
/// the keys of `rest` (a command's own result, such as `onsa interface`'s)
/// are beside it in the same object.
#[derive(Debug, Serialize)]
struct JsonDocument<'a, T: Serialize> {
    diagnostics: Vec<JsonDiagnostic<'a>>,
    #[serde(flatten)]
    rest: &'a T,
}

#[derive(Debug, Serialize)]
struct JsonFix<'a> {
    title: &'a str,
    edits: Vec<JsonEdit<'a>>,
}

#[derive(Debug, Serialize)]
struct JsonEdit<'a> {
    span: JsonSpan<'a>,
    replace: &'a str,
}

/// A note (§18.1, S-213): `message`, and `span` only when it has a position.
#[derive(Debug, Serialize)]
struct JsonNote<'a> {
    message: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    span: Option<JsonSpan<'a>>,
}

/// The JSON of `span` (spec §18.1): the file's name as the source map has
/// it, lines and columns from 1, the end column not included.
pub fn json_span(sources: &SourceMap, span: Span) -> JsonSpan<'_> {
    let file = sources.file(span.file);
    let start = file.line_col(span.start);
    let end = file.line_col(span.end);
    JsonSpan { file: file.name().into(), line: start.line, col: start.col, end_line: end.line, end_col: end.col }
}

/// The order diagnostics are rendered in, in JSON and in text alike (the one
/// place of it; §18.1, S-234), as the indices of `diagnostics`: by the file
/// name as printed (code points, so neither the order of reading nor the
/// locale matters), then [`Diagnostic::order_in_file`]. In one file that is
/// the order of line, column, end line, end column, code and message:
/// [`SourceFile::line_col`] is strictly increasing on the offsets of the file
/// (on character boundaries, up to its length). Equal keys keep the order
/// they came in (the sort is stable). It can differ from the order of lines
/// and columns only for a range whose end lies past the end of its file, or
/// between two files of the same printed name; no path of the driver makes
/// either. Every reader that needs the printed order uses this.
pub fn printed_order(sources: &SourceMap, diagnostics: &[Diagnostic]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..diagnostics.len()).collect();
    order.sort_by_key(|&i| {
        let d = &diagnostics[i];
        (sources.file(d.span.file).name(), d.order_in_file())
    });
    order
}

/// The diagnostics in [`printed_order`].
fn sorted<'a>(sources: &SourceMap, diagnostics: &'a [Diagnostic]) -> Vec<&'a Diagnostic> {
    printed_order(sources, diagnostics).into_iter().map(|i| &diagnostics[i]).collect()
}

/// Render diagnostics as the JSON document of `--json` (spec §18.1, S-215):
/// one object whose `diagnostics` array is in [`printed_order`].
pub fn to_json(sources: &SourceMap, diagnostics: &[Diagnostic]) -> String {
    #[derive(Serialize)]
    struct Nothing {}
    to_json_document(sources, diagnostics, &Nothing {})
}

/// The JSON document of `--json` with a command's own result: the keys of
/// `rest` (which serializes as an object without a `diagnostics` key) beside
/// the `diagnostics` array of [`to_json`]. The one place of the document's
/// shape for every command.
pub fn to_json_document<T: Serialize>(sources: &SourceMap, diagnostics: &[Diagnostic], rest: &T) -> String {
    serde_json::to_string_pretty(&json_document(sources, diagnostics, rest)).expect("diagnostics serialize")
}

/// The same document as [`to_json_document`], for callers that choose their own JSON formatting.
pub fn json_document<'a, T: Serialize>(
    sources: &'a SourceMap,
    diagnostics: &'a [Diagnostic],
    rest: &'a T,
) -> impl Serialize + 'a {
    JsonDocument { diagnostics: json_diagnostics(sources, diagnostics), rest }
}

fn json_diagnostics<'a>(sources: &'a SourceMap, diagnostics: &'a [Diagnostic]) -> Vec<JsonDiagnostic<'a>> {
    sorted(sources, diagnostics)
        .into_iter()
        .map(|d| JsonDiagnostic {
            code: d.code.as_str(),
            message: &d.message,
            span: json_span(sources, d.span),
            found: d.found.as_deref(),
            fixes: d
                .fixes
                .iter()
                .map(|f| JsonFix {
                    title: f.title(),
                    edits: f
                        .edits()
                        .iter()
                        .map(|e| JsonEdit { span: json_span(sources, e.span), replace: &e.replace })
                        .collect(),
                })
                .collect(),
            notes: d
                .notes
                .iter()
                .map(|n| JsonNote { message: &n.message, span: n.span.map(|s| json_span(sources, s)) })
                .collect(),
        })
        .collect()
}

/// Render diagnostics for a terminal: `file:line:col: error[E0010]: message`,
/// in the order of the JSON ([`printed_order`]; `spec/tools.md` §4), with the
/// quoted line and the strings of the candidates shown by the module `quote`.
pub fn to_text(sources: &SourceMap, diagnostics: &[Diagnostic]) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    for d in sorted(sources, diagnostics) {
        let file = sources.file(d.span.file);
        let lc = file.line_col(d.span.start);
        let _ = writeln!(out, "{}:{}:{}: error[{}]: {}", file.name(), lc.line, lc.col, d.code.as_str(), d.message);
        if let Some(line) = file.line_text(lc.line) {
            let len = file.line_col(d.span.end.min(file.line_end(lc.line))).col.saturating_sub(lc.col);
            let at = (d.span.start - file.line_start(lc.line)) as usize;
            let (text, carets) = quote::line(line, at, (lc.col - 1) as usize, len as usize);
            let _ = writeln!(out, "  {text}\n  {carets}");
        }
        for fix in &d.fixes {
            let _ = writeln!(out, "  fix: {}", fix.title());
            for e in fix.edits() {
                let ef = sources.file(e.span.file);
                let elc = ef.line_col(e.span.start);
                let old = quote::visible(&ef.text()[e.span.start as usize..e.span.end as usize]);
                let replace = quote::visible(&e.replace);
                let what = match (old.is_empty(), replace.is_empty()) {
                    (true, _) => format!("insert `{replace}`"),
                    (false, true) => format!("remove `{old}`"),
                    (false, false) => format!("replace `{old}` with `{replace}`"),
                };
                let _ = writeln!(out, "    {}:{}:{}: {what}", ef.name(), elc.line, elc.col);
            }
        }
        for note in &d.notes {
            match note.span {
                Some(span) => {
                    let nf = sources.file(span.file);
                    let nlc = nf.line_col(span.start);
                    let _ = writeln!(out, "  note: {}:{}:{}: {}", nf.name(), nlc.line, nlc.col, note.message);
                }
                None => {
                    let _ = writeln!(out, "  note: {}", note.message);
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn voice() -> (SourceMap, FileId) {
        let mut sources = SourceMap::default();
        let f = sources.add("dsp/voice.onsa", "flow v() {\n  let f1 = resonator(src, vowel_f1, 80.0)\n}\n");
        (sources, f)
    }

    #[test]
    fn the_first_kept_is_the_first_in_the_file_and_the_one_before_of_two_at_one_place() {
        let at =
            |start, code, message: &str| Diagnostic::new(Stage::Flow, code, Span::new(FileId(0), start, 9), message);
        let shown = |d: &Option<Diagnostic>| d.as_ref().map(|d| (d.span.start, d.message.clone()));
        let (mut slot, none) = (None, &Bare::default());
        Diagnostic::keep_first(&mut slot, at(5, Code::E0811, "b"), none);
        Diagnostic::keep_first(&mut slot, at(7, Code::E0811, "c"), none);
        assert_eq!(shown(&slot), Some((5, "b".into())), "a later one is dropped");
        Diagnostic::keep_first(&mut slot, at(5, Code::E0811, "a"), none);
        assert_eq!(shown(&slot), Some((5, "a".into())), "at one place, the order of the code and the message");
        let kept = slot.clone().map(|d| d.with_found("kept"));
        let mut slot = kept;
        Diagnostic::keep_first(&mut slot, at(5, Code::E0811, "a"), none);
        assert_eq!(slot.and_then(|d| d.found), Some("kept".into()), "of two the same, the one kept");
        let ds = || {
            [at(3, Code::E0811, "x").with_found("1"), at(2, Code::E0811, "y"), at(2, Code::E0811, "y").with_found("3")]
        };
        let first = Diagnostic::first_in_file(ds(), none).unwrap();
        assert_eq!((first.span.start, first.found), (2, None), "the earlier in the list of two the same");
        assert!(Diagnostic::first_in_file([], none).is_none());
        let [x, y, _] = ds();
        assert_eq!(x.earlier(y, none).span.start, 2);
    }

    /// §18.1 (S-1317): the choice of a unit's diagnostic does not count the parentheses of an expression at the ends
    /// of a range, redundant or not, and leaves the ranges and the printed order as they are.
    #[test]
    fn the_choice_does_not_count_the_parentheses_of_an_expression_at_the_ends_of_a_range() {
        let f = FileId(0);
        let d = |start, end, code| Diagnostic::new(Stage::Flow, code, Span::new(f, start, end), "m");
        let first = |ds: Vec<Diagnostic>, bare: &Bare| {
            let first = Diagnostic::first_in_file(ds, bare).unwrap();
            (first.code, first.span.start, first.span.end)
        };
        // `mk(x).k at param` and `(mk(x).k) at param`: the E0810 of `mk(x)` and the E0815 of the `at`.
        let bare_form = vec![d(0, 16, Code::E0815), d(0, 5, Code::E0810)];
        assert_eq!(first(bare_form, &Bare::default()), (Code::E0810, 0, 5));
        let pair = Bare::new([(Span::new(f, 0, 9), Span::new(f, 1, 8))]);
        assert_eq!(first(vec![d(0, 18, Code::E0815), d(1, 6, Code::E0810)], &Bare::default()), (Code::E0815, 0, 18));
        assert_eq!(
            first(vec![d(0, 18, Code::E0815), d(1, 6, Code::E0810)], &pair),
            (Code::E0810, 1, 6),
            "the range stays"
        );
        // `(mk(x).k + x) at param`: parentheses that are not redundant are not counted either.
        let sum = Bare::new([(Span::new(f, 0, 13), Span::new(f, 1, 12))]);
        assert_eq!(first(vec![d(0, 22, Code::E0815), d(1, 6, Code::E0810)], &sum), (Code::E0810, 1, 6));
        // `((a) + b)`: to the innermost expression, at the start and at the end.
        let nested = Bare::new([(Span::new(f, 0, 9), Span::new(f, 1, 8)), (Span::new(f, 1, 4), Span::new(f, 2, 3))]);
        assert_eq!(Diagnostic::place(Span::new(f, 0, 9), &nested), (2, 8));
        assert_eq!(Diagnostic::place(Span::new(f, 1, 4), &nested), (2, 3));
        assert_eq!(Diagnostic::place(Span::new(f, 5, 8), &nested), (5, 8), "no parentheses at the ends");
        assert!(Diagnostic::place_before(Span::new(f, 0, 9), Span::new(f, 3, 4), &nested));
        // Three deep, `(((a) + b) + c)` and `(a + (b + (c)))`: through every pair, whichever the order of the table.
        let pairs = |p: &[(u32, u32, u32, u32)]| {
            Bare::new(p.iter().map(|&(a, b, c, d)| (Span::new(f, a, b), Span::new(f, c, d))))
        };
        let starts = pairs(&[(0, 15, 1, 14), (1, 10, 2, 9), (2, 5, 3, 4)]);
        assert_eq!(Diagnostic::place(Span::new(f, 0, 15), &starts), (3, 14));
        let ends = pairs(&[(0, 15, 1, 14), (5, 14, 6, 13), (10, 13, 11, 12)]);
        assert_eq!(Diagnostic::place(Span::new(f, 0, 15), &ends), (1, 12));
        // Another file's range is read as it is, and the printed order is that of the ranges.
        assert_eq!(Diagnostic::place(Span::new(FileId(1), 0, 9), &nested), (0, 9));
        assert_eq!(d(0, 18, Code::E0815).order_in_file(), (0, 18, "E0815", "m"));
    }

    #[test]
    fn json_shape_matches_spec() {
        let (sources, f) = voice();
        let text = sources.file(f).text();
        let start = text.find("resonator(").unwrap() as u32;
        let end = text.find(", 80.0)").unwrap() as u32 + ", 80.0)".len() as u32;
        let tilde = text.find("(src").unwrap() as u32;
        let d = Diagnostic::new(
            Stage::Flow,
            Code::E0811,
            Span::new(f, start, end),
            "`resonator` is a flow; calling it creates a stateful instance and needs `~`",
        )
        .with_found("resonator(src, vowel_f1, 80.0)")
        .with_fix(Fix::insert("add `~`", f, tilde, "~"));
        let json = to_json(&sources, &[d]);
        let doc: serde_json::Value = serde_json::from_str(&json).unwrap();
        let v = &doc["diagnostics"];
        assert_eq!(v[0]["code"], "E0811");
        assert_eq!(v[0]["span"]["file"], "dsp/voice.onsa");
        assert_eq!(v[0]["span"]["line"], 2);
        assert_eq!(v[0]["span"]["col"], 12);
        assert_eq!(v[0]["span"]["end_line"], 2);
        assert_eq!(v[0]["span"]["end_col"], 42);
        assert_eq!(v[0]["fixes"][0]["title"], "add `~`");
        let e = &v[0]["fixes"][0]["edits"][0];
        assert_eq!(e["replace"], "~");
        assert_eq!((&e["span"]["col"], &e["span"]["end_col"]), (&21.into(), &21.into()));
        assert_eq!(v[0]["notes"], serde_json::json!([]));
    }

    #[test]
    fn notes_have_a_message_and_a_span_only_when_placed() {
        let (sources, f) = voice();
        let d = Diagnostic::new(Stage::Syntax, Code::E0020, Span::new(f, 0, 4), "m")
            .with_fix(Fix::replace("t", Span::new(f, 0, 4), "fn"))
            .with_note(Span::new(f, 5, 6), "here")
            .with_rule("the rule");
        let doc: serde_json::Value = serde_json::from_str(&to_json(&sources, &[d])).unwrap();
        let v = &doc["diagnostics"];
        assert_eq!(v[0]["notes"][0]["message"], "here");
        assert_eq!(v[0]["notes"][0]["span"]["line"], 1);
        assert_eq!(v[0]["notes"][1], serde_json::json!({"message": "the rule"}));
    }

    #[test]
    fn no_diagnostic_is_an_object_with_an_empty_array() {
        let sources = SourceMap::default();
        let doc: serde_json::Value = serde_json::from_str(&to_json(&sources, &[])).unwrap();
        assert_eq!(doc, serde_json::json!({"diagnostics": []}));
    }

    #[test]
    fn a_command_result_is_beside_the_diagnostics_in_one_object() {
        #[derive(Serialize)]
        struct R {
            package: &'static str,
            modules: Vec<u32>,
        }
        let sources = SourceMap::default();
        let text = to_json_document(&sources, &[], &R { package: "p", modules: vec![1] });
        let doc: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(doc, serde_json::json!({"diagnostics": [], "package": "p", "modules": [1]}));
    }

    /// §18.1 (S-234): file string, line, column, end line, end column, code,
    /// message; not the order of the files' ids, the stage or the input.
    #[test]
    fn the_order_is_the_file_string_then_the_position_then_code_and_message() {
        let mut sources = SourceMap::default();
        let ab = sources.add("a/b.onsa", "xx\nyy\n");
        let a = sources.add("a.onsa", "xx\nyy\n");
        let d = |f, s, e, code, m: &str| Diagnostic::new(Stage::Syntax, code, Span::new(f, s, e), m);
        let ds = [
            d(ab, 0, 1, Code::E0002, "m"),
            d(a, 3, 4, Code::E0001, "m"),
            d(a, 0, 2, Code::E0002, "m"),
            d(a, 0, 1, Code::E0002, "n"),
            d(a, 0, 1, Code::E0002, "m"),
            d(a, 0, 1, Code::E0001, "z"),
        ];
        let got: Vec<(&str, u32, u32, &str, &str)> = sorted(&sources, &ds)
            .iter()
            .map(|d| (sources.file(d.span.file).name(), d.span.start, d.span.end, d.code.as_str(), d.message.as_str()))
            .collect();
        assert_eq!(
            got,
            [
                ("a.onsa", 0, 1, "E0001", "z"),
                ("a.onsa", 0, 1, "E0002", "m"),
                ("a.onsa", 0, 1, "E0002", "n"),
                ("a.onsa", 0, 2, "E0002", "m"),
                ("a.onsa", 3, 4, "E0001", "m"),
                ("a/b.onsa", 0, 1, "E0002", "m"),
            ]
        );
        let text = to_text(&sources, &ds);
        let heads: Vec<&str> = text.lines().filter(|l| !l.starts_with(' ')).collect();
        assert_eq!(heads[0], "a.onsa:1:1: error[E0001]: z");
        assert_eq!(heads[5], "a/b.onsa:1:1: error[E0002]: m");
    }

    /// [`printed_order`] compares byte offsets in a file: the same order as
    /// the lines and columns it prints (multibyte characters, CRLF, a lone
    /// `\r`, the end of the file), and equal keys keep the input's order.
    #[test]
    fn the_printed_order_is_the_order_of_lines_and_columns() {
        let mut sources = SourceMap::default();
        let text = "aé\r\nüx\ty\r\n\r\n漢字 z\rq\n";
        let f = sources.add("m.onsa", text);
        let g = sources.add("l.onsa", "é\n");
        let bounds: Vec<u32> = (0..=text.len() as u32).filter(|&o| text.is_char_boundary(o as usize)).collect();
        let mut ds = Vec::new();
        // Every range on character boundaries, from the last to the first, twice (with another
        // message the second time), and some of another file.
        for (k, &s) in bounds.iter().enumerate().rev() {
            for &e in bounds[k..].iter().rev() {
                ds.push(Diagnostic::new(Stage::Syntax, Code::E0001, Span::new(f, s, e), "m"));
                ds.push(Diagnostic::new(Stage::Syntax, Code::E0001, Span::new(f, s, e), "m"));
            }
        }
        ds.push(Diagnostic::new(Stage::Syntax, Code::E0001, Span::new(g, 2, 3), "m"));
        ds.push(Diagnostic::new(Stage::Syntax, Code::E0001, Span::new(g, 0, 2), "m"));
        let mut by_line_col: Vec<usize> = (0..ds.len()).collect();
        by_line_col.sort_by_key(|&i| {
            let file = sources.file(ds[i].span.file);
            let (s, e) = (file.line_col(ds[i].span.start), file.line_col(ds[i].span.end));
            (file.name(), s.line, s.col, e.line, e.col)
        });
        let got = printed_order(&sources, &ds);
        assert!(ds.len() > 300, "{} diagnostics", ds.len());
        assert_eq!(got, by_line_col);
        assert_eq!(&got[..2], [ds.len() - 1, ds.len() - 2], "l.onsa first, by its offsets");
    }

    #[test]
    fn overlap_rule() {
        let f = FileId(0);
        let e = |a, b| Edit::replace(Span::new(f, a, b), "x");
        let ov = |v: Vec<Edit>| overlap(&v.iter().collect::<Vec<_>>());
        assert_eq!(ov(vec![e(0, 2), e(2, 3)]), None, "touching");
        assert_eq!(ov(vec![e(0, 2), e(1, 3)]), Some((0, 1)));
        assert_eq!(ov(vec![e(1, 3), e(4, 5), e(0, 2)]), Some((2, 0)), "unsorted input: indexes into it");
        assert_eq!(ov(vec![e(1, 1), e(1, 3)]), None, "an insertion before a replacement");
        assert_eq!(ov(vec![e(1, 1), e(1, 1)]), Some((0, 1)), "two insertions at one place");
        assert_eq!(
            ov(vec![Edit::replace(Span::new(f, 0, 5), "x"), Edit::replace(Span::new(FileId(1), 1, 2), "y")]),
            None
        );
    }

    #[test]
    fn apply_edits_of_two_files() {
        let mut sources = SourceMap::default();
        let a = sources.add("a.onsa", "let mut x = 1");
        let b = sources.add("b.onsa", "BadName()");
        let edits = [Edit::replace(Span::new(a, 0, 7), "var"), Edit::replace(Span::new(b, 0, 7), "bad_name")];
        let out = apply(&sources, edits.iter()).unwrap();
        assert_eq!(out[&a], "var x = 1");
        assert_eq!(out[&b], "bad_name()");
        let bad = [Edit::replace(Span::new(a, 0, 7), "v"), Edit::replace(Span::new(a, 4, 5), "w")];
        assert!(apply(&sources, bad.iter()).is_err());
    }

    #[test]
    fn apply_mapped_keeps_where_the_edits_went() {
        let mut sources = SourceMap::default();
        let a = sources.add("a.onsa", "let mut x = 1 + y");
        let b = sources.add("b.onsa", "abc");
        // `mut ` removed, `1` replaced by `22`, `!` inserted at the end; `b` gets `[` at 1.
        let edits = [
            Edit::insert(a, 17, "!"),
            Edit::delete(Span::new(a, 4, 8)),
            Edit::replace(Span::new(a, 12, 13), "22"),
            Edit::insert(b, 1, "["),
        ];
        let out = apply_mapped(&sources, edits.iter()).unwrap();
        assert_eq!(out.texts[&a], "let x = 22 + y!");
        assert_eq!(out.texts[&b], "a[bc");
        // In the order given, each replacement's range in the new text.
        assert_eq!(out.ranges, [Span::new(a, 14, 15), Span::new(a, 4, 4), Span::new(a, 8, 10), Span::new(b, 1, 2)]);
        for (e, r) in edits.iter().zip(&out.ranges) {
            assert_eq!(&out.texts[&r.file][r.start as usize..r.end as usize], e.replace);
        }
        let m = |s: u32, e: u32| {
            let r = out.map_span(Span::new(a, s, e));
            (r.start, r.end)
        };
        assert_eq!(m(0, 3), (0, 3), "before every edit");
        assert_eq!(m(8, 9), (4, 5), "`x`, after the deletion");
        assert_eq!(m(5, 6), (4, 4), "inside the deleted range");
        assert_eq!(m(12, 13), (8, 10), "the replaced `1`");
        assert_eq!(m(10, 17), (6, 15), "an insertion at the end goes inside");
        let mut one = SourceMap::default();
        let t = one.add("t.onsa", "abc");
        let ins = [Edit::insert(t, 1, "X")];
        let at = apply_mapped(&one, ins.iter()).unwrap();
        assert_eq!(at.texts[&t], "aXbc");
        assert_eq!(at.map_span(Span::new(t, 1, 2)), Span::new(t, 1, 3), "an insertion at the start goes inside");
        assert_eq!(at.map_span(Span::new(t, 0, 1)), Span::new(t, 0, 2), "and at the end");
        assert_eq!(m(16, 17), (13, 15), "`y`, with the insertion at its end");
        assert_eq!(m(16, 16), (13, 13), "the start of `y`");
        assert_eq!(m(17, 17), (14, 15), "an empty range at an insertion covers it");
        assert_eq!(m(4, 8), (4, 4), "the deleted range");
        // A file no edit touches does not move.
        let c = sources.add("c.onsa", "x");
        assert_eq!(out.map_span(Span::new(c, 0, 1)), Span::new(c, 0, 1));
        // The same rule as `apply`.
        let bad = [Edit::replace(Span::new(a, 0, 7), "v"), Edit::replace(Span::new(a, 4, 5), "w")];
        assert!(apply_mapped(&sources, bad.iter()).is_err());
        let outside = [Edit::replace(Span::new(b, 2, 9), "v")];
        assert!(apply_mapped(&sources, outside.iter()).is_err());
        // On one text, as on its file of the map.
        let mine: Vec<&Edit> = edits.iter().filter(|e| e.span.file == a).collect();
        let text = apply_text_moved(a, sources.file(a).text(), &mine).unwrap();
        assert_eq!(text.texts[&a], out.texts[&a]);
        assert_eq!(text.ranges, out.ranges[..3]);
        assert_eq!(text.map_span(Span::new(a, 16, 16)), out.map_span(Span::new(a, 16, 16)));
        assert!(apply_text_moved(b, "abc", &[&outside[0]]).is_err());
    }

    #[test]
    fn fix_new_sorts_its_edits() {
        let f = FileId(0);
        let fix = Fix::new("t", vec![Edit::insert(f, 5, "]"), Edit::replace(Span::new(f, 1, 2), "[")]);
        assert_eq!(fix.edits()[0].span.start, 1);
    }

    /// The contract applies each candidate to the part of its file its edits
    /// span (R-398): over a file of many candidates, the bytes applied to are
    /// the sum of the candidates' ranges, not the file's length times their
    /// number; and a candidate that cannot be applied says what [`apply`] says.
    #[test]
    fn contract_applies_a_candidate_to_the_range_of_its_edits() {
        let n = 2000;
        let text: String = (0..n).map(|i| format!("let a{i:04} = {i}\n")).collect();
        let mut sources = SourceMap::default();
        let f = sources.add("a.onsa", &text);
        let g = sources.add("b.onsa", "let x = 1\n");
        let any = |_: FileId, _: u32| true;
        let (before, mut spans) = (WINDOWS.get(), 0);
        for (k, (at, _)) in text.match_indices("let a").enumerate() {
            let name = Span::new(f, at as u32 + 4, at as u32 + 9);
            // Every other candidate edits the two ends of its line.
            let fix = if k % 2 == 0 {
                Fix::replace("rename", name, "b")
            } else {
                let end = at as u32 + text[at..].find('\n').unwrap() as u32;
                Fix::new("t", vec![Edit::replace(name, "b"), Edit::insert(f, end, " // x")])
            };
            spans += fix.edits().iter().map(|e| e.span.end).max().unwrap() - name.start;
            let d = Diagnostic::new(Stage::Syntax, Code::E0002, name, "m").with_fix(fix);
            assert!(contract(&d, &sources, &any).is_empty(), "{:?}", contract(&d, &sources, &any));
        }
        let windows = WINDOWS.get() - before;
        assert_eq!(windows, spans as usize, "the windows of {n} candidates of a file of {} bytes", text.len());
        let bad = [
            vec![Edit::replace(Span::new(g, 0, 3), "var"), Edit::replace(Span::new(FileId(9), 0, 1), "y")],
            vec![
                Edit::replace(Span::new(g, 0, 3), "a"),
                Edit::replace(Span::new(f, 0, 3), "b"),
                Edit::replace(Span::new(f, 2, 5), "c"),
            ],
            vec![Edit::replace(Span::new(f, 4, 6), "a"), Edit::replace(Span::new(g, 8, 40), "b")],
            vec![Edit::replace(Span::new(g, 4, 5), "x"), Edit::replace(Span::new(g, 0, 3), "let")],
        ];
        for edits in bad {
            let message = match apply(&sources, &edits) {
                Err(e) => format!("E0002: `t` cannot be applied: {e}"),
                Ok(_) => "E0002: `t` does not change the source".to_string(),
            };
            let d = Diagnostic::new(Stage::Syntax, Code::E0002, Span::new(g, 0, 3), "m").with_fix(Fix::new("t", edits));
            assert!(contract(&d, &sources, &any).contains(&message), "{message}: {:?}", contract(&d, &sources, &any));
        }
    }

    #[test]
    fn contract_reports_what_is_missing() {
        let mut sources = SourceMap::default();
        let f = sources.add("a.onsa", "let mut x = 1");
        let any = |_: FileId, _: u32| true;
        let d = Diagnostic::new(Stage::Syntax, Code::E0020, Span::new(f, 0, 7), "m");
        let problems = contract(&d, &sources, &any);
        assert_eq!(problems.len(), 2, "{problems:?}");
        let d = d.with_fix(Fix::replace("write `var`", Span::new(f, 0, 7), "var")).with_rule("rule");
        assert!(contract(&d, &sources, &any).is_empty());
        // A form of E0020 a later stage finds needs no candidate (§18.1, R-301).
        let later = Diagnostic::new(Stage::Names, Code::E0020, Span::new(f, 0, 7), "m").with_rule("rule");
        assert!(contract(&later, &sources, &any).is_empty());
        let same = Diagnostic::new(Stage::Syntax, Code::E0002, Span::new(f, 0, 3), "m").with_fix(Fix::replace(
            "t",
            Span::new(f, 0, 3),
            "let",
        ));
        assert_eq!(contract(&same, &sources, &any).len(), 1, "a candidate that changes nothing");
        // The writer's text of an edit is in its replacement, and in what the candidate takes out (S-475).
        let marked = |edits: Vec<Edit>| {
            let fix = Fix::new("t", edits);
            (fix.moves(), Diagnostic::new(Stage::Syntax, Code::E0002, Span::new(f, 0, 3), "m").with_fix(fix))
        };
        let take = Edit::delete(Span::new(f, 0, 4));
        let put = |text: &str, parts: &[(u32, u32)]| Edit::insert(f, 8, text).with_writers(parts);
        let (moves, d) = marked(vec![take.clone(), put("let ", &[(0, 3)])]);
        assert!(moves && contract(&d, &sources, &any).is_empty(), "{:?}", contract(&d, &sources, &any));
        for (edits, why) in [
            (vec![put("let ", &[(0, 3)])], "nothing taken out"),
            (vec![take.clone(), put("let ", &[(0, 5)])], "outside the replacement"),
            (vec![take.clone(), put("let ", &[(1, 1)])], "empty"),
            (vec![take.clone(), put("let ", &[(0, 2), (1, 3)])], "overlapping"),
            (vec![take.clone(), put("lex ", &[(0, 3)])], "not the text taken out"),
        ] {
            assert_eq!(contract(&marked(edits).1, &sources, &any).len(), 1, "{why}");
        }
        // A move inserts nothing but the writer's text, blanks and `,`, and replaces nothing.
        assert!(marked(vec![take.clone(), put(", let ", &[(2, 5)])]).0);
        assert!(!marked(vec![take.clone(), put("if let", &[(3, 6)])]).0, "the compiler's text");
        assert!(!marked(vec![take.clone(), Edit::insert(f, 8, "let ")]).0, "no writer's text");
        assert!(!marked(vec![take, put("let ", &[(0, 3)]), Edit::replace(Span::new(f, 8, 9), "y")]).0);
        // Text put into a writer's text splits it; at its ends, it is outside.
        let mut e = put("abcd", &[(1, 3)]);
        e.put(2, "()");
        e.put(0, "<");
        e.put(e.replace.len(), ">");
        assert_eq!((e.replace.as_str(), e.writers()), ("<ab()cd>", &[(2, 3), (5, 6)][..]));
        let placed = Diagnostic::new(Stage::Syntax, Code::E0020, Span::new(f, 0, 7), "m")
            .with_fix(Fix::replace("write `var`", Span::new(f, 0, 7), "var"))
            .with_note(Span::new(f, 8, 9), "not a rule");
        assert_eq!(contract(&placed, &sources, &any).len(), 1, "a placed note is not the rule note");
        let long = Diagnostic::new(Stage::Syntax, Code::E0002, Span::new(f, 0, 3), "m").with_fix(Fix::replace(
            "write `[T,\n U]`",
            Span::new(f, 0, 3),
            "x",
        ));
        assert_eq!(contract(&long, &sources, &any).len(), 1, "a title of two lines");
        let empty =
            Diagnostic::new(Stage::Syntax, Code::E0002, Span::new(f, 0, 3), "m").with_fix(Fix::new("t", vec![]));
        assert!(!contract(&empty, &sources, &any).is_empty(), "a candidate without edits");
        let crossed = Diagnostic::new(Stage::Syntax, Code::E0002, Span::new(f, 0, 3), "m").with_fix(Fix::new(
            "t",
            vec![Edit::replace(Span::new(f, 0, 3), "a"), Edit::replace(Span::new(f, 2, 5), "b")],
        ));
        assert!(contract(&crossed, &sources, &any).iter().any(|p| p.contains("overlap")), "overlapping edits");
        let boundary = |_: FileId, o: u32| o != 1;
        let inside = Diagnostic::new(Stage::Syntax, Code::E0002, Span::new(f, 0, 3), "m").with_fix(Fix::replace(
            "t",
            Span::new(f, 1, 3),
            "x",
        ));
        assert_eq!(contract(&inside, &sources, &boundary).len(), 1, "an edit inside a token");
    }
}
