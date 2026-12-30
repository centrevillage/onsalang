//! The notes of `onsa build` on the large aggregate copies left after
//! omission (S-1520, §12.7): read from the record of Core (`Module.moves`,
//! [`onsa_core::lower::moves::runs`]). Neither the threshold nor the text is
//! promised (spec/tools.md §4). A backend adds copies of its own that are not
//! in the record (an argument the C passes by value), so no line does not
//! mean no copy.
mod stack;

pub use stack::audition_notes;

use std::collections::{BTreeMap, BTreeSet, HashMap};

use onsa_core::{CopyWhy, FlowMeta, FnId, Module, MoveKind};
use onsa_diag::{SourceMap, Span};
use onsa_sema::clock::{ClockStage, Ratio};

/// The size, in bytes on the target, from which a copy left is noted. Not
/// promised (S-1520 (2)).
pub const NOTED_COPY_BYTES: u32 = 1024;

/// One line of the notes: the copies at one place in one stage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotedCopy {
    pub file: String,
    pub line: u32,
    pub col: u32,
    /// The range of the copy of `bytes` (`audition`, S-1539).
    pub span: Span,
    /// The largest of the copies there (of instances of a generic, of the
    /// replicas of a `par`).
    pub bytes: u32,
    /// The stage its root runs at; none of a copy in `process` that no stage
    /// reaches (an event read there).
    pub stage: Option<ClockStage>,
    pub flows: BTreeSet<String>,
    pub what: String,
    /// Where the copy is needed, as `file:line:col` (S-1520 (4)).
    pub why: Option<CopyWhy<String>>,
}

/// The copies of `NOTED_COPY_BYTES` or more of the exported flows, in every
/// stage but `init` and `reset`, one per place and stage, by file, line and
/// column, and of a place and stage one per reason (S-1520 D2).
pub fn noted_copies(m: &Module, sources: &SourceMap) -> Vec<NotedCopy> {
    let exported = || m.exports.flows.iter().map(|&(_, i)| &m.flows[i]);
    let of_flow: HashMap<FnId, &FlowMeta> =
        exported().flat_map(|fl| fl.fns.generated().map(move |f| (f, fl))).collect();
    let process: HashMap<FnId, &FlowMeta> =
        exported().flat_map(|fl| fl.fns.processes().chain(fl.fns.process_inplace).map(move |g| (g, fl))).collect();
    let mut lines: BTreeMap<_, NotedCopy> = BTreeMap::new();
    for (site, runs) in m.moves.iter().zip(onsa_core::lower::moves::runs(m)) {
        let bytes = onsa_core::size_align(m, site.ty).0;
        if bytes < NOTED_COPY_BYTES {
            continue;
        }
        let in_process = runs.is_empty().then(|| process.get(&site.fn_).map(|fl| (*fl, None))).flatten();
        let staged = runs.iter().filter_map(|&(root, stage, _)| {
            stage.filter(|s| *s != ClockStage::Init).and_then(|s| Some((*of_flow.get(&root)?, Some(s))))
        });
        let file = sources.file(site.span.file);
        let at = file.line_col(site.span.start);
        let why = site.why.map(|w| {
            w.map(|s| {
                let (f, at) = (sources.file(s.file), sources.file(s.file).line_col(s.start));
                format!("{}:{}:{}", f.name(), at.line, at.col)
            })
        });
        for (fl, stage) in staged.chain(in_process) {
            let key = (file.name().to_string(), at.line, at.col, stage, why.clone());
            let line = lines.entry(key).or_insert_with(|| NotedCopy {
                file: file.name().into(),
                line: at.line,
                col: at.col,
                span: site.span,
                bytes,
                stage,
                flows: BTreeSet::new(),
                what: what(&file.text()[site.span.start as usize..site.span.end as usize], site.kind),
                why: why.clone(),
            });
            if bytes > line.bytes {
                (line.bytes, line.span) = (bytes, site.span);
            }
            line.flows.insert(fl.name.clone());
        }
    }
    lines.into_values().collect()
}

/// The lines of the notes, as `build` adds them.
pub fn notes(m: &Module, sources: &SourceMap) -> Vec<String> {
    stack::notes(m, sources, noted_copies(m, sources))
}

fn what(text: &str, kind: MoveKind) -> String {
    let word = |w: &str| {
        w.starts_with(|c: char| c.is_alphabetic() || c == '_') && w.chars().all(|c| c.is_alphanumeric() || c == '_')
    };
    if text.len() <= 40 && text.split('.').all(word) {
        return format!("`{text}`");
    }
    match kind {
        MoveKind::Copy => "the value here",
        MoveKind::Branch => "the value chosen here",
        MoveKind::Payload => "the payload taken here",
        MoveKind::MoveArg => "the value given by `move` here",
    }
    .into()
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Entry {
    Flow,
    Reset,
    Function,
}

impl NotedCopy {
    // A copy in a branch, a `when~` or a loop need not run each time its
    // stage does: the text says when the stage runs, not the copy.
    pub fn shown(&self) -> String {
        self.render(Entry::Flow, "is copied", "§12.7")
    }

    fn render(&self, entry: Entry, action: &str, section: &str) -> String {
        let size = |b: u32| {
            let (v, unit) =
                if b >= 1 << 20 { (f64::from(b) / f64::from(1 << 20), "MiB") } else { (f64::from(b) / 1024.0, "KiB") };
            if v < 10.0 { format!("{:.1} {unit}", v).replace(".0 ", " ") } else { format!("{v:.0} {unit}") }
        };
        let flows: Vec<_> = self.flows.iter().map(|f| format!("`{f}`")).collect();
        let when = match self.stage {
            None => "in `process`".into(),
            Some(ClockStage::Tick(Ratio(0))) => "in the stage that runs every sample".into(),
            Some(ClockStage::Tick(r)) => {
                let Some(n) = r.n() else {
                    onsa_diag::internal::bug(None, format!("the ratio of {r:?} out of the text"))
                };
                if r.slower_than_body() {
                    format!("in the stage that runs every {n} samples (sample / {n})")
                } else {
                    format!("in the stage that runs {n} times per sample (sample * {n})")
                }
            }
            Some(ClockStage::Param) => "in the stage at the param rate (once per process call)".into(),
            Some(ClockStage::Event(_)) => "in the stage of an event (once per event)".into(),
            Some(ClockStage::Init) if entry == Entry::Reset => "in `reset`".into(),
            Some(ClockStage::Init) => "in `init`".into(),
        };
        let (file, line, col, what, b) = (&self.file, self.line, self.col, &self.what, size(self.bytes));
        let s = if flows.len() == 1 { "" } else { "s" };
        // Not of the order in time: a write and a read of one statement.
        let why = match &self.why {
            None => String::new(),
            Some(CopyWhy::Written { write, read: Some(r) }) => {
                format!("; its place is written at {write} while it is read at {r}")
            }
            Some(CopyWhy::Written { write, read: None }) => format!("; the copy is written at {write}"),
            Some(CopyWhy::Chosen(c)) => format!("; the arm at {c} takes the value from another place"),
        };
        let roots = flows.join(", ");
        let context = match entry {
            Entry::Function => format!("exported function{s} {roots}"),
            _ => format!("flow{s} {roots}, {when}"),
        };
        format!("{file}:{line}:{col}: {what} ({b}) {action} in {context}{why} ({section})")
    }
}
