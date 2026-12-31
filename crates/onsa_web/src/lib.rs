//! In a Worker, use `new Compiler(module)` from onsa_web.js with the WebAssembly.Module
//! from `cargo web`. Only its `request(query)` is public (S-1504).
//! It returns a promise of the answer; requests run one at a time, in the order made.
//! When distributing the `.wasm`, include `LICENSE` and `THIRD-PARTY-NOTICES.txt`.
//! Nesting to the limit of §2.5 is promised in Chrome only (S-1504): Safari may give exit 101 from about 100 levels.
//! Each query is a fresh JSON object with a string `cmd` and exactly these fields.
//! Except for version, map and bug, supply `files` (relative slash paths to text, including
//! onsa.toml if present) and, except for lsp, optionally `path` (§15.1, default tree root).
//! Write `path` like a path in `files`, without `./`, `..` or a trailing slash.
//! For `build` and `interface`, only `source` and `wasm-worklet` targets with platform other than `"host"` are available.
//! All names and paths are strings. Unknown request fields, wrong types and invalid paths give exit 2.
//!
//! - `version` returns `text` as in onsa --version.
//! - `check` returns `diagnostics`, even on success. Optional boolean `flows` defaults to false.
//!   When true, exits 0 and 1 also return the `flows` array described below, possibly empty.
//!   This does not change `exit`, `diagnostics` or `note`.
//! - `fmt` requires `path` and returns the formatted `text`.
//! - `interface` accepts optional `target` and returns the --json object in `interface`.
//! - `graph` requires `flow` and returns DOT in `text`.
//! - `build` requires `target`, accepts boolean `html`
//!   and returns `files` (names to copied Uint8Arrays, excluding onsa_build.json).
//! - `audition` requires `flow` and returns one .wasm in `files` (§14.4) and a `plan`.
//!   The module exports `_params_default` only when all `param` inputs have defaults.
//!   Optional boolean `probes` defaults to false. True retains signals (not all, see below) and returns `probes` below.
//!   It may also return `copies` below, with the lines `build` gives them in `note`.
//! - `map` takes `old` and `new`, the two opaque `plan` values from `audition` passed back unchanged.
//!   Within each plan, `map` checks only shape (fields and types), indices and cycles,
//!   and makes no guarantees for altered offsets, sizes, row order, unknown fields or other edits.
//!   Pass the returned `map` ([driver::StateMap]) or null unchanged to `moveState(from, to, map)`
//!   in onsa_state.js (see its preconditions there). Only `plan.id` and the map's `from`, `to` and `init` are public.
//! - `lsp` takes one JSON-RPC `message` object and returns exit 0 and a `messages` array (possibly empty).
//!   Use `file:///<tree path>` for documents and `onsa:///std/…` for std.
//!   Formatting, code actions, hover, definition and workspace/textDocumentContent use the local
//!   server's request handlers. For the embedded std text, pass an empty `files` object.
//!   The same handlers serve `onsa/interface` and `onsa/flowPlan`. See the module docs
//!   in `onsa_lsp/src/request.rs` for their parameters, results and guaranteed plan fields.
//!   didOpen, didChange and didSave
//!   check the package immediately and return publishDiagnostics or window/showMessage on failure.
//!   Only `files` supplies user text. Nothing is retained. The IDE handles document versions (edits use null).
//! - `bug` simulates a compiler failure.
//!
//! The browser IDE waits for typing to stop. Edits during a check queue only the latest tree.
//! It clears stale diagnostics even when a check fails without diagnostics.
//! For audition the IDE clips to ±1 and replaces NaN with 0 before `destination`, leaving probe values unchanged.
//!
//! Answers always have `exit` (§18.2). Failures carry `diagnostics` (§18.1) or `error`
//! (2 for usage errors, 101 for compiler failures). After a trap the next call starts fresh.
//! `note` is optional. Wording of notes and errors may change. Ignore unknown answer fields.
//!
//! See `crates/onsa_web/samples/` for request and answer pairs. The samples mark wording as `<text>`,
//! versions as `<version>`, artifacts as `<bytes>`, layout numbers as `<number>` and plan IDs as `<id>`.
//! Only public plan and map fields are shown. In a sample map request, `@0.plan` means the full
//! plan from pair 0 in the same file (zero-based). For the tables in the generated `.wasm`, see
//! `crates/onsa_tests/tests/data/wasm_section/`.
//!
//! # Audition probes (S-1504, tools §6)
//! `probes` is an array of state types, root first, numbered like the opaque plan.
//! Each has `signals` and `parts`. All offsets and sizes are bytes relative to the containing state.
//! A part gives its §11.6 `name`, child `body` index, `offset` and `replicas` (null or [count, stride]).
//! A signal gives `names` (binding path), `ty`, local `stage` (clock text or "constant") and §18.1 `span`.
//! It has `offset`, `size`, `mark` (Bool offset) and `shape`, or a `reason` ("function", "zero size" or "large").
//! More `reason` values may come. A large signal is above a threshold that is not promised.
//! Retaining a signal costs a copy of its size at each step of its stage.
//! Read only when the mark is true. The last computed value survives reset. Maps work in either
//! direction with ordinary builds and leave retained values and marks as initialized.
//!
//! `shape` indexes its own array from 0. A node is "Enum", "Char", "Unit", or a single-key object.
//! `Leaf` holds "Bool", {"Int":"U32"} or {"Float":"F32"} etc. `Fields` lists [name, byte offset, node]
//! relative to the record (tuple names are decimal indices). `Array` and `Burst` hold [count, byte stride,
//! element node]. A burst is one frame of sample * N in time order.
//!
//! # Audition copies (S-1539)
//! `copies` lists large aggregate copies left in the selected flow (§12.7), not those `probes` adds.
//! Each has a §18.1 `span`, its size in `bytes` on wasm32 and its `stage` (clock text as in `probes`).
//! Without `stage`, the copy is in `process`, in no stage. Spans are positions in the `files` text,
//! or in a std file not in `files` (as in the `note` of `build`).
//! The threshold, which copies are listed, order, duplicates and wording are not promised.
//! No `copies` does not mean no copy.
//!
//! # Flow declarations (S-1530)
//! A source file selects just its declarations. A directory, onsa.toml or no path selects
//! the whole package. Order is by module path, then source order, including private and
//! unexported flows, excluding std. Missing values are omitted, never null.
//! All spans are `[line, column, end line, end column]` (§18.1, one-based Unicode scalar
//! positions, exclusive end), including parentheses around a pattern.
//!
//! Each flow has a qualified `path`, source `file`, `name`, boolean `export` (has `@export`),
//! declaration `span` (including attributes, excluding doc comments), `name_span`, `inputs`,
//! `out` and `lets`. Boolean `read` says whether the body was parsed. Only then is
//! `body_span` present, including the braces. Otherwise `lets` is empty.
//! Each input has a `name` and its `span`. Inputs and `out` give `ty` and `clock` as strings
//! when known from the signature, even on body errors.
//!
//! `lets` lists all direct let statements in source order, even without a plan.
//! Each has its `span`, the pattern's `name_span` and the bound `names` in source order
//! (empty for `_`). `ty` and `clock` appear independently as far as analysis reached.
//! An annotation can supply a type even after an error. Constants and lets with E0815 omit the clock.
//!
//! On inputs, outputs and lets whose `ty` is a non-generic named struct, `fields` lists
//! visible direct fields as `[name, type]` in declaration order. Types (including field
//! types) and clocks use the spelling of `interface` from the enclosing flow's module.
//!
//! Each let's `value` and the body's final expression (`output`, if present) are flat
//! arrays of boxes. The first covers the whole expression. Nested calls follow in
//! order of call depth, then source order. Every box has a `span` (including grouping
//! parentheses and modifiers) and a `kind`. Treat unknown kinds as `expr`.
//!
//! - `flow` is a call with ~, even if unresolved. A resolved call gives the qualified
//!   `flow` and the declared `out` before modifiers.
//! - `delay` is a built-in delay. Both call kinds give the written `name`, `args`
//!   and `modifiers` in order from the receiver. Each modifier has its `name` without
//!   ~, the name's `span` and its own `args`. Each argument has a `span` and `reads`.
//!   Only an argument matching a flow input gives a `port` (that input without its span).
//! - `expr` covers everything else, including par, match and modifiers on values without a call box.
//!
//! `reads` lists occurrences of input and direct let names in source order, including
//! repeats. Each belongs only to the innermost box. A read has a `name`, its `fields`
//! (including tuple indices as strings) and a `span` through the last field, including
//! any `^` and parentheses around the base even for a name alone. Array indexing
//! reads the base and index separately. `whole` marks a read that alone
//! makes up the value or argument. `back` marks a read in the saved argument of a
//! delay, at least a tick later. A par body inherits this delay. A nested call reads its own arguments at its own time.
//! Modifier arguments read at the time of the enclosing expression.
//! False `whole` and `back` and empty `fields`, `reads`, `args` and `modifiers` are omitted.

use std::collections::BTreeMap;

use onsa_diag::{Diagnostic, SourceMap};
use onsa_driver::flow_plan::{FlowPlan, probes::ProbeBody};
use onsa_driver::{self as driver, BuildError, Formatted, Loaded, Outcome, Takes};
use serde::{Deserialize, Serialize};

#[cfg(target_arch = "wasm32")]
mod wasm;

type Files = BTreeMap<String, String>;

// Optional strings may be omitted, but JSON null is not a string.
#[derive(Default)]
struct Optional(Option<String>);

impl<'de> Deserialize<'de> for Optional {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        String::deserialize(d).map(|s| Self(Some(s)))
    }
}

#[derive(Deserialize)]
#[serde(tag = "cmd", rename_all = "lowercase", deny_unknown_fields)]
enum Request {
    Version {},
    Lsp {
        files: Files,
        message: serde_json::Map<String, serde_json::Value>,
    },
    Check {
        files: Files,
        #[serde(default)]
        path: Optional,
        #[serde(default)]
        flows: bool,
    },
    Fmt {
        files: Files,
        path: String,
    },
    Interface {
        files: Files,
        #[serde(default)]
        path: Optional,
        #[serde(default)]
        target: Optional,
    },
    Graph {
        files: Files,
        #[serde(default)]
        path: Optional,
        flow: String,
    },
    Build {
        files: Files,
        #[serde(default)]
        path: Optional,
        target: String,
        #[serde(default)]
        html: bool,
    },
    Audition {
        files: Files,
        #[serde(default)]
        path: Optional,
        flow: String,
        #[serde(default)]
        probes: bool,
    },
    Map {
        old: FlowPlan,
        new: FlowPlan,
    },
    Bug {},
}

/// File values in `json` index `blobs`.
pub struct Answer {
    pub json: String,
    pub blobs: Vec<Vec<u8>>,
}

#[derive(Serialize)]
struct Fields {
    exit: u8,
    #[serde(skip_serializing_if = "Option::is_none")]
    note: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    plan: Option<FlowPlan>,
    #[serde(skip_serializing_if = "Option::is_none")]
    probes: Option<Vec<ProbeBody>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    copies: Option<Vec<Copied>>,
    #[serde(flatten)]
    output: Option<Output>,
}

/// A copy of `audition` (S-1539).
#[derive(Serialize)]
struct Copied {
    span: onsa_diag::JsonSpan<'static>,
    bytes: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    stage: Option<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "lowercase")]
enum Output {
    Flows(Vec<driver::flows::Flow>),
    Text(String),
    Messages(Vec<serde_json::Value>),
    Error(String),
    Files(BTreeMap<String, usize>),
    Map(Option<driver::StateMap>),
}

fn plain(outcome: Outcome, result: Output) -> Answer {
    let fields =
        Fields { exit: outcome.code(), note: None, plan: None, probes: None, copies: None, output: Some(result) };
    Answer { json: serde_json::to_string(&fields).expect("answer serializes"), blobs: vec![] }
}

fn document(s: &SourceMap, d: &[Diagnostic], fields: &impl Serialize) -> String {
    serde_json::to_string(&onsa_diag::json_document(s, d, fields)).expect("diagnostics serialize")
}

fn diagnostics(
    s: &SourceMap,
    d: &[Diagnostic],
    outcome: Outcome,
    note: Option<String>,
    output: Option<Output>,
) -> Answer {
    let fields = Fields { exit: outcome.code(), note, plan: None, probes: None, copies: None, output };
    Answer { json: document(s, d, &fields), blobs: vec![] }
}

fn artifacts(
    files: Vec<(String, Vec<u8>)>,
    note: Option<String>,
    plan: Option<FlowPlan>,
    probes: Option<Vec<ProbeBody>>,
    copies: Option<Vec<Copied>>,
) -> Answer {
    let mut names = BTreeMap::new();
    let mut blobs = Vec::new();
    for (name, bytes) in files {
        names.insert(name, blobs.len());
        blobs.push(bytes);
    }
    let fields = Fields { exit: Outcome::Ok.code(), note, plan, probes, copies, output: Some(Output::Files(names)) };
    Answer { json: serde_json::to_string(&fields).expect("answer serializes"), blobs }
}

pub fn answer(request: &str) -> Answer {
    match driver::guard_on_stack(|| run(request)) {
        Ok(Ok(a)) => a,
        Ok(Err(BuildError::Usage(error))) => plain(Outcome::CannotWork, Output::Error(error)),
        Ok(Err(
            BuildError::Diagnostics { sources, diagnostics: d } | BuildError::Manifest { sources, diagnostics: d, .. },
        )) => diagnostics(&sources, &d, Outcome::of(&d), None, None),
        Ok(Err(BuildError::Internal { sources, error })) => {
            plain(Outcome::Internal, Output::Error(error.render(&sources)))
        }
        Err(e) => plain(Outcome::Internal, Output::Error(e.render(&SourceMap::default()))),
    }
}

fn load(files: Files, path: Optional, takes: Takes) -> Result<Loaded, BuildError> {
    driver::read_tree(&files, path.0.as_deref(), takes).and_then(Loaded::from_input).map_err(BuildError::Usage)
}

fn package(files: Files, path: Optional) -> Result<Loaded, BuildError> {
    let loaded = load(files, path, Takes::AnyPath)?;
    loaded.select(None)?;
    Ok(loaded)
}

fn run(request: &str) -> Result<Answer, BuildError> {
    use Request::*;
    if !request.trim_start().starts_with('{') {
        return Err(BuildError::Usage("expected a JSON object".into()));
    }
    let query = serde_json::from_str(request).map_err(|e| BuildError::Usage(e.to_string()))?;
    let text = |t: String| plain(Outcome::Ok, Output::Text(t));
    let internal = |s: &SourceMap, e| BuildError::Internal { sources: s.clone(), error: Box::new(e) };
    Ok(match query {
        Version {} => text(format!("onsa {}\n", *driver::VERSION)),
        Lsp { files, message } => {
            let tree = driver::DocumentTree::new(&files).map_err(BuildError::Usage)?;
            plain(Outcome::Ok, Output::Messages(onsa_lsp::messages(message.into(), tree)))
        }
        Bug {} => onsa_diag::internal::bug(None, "requested compiler failure"),
        Check { files, path, flows } => {
            let mut loaded = package(files, path)?;
            let (analyzed, r) = driver::check_with_analysis(&mut loaded).map_err(|e| internal(&loaded.sources, e))?;
            let outcome = Outcome::of(&r.diagnostics);
            let output = (flows && matches!(outcome, Outcome::Ok | Outcome::Problems))
                .then(|| Output::Flows(driver::flows::declarations(&loaded, &analyzed)));
            diagnostics(&loaded.sources, &r.diagnostics, outcome, r.note(), output)
        }
        Fmt { files, path } => {
            let source = driver::tree_file(&files, &path).map_err(BuildError::Usage)?;
            let mut s = SourceMap::default();
            let file = s.add(path, source.to_string());
            match driver::format_file(&s, file).map_err(|e| internal(&s, e))? {
                Formatted::Text(t) => text(t),
                Formatted::Syntax(d) => diagnostics(&s, &d, Outcome::CannotWork, None, None),
            }
        }
        Interface { files, path, target } => {
            let mut loaded = load(files, path, Takes::AnyPath)?;
            let selected = match target.0 {
                Some(name) => Some(driver::build::web_target(&loaded, &name)?.settings),
                None => loaded.select(None)?,
            };
            let iface = driver::interface::interface_loaded(&mut loaded, selected.as_ref())?;
            let doc = driver::interface::json(&iface, &loaded.sources);
            let text = serde_json::to_string(&doc).expect("interface serializes");
            let json = format!(r#"{{"exit":{},"interface":{text}}}"#, Outcome::Ok.code());
            Answer { json, blobs: vec![] }
        }
        Graph { files, path, flow } => text(driver::graph::graph_loaded(&mut package(files, path)?, &flow)?),
        Build { files, path, target, html } => {
            let mut loaded = load(files, path, Takes::Package)?;
            let (_, files, note) = driver::build::web(&mut loaded, target, html)?;
            artifacts(
                files,
                note.map(|n| driver::build::notes(Some(&n)).collect::<Vec<_>>().join("\n")),
                None,
                None,
                None,
            )
        }
        Audition { files, path, flow, probes } => {
            let mut loaded = package(files, path)?;
            let analyzed = driver::graph::analyze_clean(&mut loaded)?;
            let a = driver::audition_with_probes(&loaded, &analyzed, &flow, driver::AuditionForm::Wasm, probes)?;
            let root = a.root();
            let (plan, table) = driver::flow_plan::with_probes(
                a.revised.as_deref().unwrap_or(&analyzed),
                &a.module,
                root,
                probes.then_some(&loaded.sources),
            )
            .map_err(|e| internal(&loaded.sources, e))?;
            // Of the writer's code as `build` lowers it, not of the probes (S-1539 (3)).
            let plain = probes.then(|| driver::audition_module(&loaded, &analyzed, &flow)).transpose()?;
            let (noted, lines) = driver::copies::audition_notes(plain.as_ref().unwrap_or(&a.module), &loaded.sources);
            let note = lines.join("\n");
            let copies = noted.into_iter().map(|c| Copied {
                span: onsa_diag::json_span(&loaded.sources, c.span).into_owned(),
                bytes: c.bytes,
                stage: c.stage.map(|s| s.shown(c.span)),
            });
            let copies = Some(copies.collect::<Vec<_>>()).filter(|c| !c.is_empty());
            artifacts(a.files, copies.is_some().then_some(note), Some(plan), probes.then_some(table), copies)
        }
        Map { old, new } => {
            for plan in [&old, &new] {
                plan.check_indices().map_err(|e| BuildError::Usage(e.into()))?;
            }
            plain(Outcome::Ok, Output::Map(driver::state_map(&old, &new)))
        }
    })
}
