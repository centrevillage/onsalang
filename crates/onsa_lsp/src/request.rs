//! Onsa requests for the package of a document (§18.3, S-1526).
//! Both use the current text and return null if checking prevents the result.
//! Invalid parameters give -32602 and internal errors give -32603.
//!
//! - `onsa/interface` takes `{"textDocument":{"uri":"file:///main.onsa"}}` and
//!   returns the JSON object of `onsa interface --json` without a target.
//! - `onsa/flowPlan` takes `{"textDocument":{"uri":"file:///main.onsa"},"flow":"main.voice"}`.
//!   As in `graph`, a short name selects a flow in the document's module.
//!   A module-qualified name selects from the whole package. No export is
//!   required. If no unique flow matches, the result is null.
//!
//! `onsa/flowPlan` returns the [plan used for matching](onsa_driver::flow_plan::FlowPlan).
//! Only the following parts are promised (S-1506). Indices start at zero.
//! Each state type (a `flow` with its `inputs` stages, or a replica body)
//! has one set of `rows` in `bodies`, with the selected flow first. Children
//! refer to bodies by index. A row's position is its `key` (including the
//! list of `let` names or the output), `path` through stateful calls (`Arg`
//! with callee and argument index, `Cond` with modifier and condition index,
//! or `Par`) and `kind`.
//! Pieces refer to their head row. Types (`ty`) use `onsa interface` spelling.
//! Placement gives the region (`bulk` or fast), byte `offset` relative to the
//! containing type, byte `size` and any second `bulk_offset`. For `par~`,
//! `count` is the number of replicas and the referenced body's `fast` and
//! `bulk` are the widths in bytes of one replica. The rows omit fixed
//! fields. See `onsa/interface` for those fields and their placement.

use std::collections::BTreeMap;

use lsp_types::{
    CodeActionKind, CodeActionParams, DocumentFormattingParams, Range, TextDocumentPositionParams, TextEdit, Uri,
};
use onsa_diag::{FileId, SourceMap, Span};
use onsa_driver::{DocumentTree, command_error};
use serde_json::{Value, json};

use crate::{Input, check_file, diagnostics, overlay, range, to_path};

/// Editor URI, version and full text.
pub type Documents = BTreeMap<Uri, (i32, String)>;

pub fn texts(open: &Documents) -> Vec<(Uri, &str)> {
    open.iter().map(|(uri, (_, text))| (uri.clone(), text.as_str())).collect()
}

fn tree_path(path: &std::path::Path) -> Option<&str> {
    path.to_str()?.strip_prefix('/')
}

enum Workspace<'a> {
    Local(&'a Documents),
    Memory(DocumentTree<'a>),
}

impl Workspace<'_> {
    // The diagnostic check reports unreadable packages (S-1505).
    fn selected(&self, uri: &Uri) -> Option<(onsa_driver::Loaded, BTreeMap<std::path::PathBuf, Uri>)> {
        let (loaded, uris) = self.load(uri)?.ok()?;
        loaded.select(None).ok()?;
        Some((loaded, uris))
    }

    fn load(&self, uri: &Uri) -> Option<Input> {
        let path = to_path(uri)?;
        Some(match self {
            Self::Local(open) => overlay(&texts(open), uri, &path),
            Self::Memory(tree) => tree
                .read(tree_path(&path)?)?
                .and_then(onsa_driver::Loaded::from_input)
                .map(|loaded| (loaded, [(path, uri.clone())].into())),
        })
    }
}

/// One JSON-RPC message over a fresh tree (S-1504, S-1505).
pub fn messages(message: Value, tree: DocumentTree) -> Vec<Value> {
    let workspace = Workspace::Memory(tree);
    if message.get("id").is_some() {
        return vec![respond(message, &workspace)];
    }
    if matches!(
        message["method"].as_str(),
        Some("textDocument/didOpen" | "textDocument/didChange" | "textDocument/didSave")
    ) && let Some(name) = message["params"]["textDocument"]["uri"].as_str()
        && let Ok(uri) = name.parse()
        && let Some(input) = workspace.load(&uri)
    {
        return notifications(diagnostics(input, &uri));
    }
    vec![]
}

fn notifications(check: crate::Check) -> Vec<Value> {
    let notify = |method: &str, params: Value| json!({"jsonrpc":"2.0","method":method,"params":params});
    let mut messages = Vec::new();
    for (uri, diagnostics) in check.files {
        if let Some(ds) = diagnostics {
            messages.push(notify("textDocument/publishDiagnostics", json!({"uri":uri,"diagnostics":ds})));
        }
    }
    if let Some(message) = check.failure {
        messages.push(notify("window/showMessage", json!({"type":1,"message":message})));
    }
    messages
}

/// One JSON-RPC request and its response, without transport or session state.
pub fn handle(request: Value, open: &Documents) -> Value {
    respond(request, &Workspace::Local(open))
}

fn respond(mut request: Value, open: &Workspace) -> Value {
    let params = request.get_mut("params").map(Value::take).unwrap_or_default();
    let id = &request["id"];
    let error = |code: i32, message: &str| json!({"jsonrpc":"2.0", "id":id, "error":{"code":code, "message":message}});
    let invalid = || error(-32602, "Invalid params");
    let result = match request["method"].as_str() {
        Some(method @ ("onsa/interface" | "onsa/flowPlan")) => {
            let flow = if method == "onsa/flowPlan" {
                let Some(name) = params["flow"].as_str() else { return invalid() };
                Some(name)
            } else {
                None
            };
            serde_json::from_value(params["textDocument"]["uri"].clone()).map(|uri| package(open, uri, flow))
        }
        Some("textDocument/hover") => serde_json::from_value(params).map(|p| navigate(open, p, Navigation::Hover)),
        Some("textDocument/definition") => {
            serde_json::from_value(params).map(|p| navigate(open, p, Navigation::Definition))
        }
        Some("workspace/textDocumentContent") => {
            let Some(text) = params["uri"].as_str().and_then(std_text) else { return invalid() };
            Ok(Ok(json!({"text":text})))
        }
        Some("textDocument/formatting") => serde_json::from_value(params).map(|p| format(open, p)),
        Some("textDocument/codeAction") => serde_json::from_value(params).map(|p| actions(open, p)),
        _ => return error(-32601, "Method not found"),
    };
    match result {
        Err(_) => invalid(),
        Ok(Err(message)) => error(-32603, &message),
        Ok(Ok(result)) => json!({"jsonrpc":"2.0","id":id,"result":result}),
    }
}

fn document_file(open: &Workspace, loaded: &onsa_driver::Loaded, doc: &Uri) -> Option<FileId> {
    if let Some(root) = &loaded.root {
        // The package input publishes all files, so it normally has no focus.
        let path = to_path(doc)?;
        let path = match open {
            Workspace::Local(_) => onsa_driver::overlay_path(&path).ok()?,
            Workspace::Memory(_) => path,
        };
        loaded.modules.iter().find(|(id, _)| root.join(loaded.sources.file(*id).name()) == path)
    } else {
        loaded.modules.first()
    }
    .map(|&(file, _)| file)
}

fn package(open: &Workspace, uri: Uri, flow: Option<&str>) -> Result<Value, String> {
    let Some((mut loaded, _)) = open.selected(&uri) else { return Ok(Value::Null) };
    if let Some(name) = flow {
        loaded.focus = if name.contains('.') {
            None
        } else {
            let Some(file) = document_file(open, &loaded, &uri) else { return Ok(Value::Null) };
            Some(file)
        };
        // SPEC-GAP(S-1529): return the matching plan unchanged, without fixed fields.
        let plan = onsa_driver::flow_plan::plan_loaded(&mut loaded, name)
            .map_err(|e| command_error(e.render(&loaded.sources)))?;
        return serde_json::to_value(plan).map_err(command_error);
    }
    match onsa_driver::interface::interface_loaded(&mut loaded, None) {
        Ok(iface) => serde_json::from_str(&onsa_driver::render_json(&iface)).map_err(command_error),
        Err(onsa_driver::BuildError::Internal { sources, error }) => Err(command_error(error.render(&sources))),
        Err(_) => Ok(Value::Null),
    }
}

fn std_text(uri: &str) -> Option<&'static str> {
    // Editors may omit the empty authority when sending a definition URI back (S-1505).
    let path = uri.strip_prefix(crate::EMBEDDED_URI).or_else(|| uri.strip_prefix("onsa:/"))?;
    let name = path.strip_prefix(onsa_driver::STD_PACKAGE)?.strip_prefix('/')?;
    onsa_driver::std_modules().iter().find(|m| m.file == name).map(|m| m.text)
}

enum Navigation {
    Hover,
    Definition,
}

fn navigate(open: &Workspace, params: TextDocumentPositionParams, request: Navigation) -> Result<Value, String> {
    let doc = params.text_document.uri;
    let Some((mut loaded, uris)) = open.selected(&doc) else { return Ok(Value::Null) };
    let Some(file) = document_file(open, &loaded, &doc) else { return Ok(Value::Null) };
    let pos = params.position;
    let Some(offset) = loaded.sources.file(file).utf16_offset(pos.line, pos.character) else {
        return Ok(Value::Null);
    };
    let analyzed = onsa_driver::analyze_positions(&mut loaded).map_err(|e| command_error(e.render(&loaded.sources)))?;
    let sources = &loaded.sources;
    let hit = onsa_driver::guard(|| match request {
        Navigation::Definition => {
            let span = analyzed.definition_at(file, offset)?;
            let uri = crate::source_uri(&loaded, &uris, &doc, span.file);
            Some(json!({"uri":uri,"range":range(sources, span)}))
        }
        Navigation::Hover => {
            let (span, value) = analyzed.hover(sources, file, offset)?;
            Some(json!({"contents":{"kind":"plaintext","value":value},"range":range(sources, span)}))
        }
    })
    .map_err(|e| command_error(e.render(sources)))?;
    Ok(hit.unwrap_or(Value::Null))
}

fn format(open: &Workspace, params: DocumentFormattingParams) -> Result<Value, String> {
    let uri = params.text_document.uri;
    let Some(path) = to_path(&uri).filter(|p| p.as_os_str().as_encoded_bytes().ends_with(b".onsa")) else {
        return Ok(json!([]));
    };
    let text = match open {
        Workspace::Local(docs) => docs.get(&uri).map(|doc| doc.1.as_str()),
        Workspace::Memory(tree) => tree_path(&path).and_then(|name| tree.text(name)),
    };
    let Some(text) = text else { return Ok(json!([])) };
    let mut sources = SourceMap::default();
    let id = sources.add(onsa_driver::slash_path(&path), text);
    match onsa_driver::format_file(&sources, id) {
        Ok(onsa_driver::Formatted::Text(new)) if new != *text => {
            let all = range(&sources, Span::new(id, 0, text.len() as u32));
            Ok(json!([TextEdit::new(all, new)]))
        }
        Ok(_) => Ok(json!([])),
        Err(e) => Err(command_error(e.render(&sources))),
    }
}

// A cursor or an empty diagnostic touches either boundary. Nonempty ranges are half-open.
fn overlaps(a: Range, b: Range) -> bool {
    if a.start == a.end || b.start == b.end {
        a.start <= b.end && b.start <= a.end
    } else {
        a.start < b.end && b.start < a.end
    }
}

fn actions(open: &Workspace, params: CodeActionParams) -> Result<Value, String> {
    let doc = params.text_document.uri;
    let ctx = params.context;
    if ctx.diagnostics.is_empty()
        || ctx
            .only
            .is_some_and(|kinds| !kinds.contains(&CodeActionKind::EMPTY) && !kinds.contains(&CodeActionKind::QUICKFIX))
    {
        return Ok(json!([]));
    }
    let Some(input) = open.load(&doc) else { return Ok(json!([])) };
    let mut actions = Vec::new();
    let checked = check_file(input, &doc, |_, sources, d, uri| {
        if uri(d.span.file) == doc && overlaps(params.range, range(sources, d.span)) {
            for fix in &d.fixes {
                actions.push(quickfix(open, sources, fix, uri));
            }
        }
    })
    .map_err(command_error)?;
    match checked.failure {
        Some(message) => Err(message),
        None => Ok(Value::Array(actions)),
    }
}

fn quickfix(open: &Workspace, sources: &SourceMap, fix: &onsa_diag::Fix, uri: &dyn Fn(FileId) -> Uri) -> Value {
    let mut changes = BTreeMap::<_, Vec<TextEdit>>::new();
    for e in fix.edits() {
        changes.entry(uri(e.span.file)).or_default().push(TextEdit::new(range(sources, e.span), e.replace.clone()));
    }
    let changes: Vec<_> = changes
        .into_iter()
        .map(|(uri, edits)| {
            let version = match open {
                Workspace::Local(docs) => docs.get(&uri).map(|doc| doc.0),
                Workspace::Memory(_) => None,
            };
            json!({"textDocument":{"uri":uri,"version":version},"edits":edits})
        })
        .collect();
    json!({"title":fix.title(),"kind":"quickfix","edit":{"documentChanges":changes}})
}

#[cfg(test)]
mod tests {
    use super::*;
    use lsp_types::Position;

    #[test]
    fn internal_error_keeps_previous_diagnostics() {
        let failed = crate::Check {
            files: [("file:///x.onsa".parse().unwrap(), None)].into(),
            failure: Some("internal error".into()),
        };
        assert_eq!(
            notifications(failed),
            [json!({"jsonrpc":"2.0","method":"window/showMessage","params":{"type":1,"message":"internal error"}})]
        );
    }

    #[test]
    fn empty_diagnostic_and_cursor() {
        let pos = Position::new(0, 3);
        let point = Range::new(pos, pos);
        let before = Range::new(Position::default(), pos);
        let after = Range::new(pos, Position::new(0, 4));
        assert!(overlaps(point, point));
        assert!(overlaps(after, point));
        assert!(overlaps(before, point));
        assert!(overlaps(point, before));
        assert!(!overlaps(before, after));
    }

    #[test]
    fn flow_plan_scope() {
        let files = ["onsa.toml", "main.onsa", "dsp.onsa", "dsp/sub.onsa"]
            .map(|name| {
                let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("../../tests/spec/packages/flow_plan_scope")
                    .join(name);
                (name.to_owned(), std::fs::read_to_string(path).unwrap())
            })
            .into();
        let workspace = Workspace::Memory(DocumentTree::new(&files).unwrap());
        let plan = |doc: &str, name: &str| {
            let uri = format!("file:///{doc}").parse().unwrap();
            package(&workspace, uri, Some(name)).unwrap()
        };
        for (doc, expected) in [("main.onsa", "main.voice"), ("dsp.onsa", "dsp.voice")] {
            assert_eq!(plan(doc, "voice")["bodies"][0]["flow"], expected);
            assert_eq!(plan(doc, "dsp.sub.deep")["bodies"][0]["flow"], "dsp.sub.deep");
        }
        assert_eq!(plan("main.onsa", "only"), Value::Null);
        assert_eq!(plan("dsp/sub.onsa", "voice"), Value::Null);
    }

    #[test]
    fn one_candidate_two_files() {
        let mut sources = SourceMap::default();
        let a = sources.add("a.onsa", "日");
        let b = sources.add("b.onsa", "b");
        let uri = |id| format!("file:///{}", sources.file(id).name()).parse().unwrap();
        let open = [(uri(a), (9, "日".into()))].into();
        let fix =
            onsa_diag::Fix::new("both", vec![onsa_diag::Edit::insert(a, 3, "A"), onsa_diag::Edit::insert(b, 0, "B")]);
        let response = quickfix(&Workspace::Local(&open), &sources, &fix, &uri);
        let changes = response["edit"]["documentChanges"].as_array().unwrap();
        assert_eq!(changes.len(), 2);
        assert_eq!(changes[0]["textDocument"], json!({"uri":uri(a),"version":9}));
        assert_eq!(changes[1]["textDocument"], json!({"uri":uri(b),"version":null}));
        assert_eq!(changes[0]["edits"][0]["range"]["start"]["character"], 1);
        assert_eq!(changes[1]["edits"][0]["newText"], "B");
    }
}
