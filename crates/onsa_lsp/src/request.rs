use std::collections::BTreeMap;

use lsp_types::{CodeActionKind, CodeActionParams, DocumentFormattingParams, Range, TextEdit, Uri};
use onsa_diag::{FileId, SourceMap, Span};
use onsa_driver::command_error;
use serde_json::{Value, json};

use crate::{check_file, range, to_path};

/// Editor URI, version and full text.
pub type Documents = BTreeMap<Uri, (i32, String)>;

pub fn texts(open: &Documents) -> Vec<(Uri, &str)> {
    open.iter().map(|(uri, (_, text))| (uri.clone(), text.as_str())).collect()
}

/// One JSON-RPC request and its response, without transport or session state.
pub fn handle(mut request: Value, open: &Documents) -> Value {
    let params = request.get_mut("params").map(Value::take).unwrap_or_default();
    let id = &request["id"];
    let error = |code: i32, message: &str| json!({"jsonrpc":"2.0", "id":id, "error":{"code":code, "message":message}});
    let result = match request["method"].as_str() {
        Some("textDocument/formatting") => serde_json::from_value(params).map(|p| format(open, p)),
        Some("textDocument/codeAction") => serde_json::from_value(params).map(|p| actions(open, p)),
        _ => return error(-32601, "Method not found"),
    };
    match result {
        Err(_) => error(-32602, "Invalid params"),
        Ok(Err(message)) => error(-32603, &message),
        Ok(Ok(result)) => json!({"jsonrpc":"2.0","id":id,"result":result}),
    }
}

fn format(open: &Documents, params: DocumentFormattingParams) -> Result<Value, String> {
    let uri = params.text_document.uri;
    let Some((_, text)) = open.get(&uri) else { return Ok(json!([])) };
    let Some(path) = to_path(&uri).filter(|p| p.as_os_str().as_encoded_bytes().ends_with(b".onsa")) else {
        return Ok(json!([]));
    };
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

fn actions(open: &Documents, params: CodeActionParams) -> Result<Value, String> {
    let doc = params.text_document.uri;
    let ctx = params.context;
    if ctx.diagnostics.is_empty() || ctx.only.is_some_and(|kinds| !kinds.contains(&CodeActionKind::QUICKFIX)) {
        return Ok(json!([]));
    }
    let Some(path) = to_path(&doc) else { return Ok(json!([])) };
    let mut actions = Vec::new();
    let checked = check_file(&texts(open), &doc, &path, |_, sources, d, uri| {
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

fn quickfix(open: &Documents, sources: &SourceMap, fix: &onsa_diag::Fix, uri: &dyn Fn(FileId) -> Uri) -> Value {
    let mut changes = BTreeMap::<_, Vec<TextEdit>>::new();
    for e in fix.edits() {
        changes.entry(uri(e.span.file)).or_default().push(TextEdit::new(range(sources, e.span), e.replace.clone()));
    }
    let changes: Vec<_> = changes
        .into_iter()
        .map(|(uri, edits)| {
            let version = open.get(&uri).map(|doc| doc.0);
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
    fn one_candidate_two_files() {
        let mut sources = SourceMap::default();
        let a = sources.add("a.onsa", "日");
        let b = sources.add("b.onsa", "b");
        let uri = |id| format!("file:///{}", sources.file(id).name()).parse().unwrap();
        let open = [(uri(a), (9, "日".into()))].into();
        let fix =
            onsa_diag::Fix::new("both", vec![onsa_diag::Edit::insert(a, 3, "A"), onsa_diag::Edit::insert(b, 0, "B")]);
        let response = quickfix(&open, &sources, &fix, &uri);
        let changes = response["edit"]["documentChanges"].as_array().unwrap();
        assert_eq!(changes.len(), 2);
        assert_eq!(changes[0]["textDocument"], json!({"uri":uri(a),"version":9}));
        assert_eq!(changes[1]["textDocument"], json!({"uri":uri(b),"version":null}));
        assert_eq!(changes[0]["edits"][0]["range"]["start"]["character"], 1);
        assert_eq!(changes[1]["edits"][0]["newText"], "B");
    }
}
