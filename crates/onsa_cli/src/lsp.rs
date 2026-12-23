//! The stdio language server (§18.2, S-1505).
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

use lsp_server::{Connection, Message, Notification, Response};
use lsp_types::{DidChangeTextDocumentParams, DidOpenTextDocumentParams, TextDocumentIdentifier, Uri};
use onsa_driver::Outcome;
use onsa_lsp::{Check, Documents, texts};
use serde_json::json;

#[cfg(test)]
mod tests;

pub(super) fn run() -> Outcome {
    let (connection, threads) = Connection::stdio();
    if serve(connection).is_ok() && threads.join().is_ok() { Outcome::Ok } else { Outcome::Problems }
}

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn recv_until(c: &Connection, at: Instant, now: Instant) -> Result<Option<Message>> {
    // recv_deadline takes a queued message even after the deadline.
    if now >= at {
        return Ok(None);
    }
    match c.receiver.recv_deadline(at) {
        Ok(msg) => Ok(Some(msg)),
        Err(e) if e.is_timeout() => Ok(None),
        Err(e) => Err(e.into()),
    }
}

fn serve(c: Connection) -> Result<()> {
    let params = c.initialize(json!({
        "positionEncoding":"utf-16",
        "textDocumentSync":{"openClose":true,"change":1,"save":true},
        "documentFormattingProvider":true,
        "hoverProvider":true,
        "definitionProvider":true,
        "workspace":{"textDocumentContent":{"schemes":["onsa"]}},
        "codeActionProvider":{"codeActionKinds":["quickfix"]}
    }))?;
    let delay = Duration::from_millis(params["initializationOptions"]["diagnosticsDelayMs"].as_u64().unwrap_or(2000));
    let mut state = State::default();
    let mut deadline = None;
    loop {
        let msg = match deadline {
            None => c.receiver.recv()?,
            Some(at) => match recv_until(&c, at, Instant::now())? {
                Some(msg) => msg,
                None => {
                    state.review(&c, onsa_lsp::check)?;
                    deadline = None;
                    continue;
                }
            },
        };
        match msg {
            Message::Request(req) => {
                if c.handle_shutdown(&req)? {
                    return Ok(());
                }
                let mut reply = onsa_lsp::handle(json!(req), &state.open);
                // Deserializing null as Option<Value> loses the required result field.
                let response: Response = match reply.get_mut("result") {
                    Some(value) => Response::new_ok(req.id, value.take()),
                    None => serde_json::from_value(reply)?,
                };
                c.sender.send(response.into())?;
            }
            Message::Notification(n) if n.method == "exit" => return Err("exit without shutdown".into()),
            Message::Notification(n) => state.sync(&c, n, Instant::now(), delay, &mut deadline)?,
            Message::Response(_) => {}
        }
    }
}

#[derive(Default)]
struct State {
    open: Documents,
    published: BTreeSet<Uri>,
    failures: BTreeSet<Uri>,
}

impl State {
    fn sync(
        &mut self,
        c: &Connection,
        n: Notification,
        now: Instant,
        delay: Duration,
        deadline: &mut Option<Instant>,
    ) -> Result<()> {
        match n.method.as_str() {
            "textDocument/didOpen" => {
                let Ok(p) = serde_json::from_value::<DidOpenTextDocumentParams>(n.params) else { return Ok(()) };
                let doc = p.text_document;
                if onsa_lsp::to_path(&doc.uri).is_none() {
                    return Ok(());
                }
                self.open.insert(doc.uri, (doc.version, doc.text));
            }
            "textDocument/didChange" => {
                let Ok(p) = serde_json::from_value::<DidChangeTextDocumentParams>(n.params) else { return Ok(()) };
                let Some(doc) = self.open.get_mut(&p.text_document.uri) else { return Ok(()) };
                let Some(change) = p.content_changes.into_iter().last() else { return Ok(()) };
                if change.range.is_some() {
                    return Ok(());
                }
                *doc = (p.text_document.version, change.text);
                if !delay.is_zero() {
                    *deadline = Some(now.checked_add(delay).ok_or("diagnostics delay out of range")?);
                    return Ok(());
                }
            }
            "textDocument/didSave" | "textDocument/didClose" => {
                let Ok(doc) = serde_json::from_value::<TextDocumentIdentifier>(n.params["textDocument"].clone()) else {
                    return Ok(());
                };
                if !self.open.contains_key(&doc.uri) {
                    return Ok(());
                }
                if n.method == "textDocument/didClose" {
                    self.open.remove(&doc.uri);
                }
            }
            // Review once for the whole notification, just as on save (S-1505).
            "workspace/didChangeWatchedFiles" => {}
            _ => return Ok(()),
        }
        *deadline = None;
        self.review(c, onsa_lsp::check)
    }

    fn review(&mut self, c: &Connection, mut check: impl FnMut(&[(Uri, &str)], &Uri) -> Check) -> Result<()> {
        let notify = |method: &str, params| c.sender.send(Notification::new(method.into(), params).into());
        let publish = |uri: &Uri, diagnostics: &[lsp_types::Diagnostic]| {
            notify("textDocument/publishDiagnostics", json!({ "uri":uri,"diagnostics":diagnostics }))
        };
        let open = texts(&self.open);
        let mut files = BTreeMap::new();
        let mut failures = BTreeSet::new();
        let mut messages = Vec::new();
        for (uri, _) in &open {
            if files.contains_key(uri) {
                continue;
            }
            let result = check(&open, uri);
            files.extend(result.files);
            if let Some(message) = result.failure {
                failures.insert(uri.clone());
                if !self.failures.contains(uri) {
                    messages.push(message);
                }
            }
        }
        // Clear old URI spellings first: editors may group publications by path.
        for uri in &self.published {
            if !files.contains_key(uri) {
                publish(uri, &[])?;
            }
        }
        let mut published = BTreeSet::new();
        for (uri, ds) in files {
            if let Some(ds) = ds {
                publish(&uri, &ds)?;
            } else if !self.published.contains(&uri) {
                // An internal error preserves only what the editor already has.
                continue;
            }
            published.insert(uri);
        }
        for message in messages {
            notify("window/showMessage", json!({"type":1,"message":message}))?;
        }
        self.published = published;
        self.failures = failures;
        Ok(())
    }
}
