//! `onsa lsp`: one conversation with one server over its standard input and output, as an editor holds it
//! (LSP 3.17; spec §15.1, §18.1, §18.2; S-1505). Two more short processes look only at the ways a
//! server ends. The expectations and their sources are fixed here and nowhere else: LSP 3.17 for the
//! frames, the requests and the errors; S-1505 for which files get diagnostics and when.
//!
//! What a server shows, and so what is checked:
//! - `onsa lsp` takes no argument. `exit` after `shutdown` ends with 0; `exit` without it and the end
//!   of the input end with 1;
//! - full text sync with open, close and save; formatting; quick fixes; positions in UTF-16;
//! - diagnostics are pushed only (`publishDiagnostics`): at once on open, save and close, and
//!   `initializationOptions.diagnosticsDelayMs` after the last change; to every file of the package of
//!   an open document, with an empty array for a file that has none, and an empty array to a file
//!   that was sent diagnostics and is not looked at any more;
//! - a failure that has no diagnostic is one `window/showMessage` for as long as it lasts.

use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::test_support::{Dir, ONSA, check};

/// The waiting time after the last change that the conversation asks for.
const DELAY: Duration = Duration::from_millis(200);
/// What a publication after a change takes at least (a little under `DELAY`, for the clock).
const NOT_BEFORE: Duration = Duration::from_millis(160);
/// Long enough for a waiting publication to have come.
const QUIET: Duration = Duration::from_millis(400);
/// A short wait for the rest of the messages of one round.
const REST: Duration = Duration::from_millis(100);
/// The whole conversation.
const LIMIT: Duration = Duration::from_secs(20);

struct Publish {
    at: Instant,
    path: String,
    diags: Vec<Value>,
    version: Option<i64>,
}

/// One server and everything it has sent.
struct Lsp {
    child: Child,
    stdin: Option<ChildStdin>,
    rx: Receiver<(Instant, Value)>,
    deadline: Instant,
    next_id: i64,
    published: Vec<Publish>,
    shown: Vec<Value>,
    replies: Vec<Value>,
    /// The open documents: path to (version, text).
    docs: HashMap<String, (i64, String)>,
}

/// The server never outlives the test, a failing one too.
impl Drop for Lsp {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// One frame: the headers, an empty line, `Content-Length` bytes of JSON. `None` at the end.
fn read_frame(out: &mut impl BufRead) -> Option<Result<Value, String>> {
    let mut length = None;
    loop {
        let mut line = String::new();
        if out.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let Some(header) = line.strip_suffix("\r\n") else {
            return Some(Err(format!("a header line that does not end with CR LF: {line:?}")));
        };
        if header.is_empty() {
            break;
        }
        match header.split_once(':') {
            Some((name, value)) if name.eq_ignore_ascii_case("content-length") => {
                length = value.trim().parse::<usize>().ok();
            }
            Some(_) => {}
            None => return Some(Err(format!("not a header: {header:?}"))),
        }
    }
    let Some(length) = length else {
        return Some(Err("a frame without Content-Length".to_string()));
    };
    let mut body = vec![0; length];
    if let Err(e) = out.read_exact(&mut body) {
        return Some(Err(format!("a short frame: {e}")));
    }
    Some(serde_json::from_slice(&body).map_err(|e| format!("not JSON ({e})")))
}

/// `file://` with everything but the unreserved characters and `/` percent-encoded, as editors do.
fn uri(path: &Path) -> String {
    let mut s = String::from("file://");
    for &b in path.to_str().expect("a UTF-8 path").as_bytes() {
        if b.is_ascii_alphanumeric() || b"-._~/".contains(&b) {
            s.push(char::from(b));
        } else {
            s.push_str(&format!("%{b:02X}"));
        }
    }
    s
}

/// The path of a `file` URI (a server may encode more or less than the client did).
fn path_of(uri: &str) -> String {
    let rest = uri.strip_prefix("file://").unwrap_or_else(|| panic!("not a file URI: {uri}"));
    let mut bytes = Vec::new();
    let mut it = rest.bytes();
    while let Some(b) = it.next() {
        if b == b'%' {
            let hex = [it.next().expect("hex"), it.next().expect("hex")];
            let hex = std::str::from_utf8(&hex).expect("hex");
            bytes.push(u8::from_str_radix(hex, 16).unwrap_or_else(|_| panic!("bad escape in {uri}")));
        } else {
            bytes.push(b);
        }
    }
    String::from_utf8(bytes).expect("a UTF-8 path")
}

fn key(path: &Path) -> String {
    path.to_str().expect("a UTF-8 path").to_string()
}

impl Lsp {
    fn start(limit: Duration) -> Lsp {
        let mut child = Command::new(ONSA)
            .arg("lsp")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("run onsa lsp");
        let stdin = child.stdin.take();
        let mut stdout = BufReader::new(child.stdout.take().expect("piped"));
        let (tx, rx) = channel();
        std::thread::spawn(move || {
            while let Some(frame) = read_frame(&mut stdout) {
                let bad = frame.is_err();
                let value = frame.unwrap_or_else(|e| json!({ "bad frame": e }));
                if tx.send((Instant::now(), value)).is_err() || bad {
                    break;
                }
            }
        });
        Lsp {
            child,
            stdin,
            rx,
            deadline: Instant::now() + limit,
            next_id: 0,
            published: Vec::new(),
            shown: Vec::new(),
            replies: Vec::new(),
            docs: HashMap::new(),
        }
    }

    fn send(&mut self, message: &Value) {
        let body = message.to_string();
        let stdin = self.stdin.as_mut().expect("the input is open");
        write!(stdin, "Content-Length: {}\r\n\r\n{body}", body.len())
            .and_then(|()| stdin.flush())
            .unwrap_or_else(|e| panic!("the server does not take {message}: {e}"));
    }

    fn notify(&mut self, method: &str, params: Value) -> Instant {
        let at = Instant::now();
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }));
        at
    }

    fn request_with_id(&mut self, id: Value, method: &str, params: Value) -> Value {
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        loop {
            if let Some(i) = self.replies.iter().position(|r| r["id"] == id) {
                return self.replies.remove(i);
            }
            let until = self.deadline;
            assert!(self.take_one(until), "no response to {method} (id {id}) within the limit");
        }
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        self.next_id += 1;
        self.request_with_id(json!(self.next_id), method, params)
    }

    /// The result of a request that succeeds.
    fn result(&mut self, method: &str, params: Value) -> Value {
        let mut reply = self.request(method, params);
        assert!(reply.get("error").is_none(), "{method} failed: {reply}");
        assert!(reply.get("result").is_some(), "{method}: no result: {reply}");
        reply["result"].take()
    }

    /// Takes the next message if one comes before `until`.
    fn take_one(&mut self, until: Instant) -> bool {
        let wait = until.min(self.deadline).saturating_duration_since(Instant::now());
        let (at, m) = match self.rx.recv_timeout(wait) {
            Ok(m) => m,
            Err(RecvTimeoutError::Timeout) => return false,
            Err(RecvTimeoutError::Disconnected) => panic!("the server closed its output"),
        };
        assert!(m.get("bad frame").is_none(), "{m}");
        assert_eq!(m["jsonrpc"], "2.0", "{m}");
        match m.get("method").and_then(Value::as_str) {
            None => self.replies.push(m),
            Some("textDocument/publishDiagnostics") => {
                let p = &m["params"];
                let diags = p["diagnostics"].as_array().unwrap_or_else(|| panic!("no array: {m}"));
                for d in diags {
                    assert_eq!(d["severity"], 1, "{d}");
                    assert_eq!(d["source"], "onsa", "{d}");
                    assert!(d["code"].as_str().is_some_and(|c| c.starts_with('E')), "{d}");
                    assert!(d["message"].as_str().is_some_and(|s| !s.is_empty()), "{d}");
                    assert!(d["range"]["start"]["line"].is_u64(), "{d}");
                    assert!(d["range"]["end"]["character"].is_u64(), "{d}");
                }
                self.published.push(Publish {
                    at,
                    path: path_of(p["uri"].as_str().unwrap_or_else(|| panic!("no uri: {m}"))),
                    diags: diags.clone(),
                    version: p["version"].as_i64(),
                });
            }
            Some("window/showMessage") => {
                let p = &m["params"];
                assert!(p["type"].is_u64() && p["message"].as_str().is_some_and(|s| !s.is_empty()), "{m}");
                self.shown.push(m);
            }
            // A request of the server is answered so that it does not wait; other notifications
            // (`window/logMessage` and the like) are free.
            Some(_) => {
                if let Some(id) = m.get("id") {
                    self.send(&json!({ "jsonrpc": "2.0", "id": id, "result": null }));
                }
            }
        }
        true
    }

    /// Reads whatever comes for the time given.
    fn read_for(&mut self, time: Duration) {
        let until = Instant::now() + time;
        assert!(until < self.deadline, "the conversation is over its limit of time");
        while self.take_one(until) {}
    }

    fn mark(&self) -> usize {
        self.published.len()
    }

    fn since<'a>(&'a self, mark: usize, path: &str) -> impl Iterator<Item = &'a Publish> {
        let path = path.to_string();
        self.published[mark..].iter().filter(move |p| p.path == path)
    }

    /// What the client shows for the file now: the last publication, or nothing.
    fn shows(&self, path: &Path) -> Vec<Value> {
        self.since(0, &key(path)).last().map(|p| p.diags.clone()).unwrap_or_default()
    }

    fn codes_of(diags: &[Value]) -> Vec<&str> {
        diags.iter().map(|d| d["code"].as_str().unwrap()).collect()
    }

    /// Reads until each file has a publication after `mark` with exactly these codes.
    fn expect(&mut self, what: &str, mark: usize, files: &[(&Path, &[&str])]) {
        loop {
            let wrong = files.iter().find(|(path, codes)| {
                let last = self.since(mark, &key(path)).last();
                last.is_none_or(|p| Self::codes_of(&p.diags) != *codes)
            });
            let Some((path, codes)) = wrong else { break };
            let until = self.deadline;
            if !self.take_one(until) {
                let last = self.since(mark, &key(path)).last().map(|p| p.diags.clone());
                panic!("{what}: {} should be sent {codes:?}; it was sent {last:?}", path.display());
            }
        }
        for (path, _) in files {
            let p = self.since(mark, &key(path)).last().expect("just seen");
            if let (Some(version), Some((open, _))) = (p.version, self.docs.get(&p.path)) {
                assert_eq!(version, *open, "{what}: the version of {}", p.path);
            }
        }
    }

    /// The time from `sent` to the first publication after `mark`.
    fn latency(&self, mark: usize, sent: Instant) -> Duration {
        self.published[mark].at.duration_since(sent)
    }

    fn did_open(&mut self, path: &Path, text: &str) -> Instant {
        self.docs.insert(key(path), (1, text.to_string()));
        let language = if path.extension().is_some_and(|e| e == "toml") { "toml" } else { "onsa" };
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri(path), "languageId": language, "version": 1, "text": text } }),
        )
    }

    /// A change that is not saved: the whole text (`TextDocumentSyncKind.Full`).
    fn did_change(&mut self, path: &Path, text: &str) -> Instant {
        let doc = self.docs.get_mut(&key(path)).expect("open");
        *doc = (doc.0 + 1, text.to_string());
        let version = doc.0;
        self.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": uri(path), "version": version },
                    "contentChanges": [{ "text": text }] }),
        )
    }

    /// Writes the text of the open document to the disk and says so, as an editor saves.
    fn did_save(&mut self, path: &Path) -> Instant {
        std::fs::write(path, &self.docs[&key(path)].1).unwrap();
        self.notify("textDocument/didSave", json!({ "textDocument": { "uri": uri(path) } }))
    }

    fn did_close(&mut self, path: &Path) -> Instant {
        self.docs.remove(&key(path));
        self.notify("textDocument/didClose", json!({ "textDocument": { "uri": uri(path) } }))
    }

    fn formatting(&mut self, path: &Path) -> Vec<Value> {
        let r = self.result(
            "textDocument/formatting",
            json!({ "textDocument": { "uri": uri(path) }, "options": { "tabSize": 2, "insertSpaces": true } }),
        );
        r.as_array().unwrap_or_else(|| panic!("formatting answers an array: {r}")).clone()
    }

    fn code_actions(&mut self, path: &Path, range: &Value, diags: &[Value]) -> Vec<Value> {
        let r = self.result(
            "textDocument/codeAction",
            json!({ "textDocument": { "uri": uri(path) }, "range": range, "context": { "diagnostics": diags } }),
        );
        r.as_array().unwrap_or_else(|| panic!("codeAction answers an array: {r}")).clone()
    }

    fn initialize(&mut self, id: Value) -> Value {
        let options = json!({ "diagnosticsDelayMs": u64::try_from(DELAY.as_millis()).unwrap() });
        let reply = self.request_with_id(
            id,
            "initialize",
            json!({
                "processId": null,
                "rootUri": null,
                "initializationOptions": options,
                "capabilities": {
                    "general": { "positionEncodings": ["utf-8", "utf-16"] },
                    "workspace": { "workspaceEdit": { "documentChanges": true } },
                    "textDocument": {
                        "synchronization": { "didSave": true },
                        "publishDiagnostics": { "relatedInformation": true, "versionSupport": true },
                        "codeAction": { "codeActionLiteralSupport":
                            { "codeActionKind": { "valueSet": ["quickfix"] } } },
                    },
                },
            }),
        );
        assert!(reply.get("error").is_none(), "{reply}");
        reply["result"]["capabilities"].clone()
    }

    /// The exit code of the server, which has to end by itself.
    fn ends(&mut self) -> i32 {
        loop {
            if let Some(status) = self.child.try_wait().expect("wait") {
                return status.code().unwrap_or_else(|| panic!("ended by a signal: {status:?}"));
            }
            assert!(Instant::now() < self.deadline, "the server does not end");
            std::thread::sleep(Duration::from_millis(5));
        }
    }
}

/// The offset in bytes of a position whose column counts UTF-16 units; past the end is the end.
fn offset(text: &str, position: &Value) -> usize {
    let line = position["line"].as_u64().expect("line");
    let character = position["character"].as_u64().expect("character");
    let mut start = 0;
    for _ in 0..line {
        match text[start..].find('\n') {
            Some(i) => start += i + 1,
            None => return text.len(),
        }
    }
    let mut units = 0;
    for (i, c) in text[start..].char_indices() {
        if units >= character || c == '\n' {
            return start + i;
        }
        units += c.len_utf16() as u64;
    }
    text.len()
}

/// The text with the `TextEdit`s applied (their ranges do not overlap).
fn apply(text: &str, edits: &[Value]) -> String {
    let mut spans: Vec<(usize, usize, &str)> = edits
        .iter()
        .map(|e| {
            let new = e["newText"].as_str().unwrap_or_else(|| panic!("no newText: {e}"));
            (offset(text, &e["range"]["start"]), offset(text, &e["range"]["end"]), new)
        })
        .collect();
    spans.sort_by_key(|s| (s.0, s.1));
    let mut out = text.to_string();
    for (start, end, new) in spans.into_iter().rev() {
        out.replace_range(start..end, new);
    }
    out
}

/// A range on one line, counted in UTF-16 units from 0.
fn range(line: u64, start: u64, end: u64) -> Value {
    json!({ "start": { "line": line, "character": start }, "end": { "line": line, "character": end } })
}

#[cfg(unix)]
fn set_mode(path: &Path, mode: u32) {
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).unwrap();
}

const MAIN: &str = "use util.helper\n\npub fn f() -> I32 {\n  helper()\n}\n";
const UTIL: &str = "pub fn helper() -> I32 {\n  1\n}\n";
const UTIL2: &str = "pub fn helper2() -> I32 {\n  1\n}\n";
const MAIN2: &str = "use util.helper2\n\npub fn f() -> I32 {\n  helper2()\n}\n";
/// An unresolved name after a character of one UTF-16 unit and three bytes and one of two units and
/// four bytes: the line is `  k('語', '😀', nope)`, and `nope` is at the units 15 to 19 (the
/// scalar values 14 to 18, the bytes 19 to 23).
const EXTRA: &str =
    "fn k(a: Char, b: Char, n: I32) -> I32 {\n  n\n}\n\npub fn g() -> I32 {\n  k('語', '😀', nope)\n}\n";
const WRONG: &str = "pub fn h() -> I32 {\n  nope\n}\n";
/// Two operator groups without parentheses (E0010, two candidates, §18.1), after an emoji.
const MIXED: &str = "fn pick(c: Char, x: Bool) -> Bool {\n  x\n}\n\npub fn f(a: Bool, b: Bool, c: Bool) -> Bool {\n  pick('😀', a && b || c)\n}\n";

fn manifest(name: &str) -> String {
    format!("[package]\nname = \"{name}\"\nedition = \"2026\"\n")
}

#[test]
fn one_conversation() {
    let dir = Dir::bare("lsp");
    let top: PathBuf = std::fs::canonicalize(dir.root()).unwrap();
    // A package whose path has a space and Japanese characters.
    let a = top.join("my pkg 音");
    let (b, c, cli) = (top.join("b"), top.join("c"), top.join("cli"));
    for (root, name) in [("my pkg 音", "a"), ("b", "b"), ("c", "c"), ("cli", "cli")] {
        dir.write(&format!("{root}/onsa.toml"), &manifest(name));
    }
    dir.write("my pkg 音/main.onsa", MAIN);
    dir.write("my pkg 音/util.onsa", UTIL);
    dir.write("my pkg 音/extra.onsa", EXTRA);
    dir.write("b/main.onsa", WRONG);
    dir.write("c/main.onsa", WRONG);
    dir.write("c/locked.onsa", UTIL);
    dir.write("cli/main.onsa", MIXED);
    dir.write("lone/lone.onsa", WRONG);
    let (main, util, extra, toml) =
        (a.join("main.onsa"), a.join("util.onsa"), a.join("extra.onsa"), a.join("onsa.toml"));
    let package_a: [&Path; 4] = [&main, &util, &extra, &toml];

    let mut s = Lsp::start(LIMIT);

    // Before `initialize`: a request is refused with ServerNotInitialized.
    let early = s.request(
        "textDocument/formatting",
        json!({ "textDocument": { "uri": uri(&main) },
        "options": { "tabSize": 2, "insertSpaces": true } }),
    );
    assert_eq!(early["error"]["code"], -32002, "{early}");

    // The capabilities. The id is a string, and comes back as one.
    let caps = s.initialize(json!("first"));
    let sync = &caps["textDocumentSync"];
    assert_eq!(sync["openClose"], true, "{caps}");
    assert_eq!(sync["change"], 1, "full sync: {caps}");
    assert!(sync["save"] == true || sync["save"].is_object(), "save notifications: {caps}");
    assert!(caps["documentFormattingProvider"] == true || caps["documentFormattingProvider"].is_object(), "{caps}");
    let actions = &caps["codeActionProvider"];
    let kinds = actions.get("codeActionKinds").and_then(Value::as_array);
    assert!(
        *actions == true || (actions.is_object() && kinds.is_none_or(|k| k.contains(&json!("quickfix")))),
        "{caps}"
    );
    assert!(caps.get("positionEncoding").is_none_or(|e| e == "utf-16"), "{caps}");
    assert!(caps.get("diagnosticProvider").is_none(), "diagnostics are pushed only: {caps}");
    s.notify("initialized", json!({}));

    // What the server does not know: a notification is dropped, a request is MethodNotFound.
    s.notify("onsa/unknownNotification", json!({ "x": 1 }));
    s.notify("$/setTrace", json!({ "value": "off" }));
    let unknown = s.request("onsa/unknownRequest", json!({}));
    assert_eq!(unknown["error"]["code"], -32601, "{unknown}");

    let (mut opens, mut saves, mut closes) = (Vec::new(), Vec::new(), Vec::new());
    let start_state: [(&Path, &[&str]); 4] = [(&main, &[]), (&util, &[]), (&extra, &["E0302"]), (&toml, &[])];

    // Opening one file: every file of its package is sent its diagnostics, once, the clean ones too.
    let m = s.mark();
    let sent = s.did_open(&main, MAIN);
    s.expect("open main", m, &start_state);
    opens.push(s.latency(m, sent));
    s.read_for(REST);
    for path in package_a {
        assert_eq!(s.since(m, &key(path)).count(), 1, "one publication for {}", path.display());
    }
    let unopened = s.shows(&extra);
    assert_eq!(unopened[0]["range"], range(5, 15, 19), "UTF-16 columns, a file that is not open: {unopened:?}");

    let m = s.mark();
    let sent = s.did_open(&util, UTIL);
    s.expect("open a second file", m, &start_state);
    opens.push(s.latency(m, sent));

    // A change that is not saved: nothing at once, then the package as the editor has it.
    let m = s.mark();
    let sent = s.did_change(&util, UTIL2);
    let renamed: [(&Path, &[&str]); 4] = [(&main, &["E0302"]), (&util, &[]), (&extra, &["E0302"]), (&toml, &[])];
    s.expect("rename in util without saving", m, &renamed);
    assert!(s.latency(m, sent) >= NOT_BEFORE, "published {:?} after a change", s.latency(m, sent));
    s.read_for(QUIET);
    for path in package_a {
        assert_eq!(s.since(m, &key(path)).count(), 1, "once for {}", path.display());
    }
    assert_eq!(std::fs::read_to_string(&util).unwrap(), UTIL, "the server writes no file");

    // Changes that follow each other put the check off: one publication, after the last one.
    // (A machine that stalls between two of them longer than the delay would make the server
    // right to publish in between, so such a try is taken again.)
    let mut tries = 0;
    loop {
        s.read_for(QUIET);
        let m = s.mark();
        let first = s.did_change(&main, "use util.helper2\n\npub fn f() -> I32 {\n  nope\n}\n");
        let (mut last, mut gap) = (first, Duration::ZERO);
        for i in 0..6 {
            s.read_for(Duration::from_millis(45));
            let text = if i == 5 { MAIN2.to_string() } else { format!("{MAIN2}// {i}\n  oops\n") };
            let now = s.did_change(&main, &text);
            gap = gap.max(now.duration_since(last));
            last = now;
        }
        if gap >= NOT_BEFORE {
            tries += 1;
            assert!(tries < 3, "the machine is too slow for this measure: {gap:?}");
            continue;
        }
        s.expect("changes in a row", m, &[(&main, &[]), (&util, &[])]);
        s.read_for(QUIET);
        let sent: Vec<&Publish> = s.since(m, &key(&main)).collect();
        assert_eq!(sent.len(), 1, "one publication for changes in a row");
        assert!(sent[0].at.duration_since(last) >= NOT_BEFORE, "the wait is counted from the last change");
        break;
    }

    // Going back and forth between the two files.
    let m = s.mark();
    s.did_change(&util, UTIL);
    s.expect("util back", m, &[(&main, &["E0302"]), (&util, &[])]);
    let m = s.mark();
    s.did_change(&main, MAIN);
    s.expect("main back", m, &[(&main, &[]), (&util, &[])]);

    // Saving does not wait for the delay.
    let m = s.mark();
    s.did_change(&util, UTIL2);
    let sent = s.did_save(&util);
    s.expect("save util", m, &renamed);
    saves.push(s.latency(m, sent));
    let m = s.mark();
    s.did_change(&util, UTIL);
    let sent = s.did_save(&util);
    s.expect("save util again", m, &start_state);
    saves.push(s.latency(m, sent));

    // A new file that is not on the disk yet; closed without saving, it is cleared.
    let fresh = a.join("fresh.onsa");
    let m = s.mark();
    let sent = s.did_open(&fresh, WRONG);
    s.expect("open a new file", m, &[(&fresh, &["E0302"])]);
    opens.push(s.latency(m, sent));
    assert_eq!(s.shows(&fresh)[0]["range"], range(1, 2, 6));
    assert!(!fresh.exists(), "the server writes no file");
    // It is a module of its package, as a file of the disk is.
    s.read_for(REST);
    let m = s.mark();
    s.did_change(&main, "use fresh.h\n\npub fn f() -> I32 {\n  h()\n}\n");
    s.expect("use of a file that is not saved", m, &[(&main, &[]), (&fresh, &["E0302"])]);
    let m = s.mark();
    let sent = s.did_close(&fresh);
    s.expect("close the new file", m, &[(&fresh, &[]), (&main, &["E0302"])]);
    closes.push(s.latency(m, sent));

    // Formatting reads the text of the editor, without waiting for the check.
    let messy = "use util.helper\n\npub fn   f()->I32 {\n      // 日本語😀\n      helper( )\n}\n";
    let neat = "use util.helper\n\npub fn f() -> I32 {\n  // 日本語😀\n  helper()\n}\n";
    s.did_change(&main, messy);
    let edits = s.formatting(&main);
    assert_eq!(edits.len(), 1, "one edit: {edits:?}");
    assert_eq!(edits[0]["range"]["start"], json!({ "line": 0, "character": 0 }), "the whole text");
    assert_eq!(offset(messy, &edits[0]["range"]["end"]), messy.len(), "the whole text");
    assert_eq!(edits[0]["newText"], neat);
    s.did_change(&main, neat);
    assert_eq!(s.formatting(&main), Vec::<Value>::new(), "nothing to change");

    // A syntax error: nothing to format; its quick fixes.
    let m = s.mark();
    s.did_change(&main, MIXED);
    s.expect("two operator groups", m, &[(&main, &["E0010"])]);
    assert_eq!(s.formatting(&main), Vec::<Value>::new(), "a syntax error is not formatted");
    let mixed = s.shows(&main);
    let at = mixed[0]["range"].clone();
    let line = at["start"]["line"].as_u64().unwrap();
    assert_eq!(line, 5, "{mixed:?}");
    // What `onsa check` says of the same text: the notes and the order of the candidates.
    let said = check(&key(&cli.join("main.onsa")));
    assert_eq!(said.len(), 1, "{said:?}");
    let mut message = said[0]["message"].as_str().unwrap().to_string();
    let mut related = 0;
    for note in said[0]["notes"].as_array().unwrap() {
        if note.get("span").is_some() {
            related += 1;
        } else {
            message = format!("{message}\n{}", note["message"].as_str().unwrap());
        }
    }
    assert_eq!(mixed[0]["message"], message, "the notes without a place follow the message");
    assert_eq!(mixed[0]["relatedInformation"].as_array().map_or(0, Vec::len), related, "{mixed:?}");

    // The cursor inside the diagnostic, after the emoji: columns are UTF-16 there too.
    let cursor = offset(MIXED, &at["start"]) + 2;
    let line_start = MIXED[..cursor].rfind('\n').unwrap() + 1;
    let column = MIXED[line_start..cursor].encode_utf16().count() as u64;
    let offered = s.code_actions(&main, &range(line, column, column), &mixed);
    assert_eq!(offered.len(), 2, "one action for each candidate: {offered:?}");
    assert_eq!(s.code_actions(&main, &at, &mixed).len(), 2, "the range of the diagnostic");
    for end in ["start", "end"] {
        let cursor = json!({ "start": at[end], "end": at[end] });
        assert_eq!(s.code_actions(&main, &cursor, &mixed).len(), 2, "a cursor at the {end} of the diagnostic");
    }
    assert_eq!(s.code_actions(&main, &at, &[]), Vec::<Value>::new(), "no diagnostics in the context");
    assert_eq!(s.code_actions(&main, &range(0, 0, 2), &mixed), Vec::<Value>::new(), "another line");
    let titles: Vec<&Value> = said[0]["fixes"].as_array().unwrap().iter().map(|f| &f["title"]).collect();
    assert_eq!(offered.iter().map(|o| &o["title"]).collect::<Vec<_>>(), titles, "in the order of the candidates");
    let mut applied = Vec::new();
    for action in &offered {
        assert_eq!(action["kind"], "quickfix", "{action}");
        assert!(action["title"].as_str().is_some_and(|t| !t.is_empty()), "{action}");
        let changes = action["edit"]["documentChanges"].as_array().unwrap_or_else(|| panic!("{action}"));
        assert_eq!(changes.len(), 1, "{action}");
        assert_eq!(path_of(changes[0]["textDocument"]["uri"].as_str().unwrap()), key(&main), "{action}");
        if let Some(version) = changes[0]["textDocument"]["version"].as_i64() {
            assert_eq!(version, s.docs[&key(&main)].0, "{action}");
        }
        applied.push(apply(MIXED, changes[0]["edits"].as_array().unwrap_or_else(|| panic!("{action}"))));
    }
    let mut readings: Vec<String> = applied.iter().map(|t| t.lines().nth(5).unwrap().replace(' ', "")).collect();
    readings.sort();
    assert_eq!(readings, ["pick('😀',(a&&b)||c)", "pick('😀',a&&(b||c))"]);
    for text in &applied {
        // Each candidate leaves no diagnostic (§18.1).
        let m = s.mark();
        s.did_change(&main, text);
        s.expect("a candidate applied", m, &[(&main, &[])]);
    }

    // A note with a place is `relatedInformation`.
    let twice = "pub fn helper() -> I32 {\n  1\n}\n\npub fn helper() -> I32 {\n  2\n}\n";
    let m = s.mark();
    s.did_change(&main, MAIN);
    s.did_change(&util, twice);
    s.expect("a name declared twice", m, &[(&util, &["E0304"]), (&main, &[])]);
    let double = s.shows(&util);
    assert_eq!(double[0]["range"]["start"]["line"], 4, "{double:?}");
    let noted = &double[0]["relatedInformation"][0];
    assert_eq!(path_of(noted["location"]["uri"].as_str().unwrap_or_else(|| panic!("{double:?}"))), key(&util));
    assert_eq!(noted["location"]["range"]["start"]["line"], 0, "{double:?}");
    assert!(noted["message"].as_str().is_some_and(|m| !m.is_empty()), "{double:?}");
    let m = s.mark();
    s.did_change(&util, UTIL);
    let sent = s.did_save(&util);
    s.expect("util saved", m, &start_state);
    saves.push(s.latency(m, sent));

    // A second package at the same time: the first one keeps its diagnostics.
    let (b_main, c_main) = (b.join("main.onsa"), c.join("main.onsa"));
    let m = s.mark();
    let sent = s.did_open(&b_main, WRONG);
    s.expect("open the second package", m, &[(&b_main, &["E0302"]), (&b.join("onsa.toml"), &[])]);
    opens.push(s.latency(m, sent));
    s.read_for(REST);
    assert_eq!(Lsp::codes_of(&s.shows(&extra)), ["E0302"], "the first package");

    // One time limit for the server: changes of a document of another package put off the check of
    // this one too, and then both packages are looked at.
    let mut tries = 0;
    loop {
        s.read_for(DELAY);
        let m = s.mark();
        let mut last = s.did_change(&main, "pub fn f() -> I32 {\n  nope\n}\n");
        let mut gap = Duration::ZERO;
        for i in 0..6 {
            s.read_for(Duration::from_millis(45));
            let now = s.did_change(&b_main, &format!("{UTIL}// {i}\n"));
            gap = gap.max(now.duration_since(last));
            last = now;
        }
        if gap >= NOT_BEFORE {
            tries += 1;
            assert!(tries < 3, "the machine is too slow for this measure: {gap:?}");
            continue;
        }
        s.expect("changes in two packages", m, &[(&main, &["E0302"]), (&b_main, &[])]);
        assert!(s.published[m].at.duration_since(last) >= NOT_BEFORE, "the wait is counted from the last change");
        break;
    }
    let m = s.mark();
    s.did_change(&main, MAIN);
    s.did_change(&b_main, WRONG);
    s.expect("both back", m, &[(&main, &[]), (&b_main, &["E0302"])]);

    // `onsa.toml` broken in the editor: only its diagnostics; mended: the sources' come back.
    let broken = format!("{}foo = 1\n", manifest("a"));
    let m = s.mark();
    let sent = s.did_open(&toml, &manifest("a"));
    s.expect("open onsa.toml", m, &start_state);
    opens.push(s.latency(m, sent));
    let m = s.mark();
    s.did_change(&toml, &broken);
    s.expect("an unknown key", m, &[(&toml, &["E1102"]), (&main, &[]), (&util, &[]), (&extra, &[])]);
    let said_of_toml = s.shows(&toml);
    assert_eq!(said_of_toml[0]["range"], range(3, 0, 3), "{said_of_toml:?}");
    let text = said_of_toml[0]["message"].as_str().unwrap();
    assert!(text.contains('\n') && text.contains("edition"), "the note with the keys follows: {text:?}");
    assert_eq!(Lsp::codes_of(&s.shows(&b_main)), ["E0302"], "the other package");
    let m = s.mark();
    s.did_change(&toml, &manifest("a"));
    s.expect("onsa.toml mended", m, &start_state);
    let m = s.mark();
    let sent = s.did_close(&toml);
    s.expect("close onsa.toml", m, &start_state);
    closes.push(s.latency(m, sent));

    // Closing drops what was not saved.
    let m = s.mark();
    s.did_change(&util, UTIL2);
    s.expect("util renamed once more", m, &renamed);
    let m = s.mark();
    let sent = s.did_close(&util);
    s.expect("close util without saving", m, &start_state);
    closes.push(s.latency(m, sent));

    // Files removed from the disk. One that was never open:
    std::fs::remove_file(&extra).unwrap();
    let m = s.mark();
    let sent = s.did_save(&main);
    s.expect("a removed file", m, &[(&extra, &[]), (&main, &[])]);
    saves.push(s.latency(m, sent));
    // and one that is closed after it was removed.
    let m = s.mark();
    s.did_open(&util, UTIL);
    s.expect("open util again", m, &[(&main, &[]), (&util, &[])]);
    std::fs::remove_file(&util).unwrap();
    // While it is open it stays a module.
    s.read_for(REST);
    let m = s.mark();
    s.did_save(&main);
    s.expect("removed while open", m, &[(&main, &[]), (&util, &[])]);
    let m = s.mark();
    let sent = s.did_close(&util);
    s.expect("close a removed file", m, &[(&main, &["E0302"])]);
    assert_eq!(s.shows(&util), Vec::<Value>::new());
    closes.push(s.latency(m, sent));

    // Nothing that is asked without a change waits for the delay (the fastest of each kind, so
    // that a slow moment of the machine does not fail).
    for (kind, times) in [("open", &opens), ("save", &saves), ("close", &closes)] {
        let fastest = times.iter().min().unwrap();
        assert!(*fastest < NOT_BEFORE, "{kind} waits: {times:?}");
    }
    assert!(s.shown.is_empty(), "no message so far: {:?}", s.shown);

    // A file below `target/`: a message, once while it lasts; no diagnostics go away.
    dir.write("my pkg 音/target/gen.onsa", UTIL);
    let generated = a.join("target/gen.onsa");
    let m = s.mark();
    s.did_open(&generated, UTIL);
    while s.shown.is_empty() {
        let until = s.deadline;
        assert!(s.take_one(until), "no window/showMessage for a file below target/");
    }
    s.did_change(&generated, WRONG);
    s.read_for(QUIET);
    s.did_save(&generated);
    s.read_for(REST);
    let again = s.mark();
    s.did_save(&main);
    s.expect("the package of the file below target/", again, &[(&main, &["E0302"])]);
    s.read_for(REST);
    assert!(s.since(m, &key(&main)).all(|p| !p.diags.is_empty()), "the rest of the package");
    assert_eq!(s.shown.len(), 1, "one message while the failure lasts: {:?}", s.shown);
    assert!(s.since(m, &key(&generated)).all(|p| p.diags.is_empty()), "it is no module");
    assert!(s.since(m, &key(&b_main)).all(|p| !p.diags.is_empty()), "the other package");
    assert_eq!(Lsp::codes_of(&s.shows(&b_main)), ["E0302"]);
    s.did_close(&generated);

    // A file of a package that cannot be read.
    #[cfg(unix)]
    {
        let locked = c.join("locked.onsa");
        let m = s.mark();
        s.did_open(&c_main, WRONG);
        s.expect("open the third package", m, &[(&c_main, &["E0302"]), (&locked, &[])]);
        for round in 1..=2 {
            set_mode(&locked, 0o000);
            let (m, before) = (s.mark(), s.shown.len());
            s.did_save(&c_main);
            s.expect("an unreadable file", m, &[(&c_main, &[])]);
            while s.shown.len() == before {
                let until = s.deadline;
                assert!(s.take_one(until), "no window/showMessage (round {round})");
            }
            s.did_save(&c_main);
            s.read_for(REST);
            assert_eq!(s.shown.len(), before + 1, "once while it lasts (round {round}): {:?}", s.shown);
            assert!(s.since(m, &key(&b_main)).all(|p| !p.diags.is_empty()), "the other package");
            set_mode(&locked, 0o644);
            let m = s.mark();
            s.did_save(&c_main);
            s.expect("readable again", m, &[(&c_main, &["E0302"])]);
        }
        let m = s.mark();
        s.did_close(&c_main);
        s.expect("close the third package", m, &[(&c_main, &[])]);
    }

    // A file with no `onsa.toml` above it is a package of its own.
    let lone = top.join("lone/lone.onsa");
    let m = s.mark();
    s.did_open(&lone, WRONG);
    s.expect("a file without a manifest", m, &[(&lone, &["E0302"])]);
    // Mended in the editor only: the file on the disk still has the mistake.
    let m = s.mark();
    s.did_change(&lone, UTIL);
    s.expect("mended without saving", m, &[(&lone, &[])]);
    assert_eq!(std::fs::read_to_string(&lone).unwrap(), WRONG);
    let m = s.mark();
    s.did_change(&lone, WRONG);
    s.expect("broken again", m, &[(&lone, &["E0302"])]);
    let m = s.mark();
    s.did_close(&lone);
    s.expect("close it", m, &[(&lone, &[])]);

    // Everything closed: nothing stays.
    let m = s.mark();
    s.did_close(&main);
    s.did_close(&b_main);
    s.expect("close all", m, &[(&main, &[]), (&b_main, &[])]);
    s.read_for(QUIET);
    let left: Vec<&str> =
        s.published.iter().map(|p| p.path.as_str()).filter(|path| !s.shows(Path::new(path)).is_empty()).collect();
    assert!(left.is_empty(), "diagnostics stay on {left:?}");

    // The end: `shutdown` answers null, `exit` ends with 0.
    let done = s.result("shutdown", Value::Null);
    assert_eq!(done, Value::Null);
    s.notify("exit", Value::Null);
    assert_eq!(s.ends(), 0, "exit after shutdown");
}

// §18.3, S-1506, S-1526: the package of the document, including changes in another open file.
#[test]
fn package_requests() {
    use onsa_driver as driver;

    let dir = Dir::pkg("lsp_package");
    let other = "pub flow f(x: F32 at sample) -> F32 at sample { prev~(x) }\n";
    dir.write("main.onsa", "flow f(x: F32 at sample) -> F32 at sample { x }\n");
    dir.write("other.onsa", other);
    let top = dir.root().canonicalize().unwrap();
    let main = top.join("main.onsa");
    let sibling = top.join("other.onsa");
    let document = json!({"textDocument":{"uri":uri(&main)}});
    let plan = |name: &str| json!({"textDocument":document["textDocument"],"flow":name});

    let cli = crate::test_support::run(&top, &["interface", "--json"]);
    assert_eq!(cli.code, 0, "{}", cli.stderr);
    let interface: Value = serde_json::from_str(&cli.stdout).unwrap();
    let expected = onsa_diag::stack::run(|| {
        let mut loaded = driver::load(Some(&top)).unwrap();
        let a = driver::analyze_loaded(&mut loaded).unwrap();
        let m = driver::audition(&loaded, &a, "other.f", driver::AuditionForm::Wasm).unwrap().module;
        serde_json::to_value(driver::flow_plan(&a, &m, m.exports.flows[0].1).unwrap()).unwrap()
    });

    let mut s = Lsp::start(LIMIT);
    s.initialize(json!(0));
    s.notify("initialized", json!({}));
    s.did_open(&sibling, other);
    assert_eq!(s.result("onsa/interface", document.clone()), interface);
    assert_eq!(s.result("onsa/flowPlan", plan("other.f")), expected);
    let local = s.result("onsa/flowPlan", plan("f"));
    assert_eq!(local["bodies"][0]["flow"], "main.f");
    assert_eq!(s.result("onsa/flowPlan", plan("main.f")), local);
    for name in ["missing", "missing.f"] {
        assert_eq!(s.result("onsa/flowPlan", plan(name)), Value::Null);
    }
    let mut bad = plan("f");
    bad["flow"] = json!(42);
    for (method, params) in
        [("onsa/interface", json!({"textDocument":{}})), ("onsa/flowPlan", document.clone()), ("onsa/flowPlan", bad)]
    {
        assert_eq!(s.request(method, params)["error"]["code"], -32602);
    }

    s.did_change(&sibling, "pub flow fast(x: F32 at (sample * 4)) -> F32 at (sample * 4) { x }\n");
    let changed = s.result("onsa/interface", document.clone());
    let module = changed["modules"].as_array().unwrap().iter().find(|m| m["path"] == "other").unwrap();
    assert_eq!(module["items"][0]["name"], "fast");
    assert_eq!(s.result("onsa/flowPlan", plan("fast")), Value::Null);
    let fast = s.result("onsa/flowPlan", plan("other.fast"));
    assert_eq!(fast["bodies"][0]["flow"], "other.fast");

    s.did_change(&sibling, WRONG);
    assert_eq!(s.result("onsa/interface", document.clone()), Value::Null);
    assert_eq!(s.result("onsa/flowPlan", plan("main.f")), Value::Null);
    s.result("shutdown", Value::Null);
    s.notify("exit", Value::Null);
    assert_eq!(s.ends(), 0);
}

#[test]
fn exit_without_shutdown_and_end_of_input() {
    let mut s = Lsp::start(LIMIT);
    s.initialize(json!(1));
    s.notify("initialized", json!({}));
    s.notify("exit", Value::Null);
    assert_eq!(s.ends(), 1, "exit without shutdown");

    let mut s = Lsp::start(LIMIT);
    s.initialize(json!(1));
    s.notify("initialized", json!({}));
    s.stdin = None;
    assert_eq!(s.ends(), 1, "the end of the input");
}
