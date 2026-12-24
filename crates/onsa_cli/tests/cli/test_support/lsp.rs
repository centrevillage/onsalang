//! A single LSP process and its JSON-RPC conversation. Tests observe incoming
//! messages as they arrive, including while waiting for a reply.
use super::ONSA;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

pub struct Server {
    child: Child,
    pub stdin: Option<ChildStdin>,
    rx: Receiver<(Instant, Value)>,
    pub deadline: Instant,
    next_id: i64,
    replies: Vec<Value>,
}

/// The server never outlives the test, a failing one too.
impl Drop for Server {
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
pub fn uri(path: &Path) -> String {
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
pub fn path_of(uri: &str) -> Option<String> {
    let mut bytes = Vec::new();
    let mut it = uri.strip_prefix("file://")?.bytes();
    while let Some(b) = it.next() {
        if b == b'%' {
            let hex = [it.next()?, it.next()?];
            bytes.push(u8::from_str_radix(std::str::from_utf8(&hex).ok()?, 16).ok()?);
        } else {
            bytes.push(b);
        }
    }
    String::from_utf8(bytes).ok()
}

/// The position after the text before it: the line and the column in UTF-16 units, from 0.
fn position(before: &str) -> Value {
    let line = before.matches('\n').count();
    let column = before[before.rfind('\n').map_or(0, |i| i + 1)..].encode_utf16().count();
    json!({ "line": line, "character": column })
}

/// The name marked by `⟦` and `⟧` in a piece of text that is in the file exactly once.
pub struct Name {
    pub start: Value,
    pub middle: Value,
    pub end: Value,
}

pub fn name(text: &str, marked: &str) -> Name {
    let (before, rest) = marked.split_once('⟦').unwrap_or_else(|| panic!("no mark in {marked:?}"));
    let (word, after) = rest.split_once('⟧').unwrap_or_else(|| panic!("no mark in {marked:?}"));
    let plain = format!("{before}{word}{after}");
    let found: Vec<usize> = text.match_indices(&plain).map(|(i, _)| i).collect();
    assert_eq!(found.len(), 1, "{marked:?} is not in the text exactly once");
    let start = found[0] + before.len();
    let second = word.chars().next().map_or(0, char::len_utf8);
    let middle = if second < word.len() { start + second } else { start };
    Name {
        start: position(&text[..start]),
        middle: position(&text[..middle]),
        end: position(&text[..start + word.len()]),
    }
}

impl Name {
    pub fn range(&self) -> Value {
        json!({ "start": self.start, "end": self.end })
    }
}

/// The offset in bytes of a position whose column counts UTF-16 units; past the end is the end.
pub fn offset(text: &str, position: &Value) -> usize {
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

/// A range on one line, counted in UTF-16 units from 0.
pub fn range(line: u64, start: u64, end: u64) -> Value {
    json!({ "start": { "line": line, "character": start }, "end": { "line": line, "character": end } })
}

impl Server {
    pub fn start(limit: Duration) -> Server {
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
        Server { child, stdin, rx, deadline: Instant::now() + limit, next_id: 0, replies: Vec::new() }
    }

    fn send(&mut self, message: &Value) {
        let body = message.to_string();
        let stdin = self.stdin.as_mut().expect("the input is open");
        write!(stdin, "Content-Length: {}\r\n\r\n{body}", body.len())
            .and_then(|()| stdin.flush())
            .unwrap_or_else(|e| panic!("the server does not take {message}: {e}"));
    }

    /// The exit code of the server, which has to end by itself.
    pub fn ends(&mut self) -> i32 {
        loop {
            if let Some(status) = self.child.try_wait().expect("wait") {
                return status.code().unwrap_or_else(|| panic!("ended by a signal: {status:?}"));
            }
            assert!(Instant::now() < self.deadline, "the server does not end");
            std::thread::sleep(Duration::from_millis(5));
        }
    }
}

pub trait Client {
    fn server(&mut self) -> &mut Server;
    fn received(&mut self, _at: Instant, _message: &Value) {}

    fn notify(&mut self, method: &str, params: Value) -> Instant {
        let at = Instant::now();
        self.server().send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }));
        at
    }

    fn request_with_id(&mut self, id: Value, method: &str, params: Value) -> Value {
        self.server().send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        loop {
            if let Some(i) = self.server().replies.iter().position(|r| r["id"] == id) {
                return self.server().replies.remove(i);
            }
            let until = self.server().deadline;
            assert!(self.take_one(until), "no response to {method} (id {id}) within the limit");
        }
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        self.server().next_id += 1;
        let id = self.server().next_id;
        self.request_with_id(json!(id), method, params)
    }

    /// Takes the next message if one comes before `until`.
    fn take_one(&mut self, until: Instant) -> bool {
        let wait = until.min(self.server().deadline).saturating_duration_since(Instant::now());
        let (at, m) = match self.server().rx.recv_timeout(wait) {
            Ok(m) => m,
            Err(RecvTimeoutError::Timeout) => return false,
            Err(RecvTimeoutError::Disconnected) => panic!("the server closed its output"),
        };
        assert!(m.get("bad frame").is_none(), "{m}");
        self.received(at, &m);
        if m.get("method").is_none() {
            self.server().replies.push(m);
        } else if let Some(id) = m.get("id") {
            self.server().send(&json!({ "jsonrpc": "2.0", "id": id, "result": null }));
        }
        true
    }

    /// Reads whatever comes for the time given.
    fn read_for(&mut self, time: Duration) {
        let until = Instant::now() + time;
        assert!(until < self.server().deadline, "the conversation is over its limit of time");
        while self.take_one(until) {}
    }

    fn opened(&mut self, path: &Path, version: i64, text: &str) -> Instant {
        let language = if path.extension().is_some_and(|e| e == "toml") { "toml" } else { "onsa" };
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri(path), "languageId": language, "version": version, "text": text } }),
        )
    }

    fn changed(&mut self, uri: String, version: i64, text: &str) -> Instant {
        self.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": uri, "version": version },
                    "contentChanges": [{ "text": text }] }),
        )
    }

    fn saved(&mut self, path: &Path) -> Instant {
        self.notify("textDocument/didSave", json!({ "textDocument": { "uri": uri(path) } }))
    }

    fn close(&mut self, path: &Path) -> Instant {
        self.notify("textDocument/didClose", json!({ "textDocument": { "uri": uri(path) } }))
    }

    fn shutdown(&mut self) -> Value {
        let done = self.request("shutdown", Value::Null);
        self.notify("exit", Value::Null);
        done
    }
}
