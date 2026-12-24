//! Hover and definition in a body with a syntax error (M7-08; spec §18.1, §18.3, §2.5; S-59,
//! S-1528 and its addition of 2026-12-24): the statements that are read after a broken one answer with
//! the same text as in the program without the error; what cannot be known answers `null`. One
//! conversation with one server, as an editor holds it. Every expectation that does not hold is listed
//! at the end in one failure. The harness follows `lsp_nav.rs`.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::test_support::{Dir, ONSA};

/// The whole conversation.
const LIMIT: Duration = Duration::from_secs(20);
/// Longer than the conversation: no check runs after a change, so every answer is for the new text.
const DELAY_MS: u64 = 60_000;

const MANIFEST: &str = "[package]\nname = \"rec\"\nedition = \"2026\"\n";

/// Functions with a broken statement each (every function is its own unit).
const FNS: &str = r#"pub fn line_end(g: F32) -> F32 {
  var acc = g * 2.0
  let bad = g g
  acc = acc + g
  let d = bad
  let semi = g;
  var count: U32 = g +
  let e = semi
  let f = count
  if f > 0 { acc + d + e } else { acc }
}

pub fn typing(g: F32) -> F32 {
  let a = g * 2.0
  let y = a +
  let z = g * 3.0
  z + y
}

pub fn continued(g: F32) -> F32 {
  let bad = g * * 2.0 +
    g
  let n = g +
    // The line goes on.

    2.0
  n + bad
}

pub fn closes(g: F32) -> F32 {
  let r = if g > 0.0 { g g } else { g * 5.0 }
  r
}

pub fn lost(g: F32) -> F32 {
  let w = g * 4.0
  let one = g let w = g * 5.0
  let z = w + g
  z + one
}

pub fn pattern(g: F32) -> F32 {
  let v = g * 4.0
  let pick = if g > 0.0 {
    let (t,, u) = (g, g)
    t + u + v
  } else { 0.0 }
  let after = v
  after + pick
}

pub fn braced(g: F32) -> F32 {
  let bad = g g if g > 0.0 { let t = g } else { }
  let kept = g * 2.0
  kept + bad
}

pub fn many(g: F32, n: U32) -> F32 {
  var sum = 0.0
  for _ in 0 ..< n {
    let bad = sum + * g
    let step = g * 2.0
    sum = sum + step + bad
  }
  let double = fn(t: F32) -> F32 {
    t t
    let twice = t * 2.0
    twice
  }
  let odd = sum )
  let last = double.(sum)
  last + odd
}

test "in a test" {
  let one: F32 = 1.0
  let bad = one one
  let two = one * 2.0
  assert(two > 0.0 && bad > 0.0)
}
"#;

/// Flows with broken statements.
const FLOWS: &str = r#"pub flow line_end(src: F32 at sample, amount: F32 at param) -> F32 at sample {
  let scaled = src * amount
  let bad = src src
  let y = scaled + 0.5 * prev~(^y)
  let half = amount * 0.5
  let rate = sample_rate()
  let k = 2.0
  let d = bad
  let noted: F32 = bad
  let mixed = src * k + bad
  let cut: F32 = src +
  let held = cut
  let n = src +
    1.0
  y * k + half + rate + n + d + noted + held + mixed
}

pub flow nested(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let bank = par i in 0 ..< 4 { x x }
  let pick = if g > 0.0 { x * x x } else { x * 2.0 }
  let after = x * g
  after + pick + bank[0]
}

pub flow lost(x: F32 at sample) -> F32 at sample {
  let w = x * 4.0
  let one = x let w = x * 5.0
  let z = w + x
  z + one
}
"#;

/// A bracket that is not closed: reading goes on at the next line that only a statement starts.
const PAREN: &str = r#"pub fn open_paren(g: F32) -> F32 {
  let a = (g + g
  var kept = g * 4.0
  kept + a
}
"#;

/// The file ends in the middle of a body.
const END_FN: &str = r#"pub fn cut(g: F32) -> F32 {
  let a = g * 2.0
  let b: F32 = a +
"#;
const END_FLOW: &str = r#"pub flow cut(x: F32 at sample) -> F32 at sample {
  let a = x * 2.0
  let b = a +
"#;

/// A `{` that is not closed: the unit ends at the next item.
const UNCLOSED: &str = r#"pub fn first(g: F32) -> F32 {
  let a = g * 2.0
  let c = a

pub fn second(x: F32) -> F32 {
  let n = x
  n
}
"#;

/// One broken statement: the diagnostics stay one E0002.
const ONE: &str = "pub fn one(g: F32) -> F32 {\n  let y = g g\n  y\n}\n";

const OTHER: &str = "pub fn half(x: F32) -> F32 { x * 0.5 }\n";
/// Another module and a generic function.
const MAIN: &str = r#"use other.{half}

pub fn imported(g: F32) -> F32 {
  let bad = g g
  let c = half(g)
  c + bad
}

pub fn generic[T: Copy](a: T, b: T) -> T {
  let bad = a a
  let d = b
  if true { d } else { bad }
}
"#;

/// Correct, then broken, then correct again.
const GOOD: &str = r#"pub flow osc(x: F32 at sample, amount: F32 at param) -> F32 at sample {
  let scaled = x * amount
  let half = amount * 0.5
  let y = scaled + half * prev~(^y)
  y
}

pub fn gain(g: F32) -> F32 {
  let twice = g * 2.0
  twice
}
"#;
const BROKEN: &str = r#"pub flow osc(x: F32 at sample, amount: F32 at param) -> F32 at sample {
  let scaled = x * amount
  let half = amount *
  let y = scaled + half * prev~(^y)
  y
}

pub fn gain(g: F32) -> F32 {
  let twice = g * 2.0 )
  twice
}
"#;

/// A flow without a body opener in another module (§18.1).
const NEIGHBOR: &str = r#"pub fn g(y: F32) -> F32 {
  y
}
"#;
const NO_BODY: &str = r#"flow f(x: F32 at sample) -> F32 at sample
  x
}
"#;

const FORHEAD: &str = r#"fn f(i: F32) -> F32 {
    var t: F32 = 0.0
    for i in 0 ..< 4
        let s = i
        t = t + 1.0
    }
    t
}
"#;
const FLOWPAR: &str = r#"flow f(k: F32 at sample) -> [F32; 4] at sample {
    let s = par k in 0..<4
        let y = k
    }
    s
}
"#;
const PARFN: &str = r#"fn f(i: F32) -> F32 {
    let a = par i in 0..<4
        let y = i
    }
    i
}
"#;
const CLOSURE: &str = r#"fn f(x: F32) -> F32 {
    let g = fn(x)
        let y = x
        y
    }
    x
}
"#;
const IDX: &str = r#"fn f(k: U32) -> U32 {
    var t: U32 = 0
    for i in 0 ..< 4 {
        t = t + i +
    }
    t
}
"#;
const INFER: &str = r#"fn f(x: U8) -> U8 {
    var a = [0; 4]
    let o = None
    let n = 7
    let k = (n, 1)
    a[0] = x +)
    let p: Option[U8] = o q
    let r: U64 = n q
    let m = x
    m
}
"#;
const ANN: &str = r#"fn f(x: F32) -> F32 {
    let a = x x
    let c: F32 = a
    let d: F32 = a + 1.0
    c
}
"#;

/// One frame: the headers, an empty line, `Content-Length` bytes of JSON. `None` at the end.
fn read_frame(out: &mut impl BufRead) -> Option<Value> {
    let mut length = None;
    loop {
        let mut line = String::new();
        if out.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let header = line.trim_end_matches(['\r', '\n']);
        if header.is_empty() {
            break;
        }
        if let Some((name, value)) = header.split_once(':')
            && name.eq_ignore_ascii_case("content-length")
        {
            length = value.trim().parse::<usize>().ok();
        }
    }
    let mut body = vec![0; length?];
    out.read_exact(&mut body).ok()?;
    serde_json::from_slice(&body).ok()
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
fn path_of(uri: &str) -> Option<String> {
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

/// The name marked by `⟦` and `⟧` in a piece of text that is in the file exactly once: its range and a
/// position inside it.
fn name(text: &str, marked: &str) -> (Value, Value) {
    let (before, rest) = marked.split_once('⟦').unwrap_or_else(|| panic!("no mark in {marked:?}"));
    let (word, after) = rest.split_once('⟧').unwrap_or_else(|| panic!("no mark in {marked:?}"));
    let plain = format!("{before}{word}{after}");
    let found: Vec<usize> = text.match_indices(&plain).map(|(i, _)| i).collect();
    assert_eq!(found.len(), 1, "{marked:?} is not in the text exactly once");
    let start = found[0] + before.len();
    let second = word.chars().next().map_or(0, char::len_utf8);
    let middle = if second < word.len() { start + second } else { start };
    let range = json!({ "start": position(&text[..start]), "end": position(&text[..start + word.len()]) });
    (range, position(&text[..middle]))
}

/// One open document.
struct Doc {
    path: PathBuf,
    version: i64,
    text: String,
}

struct Lsp {
    child: Child,
    stdin: ChildStdin,
    rx: Receiver<Value>,
    deadline: Instant,
    next_id: i64,
    docs: Vec<Doc>,
    /// The diagnostics published so far: the path and the list.
    published: Vec<(String, Value)>,
    wrong: Vec<String>,
}

/// The server never outlives the test, a failing one too.
impl Drop for Lsp {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Lsp {
    fn start() -> Lsp {
        let mut child = Command::new(ONSA)
            .arg("lsp")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("run onsa lsp");
        let stdin = child.stdin.take().expect("piped");
        let mut stdout = BufReader::new(child.stdout.take().expect("piped"));
        let (tx, rx) = channel();
        std::thread::spawn(move || {
            while let Some(frame) = read_frame(&mut stdout) {
                if tx.send(frame).is_err() {
                    break;
                }
            }
        });
        Lsp {
            child,
            stdin,
            rx,
            deadline: Instant::now() + LIMIT,
            next_id: 0,
            docs: Vec::new(),
            published: Vec::new(),
            wrong: Vec::new(),
        }
    }

    fn send(&mut self, message: &Value) {
        let body = message.to_string();
        write!(self.stdin, "Content-Length: {}\r\n\r\n{body}", body.len())
            .and_then(|()| self.stdin.flush())
            .unwrap_or_else(|e| panic!("the server does not take {message}: {e}"));
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }));
    }

    /// The next message of the server; publications are kept, and a request of the server is answered.
    fn take(&mut self, what: &str) -> Value {
        let wait = self.deadline.saturating_duration_since(Instant::now());
        let m = self.rx.recv_timeout(wait).unwrap_or_else(|e| panic!("no {what} ({e:?})"));
        if m["method"] == "textDocument/publishDiagnostics" {
            let path = m["params"]["uri"].as_str().and_then(path_of).unwrap_or_default();
            self.published.push((path, m["params"]["diagnostics"].clone()));
        } else if m.get("method").is_some() && m.get("id").is_some() {
            self.send(&json!({ "jsonrpc": "2.0", "id": m["id"], "result": null }));
        }
        m
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        self.next_id += 1;
        let id = json!(self.next_id);
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        loop {
            let m = self.take(method);
            if m.get("method").is_none() && m["id"] == id {
                return m;
            }
        }
    }

    fn expect(&mut self, ok: bool, what: impl FnOnce() -> String) {
        if !ok {
            self.wrong.push(what());
        }
    }

    fn open(&mut self, path: &Path, text: &str) -> usize {
        self.docs.push(Doc { path: path.to_path_buf(), version: 1, text: text.to_string() });
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri(path), "languageId": "onsa", "version": 1, "text": text } }),
        );
        self.docs.len() - 1
    }

    /// A change that is not saved (the whole text).
    fn change(&mut self, doc: usize, text: &str) {
        let d = &mut self.docs[doc];
        d.version += 1;
        d.text = text.to_string();
        let (uri, version) = (uri(&d.path), d.version);
        self.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": uri, "version": version }, "contentChanges": [{ "text": text }] }),
        );
    }

    /// `result` of a hover or definition inside the name, and the range of the name.
    fn ask(&mut self, method: &str, doc: usize, marked: &str) -> (Value, Value) {
        let (range, at) = name(&self.docs[doc].text, marked);
        let params = json!({ "textDocument": { "uri": uri(&self.docs[doc].path) }, "position": at });
        let reply = self.request(method, params);
        let ok = reply.get("error").is_none() && reply.get("result").is_some();
        self.expect(ok, || format!("{method} {marked:?}: no result: {reply}"));
        (range, reply["result"].clone())
    }

    fn file_of(&self, doc: usize) -> String {
        self.docs[doc].path.file_name().unwrap_or_default().to_string_lossy().into_owned()
    }

    fn hover(&mut self, doc: usize, marked: &str, want: &str) {
        let (range, result) = self.ask("textDocument/hover", doc, marked);
        let value = result["contents"]["value"].as_str().unwrap_or_default();
        let value = value.strip_suffix('\n').unwrap_or(value);
        let ok = result["contents"]["kind"] == "plaintext" && value == want && result["range"] == range;
        let file = self.file_of(doc);
        self.expect(ok, || format!("{file}: hover {marked:?}: want {want:?} at {range}, got {result}"));
    }

    /// The definition of the name is the name marked in the document `to`.
    fn definition(&mut self, doc: usize, marked: &str, to: usize, target: &str) {
        let (want, _) = name(&self.docs[to].text, target);
        let (_, result) = self.ask("textDocument/definition", doc, marked);
        let got = result["uri"].as_str().and_then(path_of);
        let ok = got.as_deref() == self.docs[to].path.to_str() && result["range"] == want;
        let file = self.file_of(doc);
        self.expect(ok, || format!("{file}: definition {marked:?}: want {target:?} at {want}, got {result}"));
    }

    fn null(&mut self, method: &str, doc: usize, marked: &str) {
        let (_, result) = self.ask(method, doc, marked);
        let file = self.file_of(doc);
        self.expect(result.is_null(), || format!("{file}: {method} {marked:?}: want null, got {result}"));
    }

    fn no_hover(&mut self, doc: usize, marked: &str) {
        self.null("textDocument/hover", doc, marked);
    }

    fn no_definition(&mut self, doc: usize, marked: &str) {
        self.null("textDocument/definition", doc, marked);
    }

    /// The codes of the diagnostics of the document, published when it was opened.
    fn codes(&mut self, doc: usize) -> Vec<String> {
        let path = self.docs[doc].path.to_string_lossy().into_owned();
        loop {
            if let Some((_, list)) = self.published.iter().rev().find(|p| p.0 == path) {
                return list
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|d| d["code"].as_str().unwrap_or_default().to_string())
                    .collect();
            }
            self.take("publishDiagnostics");
        }
    }

    fn interface_and_plan(&mut self, doc: usize) -> [Value; 2] {
        let document = json!({ "uri": uri(&self.docs[doc].path) });
        [
            self.request("onsa/interface", json!({ "textDocument": document }))["result"].clone(),
            self.request("onsa/flowPlan", json!({ "textDocument": document, "flow": "osc" }))["result"].clone(),
        ]
    }
}

/// The answers for the program without errors, which the fixed text gives again.
fn correct_answers(s: &mut Lsp, doc: usize) {
    s.hover(doc, "let ⟦half⟧ =", "half: F32 at param");
    s.hover(doc, "let ⟦y⟧ =", "y: F32 at sample");
    s.hover(doc, "let ⟦twice⟧ =", "twice: F32");
}

#[test]
fn recovered_statements_answer_hover_and_definition() {
    let dir = Dir::bare("lsp_recovery");
    dir.write("heading/onsa.toml", MANIFEST);
    dir.write("heading/src/a.onsa", NEIGHBOR);
    dir.write("heading/src/b.onsa", NO_BODY);
    dir.write("pkg/onsa.toml", MANIFEST);
    dir.write("pkg/main.onsa", MAIN);
    dir.write("pkg/other.onsa", OTHER);
    dir.write("fix/onsa.toml", MANIFEST);
    dir.write("fix/main.onsa", GOOD);
    let top = dir.root().canonicalize().expect("the directory");

    let mut s = Lsp::start();
    s.request(
        "initialize",
        json!({
            "processId": null,
            "rootUri": null,
            "initializationOptions": { "diagnosticsDelayMs": DELAY_MS },
            "capabilities": {},
        }),
    );
    s.notify("initialized", json!({}));

    // The diagnostics are those of the ordinary check.
    let one = s.open(&top.join("one.onsa"), ONE);
    let codes = s.codes(one);
    s.expect(codes == ["E0002"], || format!("one.onsa: want one E0002, got {codes:?}"));

    // A missing opening brace cannot prevent navigation in the rest of the package.
    let a = s.open(&top.join("heading/src/a.onsa"), NEIGHBOR);
    s.hover(a, "  ⟦y⟧", "y: F32");
    s.definition(a, "  ⟦y⟧", a, "g(⟦y⟧:");

    // Skipping a binding must not expose an outer namesake (§18.3, S-1528).
    for (file, text, usage) in [
        ("forhead.onsa", FORHEAD, "let s = ⟦i⟧"),
        ("flowpar.onsa", FLOWPAR, "let y = ⟦k⟧"),
        ("parfn.onsa", PARFN, "let y = ⟦i⟧"),
        ("closure.onsa", CLOSURE, "let y = ⟦x⟧"),
    ] {
        let doc = s.open(&top.join(file), text);
        s.no_hover(doc, usage);
        s.no_definition(doc, usage);
    }

    let tilde = s.open(&top.join("tilde.onsa"), &FLOWPAR.replace("par k", "par~ k"));
    s.no_definition(tilde, "let y = ⟦k⟧");

    // A lost constraint leaves literal types open, but a written type survives.
    let idx = s.open(&top.join("idx.onsa"), IDX);
    s.no_hover(idx, "for ⟦i⟧ in");
    let infer = s.open(&top.join("infer.onsa"), INFER);
    s.no_hover(infer, "var ⟦a⟧ =");
    s.no_hover(infer, "let ⟦n⟧ =");
    s.no_hover(infer, "let ⟦k⟧ =");
    s.hover(infer, "let ⟦m⟧ =", "m: U8");
    let float =
        s.open(&top.join("lit.onsa"), "fn f(x: F64) -> F64 {\n    let g = 0.5\n    let y: F64 = x * g a\n    y\n}\n");
    s.no_hover(float, "let ⟦g⟧ =");
    let ann = s.open(&top.join("ann.onsa"), ANN);
    s.hover(ann, "let ⟦c⟧:", "c: F32");
    s.hover(ann, "let ⟦d⟧:", "d: F32");

    // Functions.
    let f = s.open(&top.join("fns.onsa"), FNS);
    // The line ends; the binding of a broken statement stays, without a type.
    s.hover(f, "⟦acc⟧ = acc + g", "acc: F32");
    s.no_hover(f, "let bad = ⟦g⟧ g\n  acc");
    s.no_definition(f, "let bad = ⟦g⟧ g\n  acc");
    s.definition(f, "let d = ⟦bad⟧", f, "let ⟦bad⟧ = g g\n  acc");
    s.no_hover(f, "let d = ⟦bad⟧");
    // `;` at the end of a line; a broken `var` with its type written.
    s.definition(f, "let e = ⟦semi⟧", f, "let ⟦semi⟧ =");
    s.hover(f, "let f = ⟦count⟧", "count: U32");
    // A line that only a statement starts.
    s.hover(f, "let ⟦z⟧ = g * 3.0", "z: F32");
    // A line that goes on does not end the statement, broken or not.
    s.no_definition(f, "+\n    ⟦g⟧\n");
    s.hover(f, "let ⟦n⟧ = g +", "n: F32");
    // The `}` of the block, on the line of the broken statement.
    s.hover(f, "else { ⟦g⟧ * 5.0 }", "g: F32");
    // Bindings that are lost: nothing after them in the block, not even a name of before.
    s.hover(f, "let ⟦w⟧ = g * 4.0", "w: F32");
    s.no_definition(f, "let z = ⟦w⟧ + g");
    s.no_definition(f, "t + u + ⟦v⟧");
    s.definition(f, "let after = ⟦v⟧", f, "let ⟦v⟧ = g * 4.0");
    // The names of the skipped text and of a pattern that cannot be read answer nothing.
    s.no_definition(f, "g let ⟦w⟧ = g * 5.0");
    s.no_definition(f, "⟦t⟧ + u + v");
    // A `let` inside braces of the skipped text loses nothing.
    s.hover(f, "let ⟦kept⟧ = g * 2.0", "kept: F32");
    // Several broken statements, in a loop, in a function value and outside.
    s.hover(f, "sum + ⟦step⟧", "step: F32");
    s.hover(f, "    ⟦twice⟧\n", "twice: F32");
    s.hover(f, "let ⟦last⟧ =", "last: F32");
    // The body of a test.
    s.hover(f, "assert(⟦two⟧ >", "two: F32");

    // Flows.
    let g = s.open(&top.join("flows.onsa"), FLOWS);
    s.hover(g, "let ⟦y⟧ = scaled", "y: F32 at sample");
    s.hover(g, "let ⟦half⟧ =", "half: F32 at param");
    s.hover(g, "let ⟦rate⟧ =", "rate: F32 at init");
    s.hover(g, "y * ⟦k⟧ +", "k: F32");
    s.no_hover(g, "let bad = ⟦src⟧ src");
    s.definition(g, "let d = ⟦bad⟧", g, "let ⟦bad⟧ = src src");
    s.no_hover(g, "let d = ⟦bad⟧");
    // The type is known and the clock is not.
    s.no_hover(g, "let ⟦noted⟧:");
    s.no_hover(g, "let held = ⟦cut⟧");
    // What reads a broken binding has no known type or clock.
    s.no_hover(g, "let ⟦mixed⟧ =");
    s.definition(g, "held + ⟦mixed⟧", g, "let ⟦mixed⟧ =");
    s.hover(g, "rate + ⟦n⟧ +", "n: F32 at sample");
    // Errors inside nested blocks: the text after the block and after `else` is read.
    s.hover(g, "else { ⟦x⟧ * 2.0 }", "x: F32 at sample");
    s.hover(g, "let ⟦after⟧ = x * g", "after: F32 at sample");
    s.hover(g, "let ⟦w⟧ = x * 4.0", "w: F32 at sample");
    s.no_definition(g, "let z = ⟦w⟧ + x");

    // A bracket that is not closed, the end of the file and a `{` that is not closed.
    let p = s.open(&top.join("paren.onsa"), PAREN);
    s.hover(p, "⟦kept⟧ + a", "kept: F32");
    let e = s.open(&top.join("end_fn.onsa"), END_FN);
    s.hover(e, "let ⟦a⟧ = g", "a: F32");
    s.no_definition(e, "let b: F32 = ⟦a⟧ +");
    // The statement that the end of the file cuts keeps no binding.
    s.no_hover(e, "let ⟦b⟧:");
    s.no_definition(e, "let ⟦b⟧:");
    let e = s.open(&top.join("end_flow.onsa"), END_FLOW);
    s.hover(e, "let ⟦a⟧ = x", "a: F32 at sample");
    let u = s.open(&top.join("unclosed.onsa"), UNCLOSED);
    s.hover(u, "let ⟦c⟧ = a", "c: F32");

    // Another module and a generic function.
    let other = s.open(&top.join("pkg/other.onsa"), OTHER);
    let m = s.open(&top.join("pkg/main.onsa"), MAIN);
    s.definition(m, "let c = ⟦half⟧(g)", other, "fn ⟦half⟧(");
    s.hover(m, "let ⟦c⟧ =", "c: F32");
    s.hover(m, "{ ⟦d⟧ } else", "d: T");

    // Correct, broken, correct: nothing of the broken text stays.
    let x = s.open(&top.join("fix/main.onsa"), GOOD);
    correct_answers(&mut s, x);
    let before = s.interface_and_plan(x);
    s.expect(!before[0].is_null() && !before[1].is_null(), || format!("onsa/interface, onsa/flowPlan: {before:?}"));
    s.change(x, BROKEN);
    s.definition(x, "scaled + ⟦half⟧ *", x, "let ⟦half⟧ =");
    s.no_hover(x, "let ⟦half⟧ =");
    s.no_hover(x, "let ⟦twice⟧ =");
    s.change(x, GOOD);
    correct_answers(&mut s, x);
    let after = s.interface_and_plan(x);
    s.expect(after == before, || format!("onsa/interface, onsa/flowPlan after the fix: {before:?} then {after:?}"));

    let count = s.wrong.len();
    assert!(s.wrong.is_empty(), "{count} expectations do not hold:\n{}", s.wrong.join("\n"));
    let done = s.request("shutdown", Value::Null);
    assert!(done.get("result").is_some_and(Value::is_null), "{done}");
    s.notify("exit", Value::Null);
}
