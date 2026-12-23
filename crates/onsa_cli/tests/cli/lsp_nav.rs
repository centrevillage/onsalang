//! Hover, definition and the text of std in `onsa lsp` (LSP 3.17 `textDocument/hover` and
//! `textDocument/definition`, 3.18 `workspace/textDocumentContent`; spec §2.1, §11, §15.1; S-1505 4,
//! S-1528): one conversation with one server, as an editor holds it. The expected text of an item
//! is its line in `onsa interface` with the `///` lines above it, without the value of a constant,
//! the attributes of the inputs of a flow, the generated members of a flow and the members of a
//! struct or an enum; a local is `name: type` and, in the body of a flow, ` at clock` (none for a
//! constant). Every expectation that does not hold is listed at the end in one failure.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

/// The whole conversation.
const LIMIT: Duration = Duration::from_secs(10);
/// The waiting time before the check after a change that the conversation asks for: longer than the
/// conversation, so that every answer after a change is given inside it.
const DELAY_MS: u64 = 60_000;

const MANIFEST: &str = "[package]\nname = \"nav\"\nedition = \"2026\"\n";
const MAIN: &str = r#"//! The main module.

use dsp.filter
use dsp.filter.{Gain, LEVEL, Mode, Pair, clip, first}
use std.array
use std.dsp.smooth
use std.math
use std.math.sin

pub fn locals(n: U32, g: F32) -> F32 {
  let base = g * 2.0
  let (left, right) = (base, clip(base))
  var acc = 0.0
  for i in 0 ..< n {
    acc = acc + (if i == 0 { left } else { 0.0 })
  }
  let picked: Option[F32] = Some(right)
  let got = match picked {
    Some(v) => v,
    None => 0.0,
  }
  let double = fn(t: F32) -> F32 { t * 2.0 }
  let wave = sin(got) + math.sqrt(got)
  let offset = n + 1
  let moved: [U32; 2] = array.from_fn(fn(j) { first(j, offset) })
  let chosen = first(wave, got)
  double.(acc) + wave + chosen + (if moved[0] == 0 { 1.0 } else { 0.0 })
}

pub fn gain_of(h: Gain) -> Gain {
  h
}

pub fn items(m: Mode, p: Pair) -> F32 {
  let made = Pair { a: 1.0, b: 2.0 }
  let q = made.scaled(2.0)
  let top = Pair.MAX
  let low = Mode.Low
  let lv = LEVEL
  let z = filter.clip(p.a)
  let w = match m {
    Mode.Low => 0.0,
    Mode.High(h) => h,
  }
  let v = match low {
    Mode.Low => 1.0,
    Mode.High(_) => 2.0,
  }
  q + z + w + v + (if top > lv { 1.0 } else { 0.0 })
}

/// Chain.
pub flow chain(
  /// Input signal.
  src: F32 at sample,
  amount: F32 at param,
) -> F32 at sample {
  let scaled = src * amount
  let half = amount * 0.5
  let rate = sample_rate()
  let k = 2.0
  let y = scaled + half * prev~(^y)
  let tail = filter.lp~(y, half)
  let bank = par i in 0 ..< 4 { if i == 0 { y } else { 0.0 } }
  let soft = smooth~(tail, 0.01)
  let held = prev~(soft).when~(amount > 0.0)
  soft * k + bank[0] + rate + held
}

pub flow dec(
  /// Fast input.
  fast: F32 at (sample * 4),
) -> F32 at sample {
  fast[3]
}

pub flow slow(s: F32 at (sample / 4)) -> F32 at sample {
  let t = s * 2.0
  t at sample
}

pub flow gated(e: U32 at event, x: F32 at sample) -> F32 at sample {
  let n = prev~(e)
  x + (if n == 0 { 1.0 } else { 0.0 })
}

pub fn words(v: F32) -> F32 {
  // scaled again
  (if v > 9.0 { panic("音声😀") } else { v })
}
"#;
const FILTER: &str = r#"//! Filters of the test.
//! Second line.

/// Clips to the unit range.
pub rt fn clip(x: F32) -> F32 {
  if x > 1.0 { 1.0 } else { x }
}

/// A level.
pub const LEVEL: U32 = 3

/// A gain.
pub type Gain = F32

/// Two numbers.
pub struct Pair {
  /// The first.
  a: F32,
  b: F32,
}

/// The mode.
pub enum Mode {
  /// Quiet.
  Low,
  High(F32),
}

impl Pair {
  /// Largest.
  pub const MAX: U32 = 7

  /// Scales.
  pub fn scaled(self, k: F32) -> F32 {
    self.a * k
  }
}

/// Low pass.
pub flow lp(
  /// The input.
  x: F32 at sample,
  @param(min: 0.0, max: 1.0, default: 0.5)
  k: F32 at param,
) -> F32 at sample {
  let y = x + k * prev~(^y)
  y
}

pub fn marked(x: I32) -> I32 uses {Alloc} {
  x
}

fn hidden(x: I32) -> I32 {
  x + 1
}

priv fn secret() -> I32 {
  hidden(1)
}

pub fn open() -> I32 {
  secret()
}

/// Picks the first.
pub fn first[T: Copy](a: T, b: T) -> T {
  if keep(b) { a } else { b }
}

fn keep[T: Copy](c: T) -> Bool {
  let kept = c
  drop_it(kept)
}

fn drop_it[T: Copy](_: T) -> Bool {
  true
}
"#;
/// A file with no `onsa.toml` above it, with a name that does not resolve.
const LONE: &str = "pub fn f() -> I32 {\n  nope\n}\nfn g(x: F32) -> F32 { math.sqrt(x) }\n";

const STD_MATH: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/math.onsa"));
const STD_CORE: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/core.onsa"));
const STD_DSP: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/dsp.onsa"));

const LP_HEADING: &str =
    "/// Low pass.\npub flow lp(\n  /// The input.\n  x: F32 at sample,\n  k: F32 at param,\n) -> F32 at sample";
const CHAIN_HEADING: &str = "/// Chain.\npub flow chain(\n  /// Input signal.\n  src: F32 at sample,\n  amount: F32 at param,\n) -> F32 at sample";
const GATED_HEADING: &str = "pub flow gated(\n  e: U32 at event,  // event 0\n  x: F32 at sample,\n) -> F32 at sample";
const SMOOTH_HEADING: &str = "pub flow smooth(\n  x: F32 at sample,\n  time: F32 at param,\n) -> F32 at sample";
const CLIP: &str = "/// Clips to the unit range.\npub rt fn clip(x: F32) -> F32";

/// A directory of its own for one run, removed at the end.
struct Temp(PathBuf);

impl Temp {
    fn new() -> Temp {
        let dir = std::env::temp_dir().join(format!("onsa-lsp-nav-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a temporary directory");
        Temp(std::fs::canonicalize(&dir).expect("its path"))
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        std::fs::create_dir_all(path.parent().expect("a parent")).expect("a directory");
        std::fs::write(&path, text).expect("a file");
        path
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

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

/// The name marked by `⟦` and `⟧` in a piece of text that is in the file exactly once.
struct Name {
    start: Value,
    middle: Value,
    end: Value,
}

fn name(text: &str, marked: &str) -> Name {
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
    fn range(&self) -> Value {
        json!({ "start": self.start, "end": self.end })
    }
}

/// Where in the name the cursor is.
#[derive(Clone, Copy, Debug)]
enum At {
    Start,
    Middle,
    End,
}

impl At {
    fn of(self, name: &Name) -> &Value {
        match self {
            At::Start => &name.start,
            At::Middle => &name.middle,
            At::End => &name.end,
        }
    }
}

/// What a hover says.
enum Want {
    /// This text.
    Text(String),
    /// A use of an input of a flow: the line of its declaration, with or without its `///` lines.
    Input(&'static str, &'static str),
    /// A module: these lines, in either order.
    Module(Vec<String>),
    /// These lines after the indentation is taken off (the contract names no indentation).
    Outdented(&'static str),
    /// A function of std: `pub … ` + this', on one line.
    Std(&'static str),
}

fn text(s: &str) -> Want {
    Want::Text(s.to_string())
}

fn module(path: &str, source: &str) -> Want {
    let mut lines = vec![format!("module {path}")];
    lines.extend(source.lines().take_while(|l| l.starts_with("//!")).map(str::to_string));
    Want::Module(lines)
}

/// The `///` lines right above the line of `source` that starts with `heading`.
fn docs_above(source: &str, heading: &str) -> String {
    let lines: Vec<&str> = source.lines().collect();
    let at = lines.iter().position(|l| l.starts_with(heading)).unwrap_or_else(|| panic!("no {heading}"));
    let first = (0..at).rev().take_while(|&i| lines[i].starts_with("///")).last().expect("a doc comment");
    lines[first..at].join("\n")
}

fn holds(want: &Want, value: &str) -> bool {
    let value = value.strip_suffix('\n').unwrap_or(value);
    match want {
        Want::Text(s) => value == s,
        Want::Input(doc, line) => value == *line || value == format!("{doc}\n{line}"),
        Want::Module(lines) => {
            let mut got: Vec<&str> = value.lines().collect();
            let mut want: Vec<&str> = lines.iter().map(String::as_str).collect();
            got.sort_unstable();
            want.sort_unstable();
            got == want
        }
        Want::Outdented(s) => value.lines().map(str::trim_start).collect::<Vec<_>>().join("\n") == *s,
        Want::Std(tail) => value.starts_with("pub ") && value.ends_with(tail) && !value.contains('\n'),
    }
}

fn say(want: &Want) -> String {
    match want {
        Want::Text(s) => format!("{s:?}"),
        Want::Input(doc, line) => format!("{line:?}, or it below {doc:?}"),
        Want::Module(lines) => format!("the lines {lines:?}"),
        Want::Outdented(s) => format!("{s:?} (indentation aside)"),
        Want::Std(tail) => format!("\"pub …{tail}\""),
    }
}

/// One server, one open document per path, and every expectation that did not hold.
struct Lsp {
    child: Child,
    stdin: ChildStdin,
    rx: Receiver<Value>,
    deadline: Instant,
    next_id: i64,
    /// The open documents: path, version, text.
    docs: Vec<(PathBuf, i64, String)>,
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
        let mut child = Command::new(env!("CARGO_BIN_EXE_onsa"))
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
        Lsp { child, stdin, rx, deadline: Instant::now() + LIMIT, next_id: 0, docs: Vec::new(), wrong: Vec::new() }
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

    /// The response to a request. Notifications are passed over, and a request of the server is
    /// answered so that it does not wait.
    fn request(&mut self, method: &str, params: Value) -> Value {
        self.next_id += 1;
        let id = json!(self.next_id);
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        loop {
            let wait = self.deadline.saturating_duration_since(Instant::now());
            let m = self.rx.recv_timeout(wait).unwrap_or_else(|e| panic!("no response to {method} ({e:?})"));
            if m.get("method").is_none() && m["id"] == id {
                return m;
            }
            if m.get("method").is_some() && m.get("id").is_some() {
                self.send(&json!({ "jsonrpc": "2.0", "id": m["id"], "result": null }));
            }
        }
    }

    fn expect(&mut self, ok: bool, what: impl FnOnce() -> String) {
        if !ok {
            self.wrong.push(what());
        }
    }

    fn open(&mut self, path: &Path, text: &str) {
        self.docs.push((path.to_path_buf(), 1, text.to_string()));
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri(path), "languageId": "onsa", "version": 1, "text": text } }),
        );
    }

    /// A change that is not saved (the whole text).
    fn change(&mut self, path: &Path, text: &str) {
        let doc = self.docs.iter_mut().find(|d| d.0 == path).expect("open");
        doc.1 += 1;
        doc.2 = text.to_string();
        let version = doc.1;
        self.notify(
            "textDocument/didChange",
            json!({ "textDocument": { "uri": uri(path), "version": version },
                    "contentChanges": [{ "text": text }] }),
        );
    }

    fn text_of(&self, path: &Path) -> String {
        self.docs.iter().find(|d| d.0 == path).expect("open").2.clone()
    }

    /// `result` of a hover or definition at a place in the name; a missing `result` member is a failure.
    fn ask(&mut self, method: &str, path: &Path, marked: &str, at: At) -> Option<(Name, Value)> {
        let n = name(&self.text_of(path), marked);
        let params = json!({ "textDocument": { "uri": uri(path) }, "position": at.of(&n) });
        let reply = self.request(method, params);
        match reply.get("result") {
            Some(result) if reply.get("error").is_none() => Some((n, result.clone())),
            _ => {
                self.wrong.push(format!("{method} {marked:?} {at:?}: no result: {reply}"));
                None
            }
        }
    }

    fn hover_at(&mut self, path: &Path, marked: &str, at: At, want: Want) {
        let Some((n, result)) = self.ask("textDocument/hover", path, marked, at) else { return };
        let value = result["contents"]["value"].as_str().unwrap_or_default();
        let ok = result["contents"]["kind"] == "plaintext" && holds(&want, value) && result["range"] == n.range();
        self.expect(ok, || format!("hover {marked:?} {at:?}: want {} at {}, got {result}", say(&want), n.range()));
    }

    fn hover(&mut self, path: &Path, marked: &str, want: Want) {
        self.hover_at(path, marked, At::Middle, want);
    }

    fn null(&mut self, method: &str, path: &Path, marked: &str) {
        let Some((_, result)) = self.ask(method, path, marked, At::Middle) else { return };
        self.expect(result.is_null(), || format!("{method} {marked:?}: want null, got {result}"));
    }

    fn no_hover(&mut self, path: &Path, marked: &str) {
        self.null("textDocument/hover", path, marked);
    }

    fn no_definition(&mut self, path: &Path, marked: &str) {
        self.null("textDocument/definition", path, marked);
    }

    /// The definition of the name is the name marked in the file `to` (its open text, else `disk`).
    fn definition(&mut self, path: &Path, marked: &str, to: &Path, disk: &str, target: &str) {
        let text = self.docs.iter().find(|d| d.0 == to).map_or_else(|| disk.to_string(), |d| d.2.clone());
        let want = name(&text, target).range();
        let Some((_, result)) = self.ask("textDocument/definition", path, marked, At::Middle) else { return };
        let got = result["uri"].as_str().and_then(path_of);
        let ok = got.as_deref() == to.to_str() && result["range"] == want;
        self.expect(ok, || format!("definition {marked:?}: want {} {want}, got {result}", to.display()));
    }

    /// The top of a file that is a module.
    fn definition_module(&mut self, path: &Path, marked: &str, target: &str) {
        let Some((_, result)) = self.ask("textDocument/definition", path, marked, At::Middle) else { return };
        let top = json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 0 } });
        let got = result["uri"].as_str().unwrap_or_default();
        let ok = (got == target || path_of(got).as_deref() == Some(target)) && result["range"] == top;
        self.expect(ok, || format!("definition {marked:?}: want the top of {target}, got {result}"));
    }

    /// The definition is in std: its URI, and the text asked for with that URI has the name there.
    fn definition_std(&mut self, path: &Path, marked: &str, std_uri: &str, source: &str, target: &str) {
        let want = name(source, target).range();
        let Some((_, result)) = self.ask("textDocument/definition", path, marked, At::Middle) else { return };
        let ok = result["uri"] == std_uri && result["range"] == want;
        self.expect(ok, || format!("definition {marked:?}: want {std_uri} {want}, got {result}"));
    }

    fn content(&mut self, std_uri: &str, source: &str) {
        let reply = self.request("workspace/textDocumentContent", json!({ "uri": std_uri }));
        let ok = reply["result"]["text"].as_str() == Some(source);
        self.expect(ok, || {
            let head: String = reply.to_string().chars().take(200).collect();
            format!("the text of {std_uri}: want the file of std, got {head}")
        });
    }

    fn no_content(&mut self, std_uri: &str) {
        let reply = self.request("workspace/textDocumentContent", json!({ "uri": std_uri }));
        let ok = reply["error"]["code"] == -32602;
        self.expect(ok, || format!("the text of {std_uri}: want the error -32602, got {reply}"));
    }
}

#[test]
fn hover_definition_and_the_text_of_std() {
    let dir = Temp::new();
    let toml = dir.write("pkg/onsa.toml", MANIFEST);
    let main = dir.write("pkg/main.onsa", MAIN);
    let filter = dir.write("pkg/dsp/filter.onsa", FILTER);
    let lone = dir.write("lone/lone.onsa", LONE);
    assert!(toml.is_file());
    let filter_path = filter.to_str().expect("a UTF-8 path").to_string();
    let m = main.as_path();
    let f = filter.as_path();

    let mut s = Lsp::start();
    let init = s.request(
        "initialize",
        json!({
            "processId": null,
            "rootUri": null,
            "initializationOptions": { "diagnosticsDelayMs": DELAY_MS },
            "capabilities": {
                "workspace": { "textDocumentContent": { "dynamicRegistration": false } },
                "textDocument": { "hover": { "contentFormat": ["markdown", "plaintext"] } },
            },
        }),
    );
    let capabilities = &init["result"]["capabilities"];
    s.expect(capabilities["hoverProvider"] == true, || format!("hoverProvider: {capabilities}"));
    s.expect(capabilities["definitionProvider"] == true, || format!("definitionProvider: {capabilities}"));
    s.expect(capabilities["workspace"]["textDocumentContent"]["schemes"] == json!(["onsa"]), || {
        format!("workspace.textDocumentContent.schemes: {capabilities}")
    });
    s.notify("initialized", json!({}));
    s.open(m, MAIN);
    s.open(f, FILTER);
    s.open(&lone, LONE);

    // The bindings of a function and their uses.
    s.hover(m, "pub fn locals(⟦n⟧: U32", text("n: U32"));
    s.hover_at(m, "(base, clip(⟦base⟧))", At::End, text("base: F32"));
    s.hover_at(m, "let (⟦left⟧, right)", At::Start, text("left: F32"));
    s.hover(m, "for ⟦i⟧ in", text("i: U32"));
    s.hover(m, "Some(v) => ⟦v⟧,", text("v: F32"));
    s.hover(m, "let ⟦double⟧ =", text("double: fn(F32) -> F32"));
    s.hover(m, "first(j, ⟦offset⟧)", text("offset: U32"));
    // After characters of three bytes and one unit and of four bytes and two units.
    s.hover(m, "panic(\"音声😀\") } else { ⟦v⟧ })", text("v: F32"));

    // Items, at their declarations and where they are used.
    s.hover_at(m, "(base, ⟦clip⟧(base))", At::End, text(CLIP));
    s.hover(m, "let lv = ⟦LEVEL⟧", text("/// A level.\npub const LEVEL: U32"));
    s.hover(m, "h: ⟦Gain⟧) ->", text("/// A gain.\npub type Gain = F32"));
    s.hover(f, "pub struct ⟦Pair⟧", text("/// Two numbers.\npub struct Pair  // Copy; size 8, align 4"));
    s.hover(m, "p.⟦a⟧)", text("/// The first.\na: F32  // offset 0"));
    s.hover(m, "⟦Mode⟧.Low\n", text("/// The mode.\npub enum Mode  // Copy; size 8, align 4"));
    s.hover(m, "let low = Mode.⟦Low⟧", text("/// Quiet.\nLow"));
    s.hover(m, "made.⟦scaled⟧(", text("/// Scales.\npub fn scaled(self, k: F32) -> F32"));
    s.hover(m, "Pair.⟦MAX⟧", Want::Outdented("/// Largest.\npub const MAX: U32"));
    s.hover(f, "pub fn ⟦marked⟧", text("pub fn marked(x: I32) -> I32 uses {Alloc}"));
    s.hover(f, "priv fn ⟦secret⟧", text("priv fn secret() -> I32"));
    s.hover(m, "chosen = ⟦first⟧(wave", text("/// Picks the first.\npub fn first[T: Copy](a: T, b: T) -> T"));
    s.hover(m, "⟦sin⟧(got)", Want::Std("fn sin[T: Float](x: T) -> T"));

    // Modules.
    s.hover(m, "⟦filter⟧.clip(p.a)", module("dsp.filter", FILTER));
    s.hover(m, "use ⟦dsp⟧.filter\n", Want::Module(vec!["module dsp".to_string()]));
    s.hover(m, "use std.⟦math⟧\n", module("std.math", STD_MATH));

    // Flows: headings, inputs, locals and their clocks.
    s.hover(m, "pub flow ⟦chain⟧(", text(CHAIN_HEADING));
    s.hover(m, "  ⟦src⟧: F32 at sample,", text("/// Input signal.\nsrc: F32 at sample"));
    s.hover(m, "= ⟦src⟧ * amount", Want::Input("/// Input signal.", "src: F32 at sample"));
    s.hover(m, "let ⟦half⟧ =", text("half: F32 at param"));
    s.hover(m, "let ⟦rate⟧ =", text("rate: F32 at init"));
    s.hover(m, "soft * ⟦k⟧ +", text("k: F32"));
    s.hover(m, "prev~(^⟦y⟧)\n  let tail", text("y: F32 at sample"));
    s.hover(m, "let ⟦bank⟧ =", text("bank: [F32; 4] at sample"));
    s.hover(m, "if ⟦i⟧ == 0 { y }", text("i: U32 at init"));
    s.hover(m, "filter.⟦lp⟧~(", text(LP_HEADING));
    s.hover(f, "  ⟦x⟧: F32 at sample,", text("/// The input.\nx: F32 at sample"));
    let smooth = format!("{}\n{SMOOTH_HEADING}", docs_above(STD_DSP, "pub flow smooth("));
    s.hover(m, "= ⟦smooth⟧~(", Want::Text(smooth));
    s.hover(m, "  ⟦fast⟧: F32 at (sample * 4)", text("/// Fast input.\nfast: F32 at (sample * 4)"));
    s.hover(m, "⟦fast⟧[3]", Want::Input("/// Fast input.", "fast: [F32; 4] at sample"));
    s.hover(m, "let ⟦t⟧ = s * 2.0", text("t: F32 at (sample / 4)"));
    s.hover(m, "gated(⟦e⟧: U32 at event", text("e: U32 at event"));
    s.hover(m, "pub flow ⟦gated⟧(", text(GATED_HEADING));

    // Nothing to say.
    s.no_hover(m, "⟦prev⟧~(soft)");
    s.no_hover(m, ".⟦when⟧~(");
    s.no_hover(m, "amount * ⟦0.5⟧");
    s.no_hover(m, "⟦let⟧ rate =");
    s.no_hover(m, "let k ⟦=⟧ 2.0");
    s.no_hover(m, "// ⟦scaled⟧ again");
    s.no_hover(&lone, "  ⟦nope⟧");

    // Definitions of bindings.
    s.definition(m, "clip(⟦base⟧))", m, MAIN, "let ⟦base⟧ =");
    s.definition(m, "Some(⟦right⟧)", m, MAIN, "let (left, ⟦right⟧)");
    s.definition(m, "double.(⟦acc⟧)", m, MAIN, "var ⟦acc⟧ = 0.0");
    s.definition(m, "if ⟦i⟧ == 0 { left }", m, MAIN, "for ⟦i⟧ in");
    s.definition(m, "Some(v) => ⟦v⟧,", m, MAIN, "Some(⟦v⟧) =>");
    s.definition(m, "{ ⟦t⟧ * 2.0 }", m, MAIN, "fn(⟦t⟧: F32)");
    s.definition(m, "= ⟦src⟧ * amount", m, MAIN, "  ⟦src⟧: F32 at sample,");
    s.definition(m, "prev~(^⟦y⟧)\n  let tail", m, MAIN, "let ⟦y⟧ = scaled");
    s.definition(m, "⟦fast⟧[3]", m, MAIN, "  ⟦fast⟧: F32 at (sample * 4)");
    s.definition(m, "panic(\"音声😀\") } else { ⟦v⟧ })", m, MAIN, "pub fn words(⟦v⟧: F32)");

    // Definitions of items, their members and modules.
    s.definition(m, "pub fn ⟦items⟧(", m, MAIN, "pub fn ⟦items⟧(");
    s.definition(m, "(base, ⟦clip⟧(base))", f, FILTER, "pub rt fn ⟦clip⟧(");
    s.definition(m, "Pair, ⟦clip⟧, first}", f, FILTER, "pub rt fn ⟦clip⟧(");
    s.definition(m, "filter.⟦lp⟧~(", f, FILTER, "pub flow ⟦lp⟧(");
    s.definition(m, "let made = ⟦Pair⟧ {", f, FILTER, "pub struct ⟦Pair⟧");
    s.definition(m, "Pair { ⟦a⟧: 1.0", f, FILTER, "  ⟦a⟧: F32,");
    s.definition(m, "made.⟦scaled⟧(", f, FILTER, "pub fn ⟦scaled⟧");
    s.definition(m, "Pair.⟦MAX⟧", f, FILTER, "pub const ⟦MAX⟧");
    s.definition(m, "Mode.⟦High⟧(h)", f, FILTER, "  ⟦High⟧(F32)");
    s.definition(m, "let lv = ⟦LEVEL⟧", f, FILTER, "pub const ⟦LEVEL⟧");
    s.definition(m, "h: ⟦Gain⟧) ->", f, FILTER, "pub type ⟦Gain⟧");
    s.definition(m, "chosen = ⟦first⟧(wave", f, FILTER, "pub fn ⟦first⟧[");
    s.definition_module(m, "⟦filter⟧.clip(p.a)", &filter_path);
    s.definition_module(m, "use std.⟦math⟧\n", "onsa:///std/math.onsa");
    s.definition_std(m, "⟦sin⟧(got)", "onsa:///std/math.onsa", STD_MATH, "fn ⟦sin⟧[");
    s.definition_std(m, "= ⟦smooth⟧~(", "onsa:///std/dsp.onsa", STD_DSP, "pub flow ⟦smooth⟧(");
    s.definition_std(m, "= ⟦Some⟧(right)", "onsa:///std/core.onsa", STD_CORE, "  ⟦Some⟧(T),");
    s.no_definition(m, "use ⟦dsp⟧.filter\n");
    s.no_definition(m, "⟦prev⟧~(soft)");
    s.no_definition(&lone, "  ⟦nope⟧");
    // A candidate for the missing head must leave no reference, even on the member.
    for marked in ["⟦math⟧.sqrt(x)", "math.⟦sqrt⟧(x)"] {
        s.no_hover(&lone, marked);
        s.no_definition(&lone, marked);
    }

    // The text of std.
    s.content("onsa:///std/math.onsa", STD_MATH);
    s.content("onsa:///std/core.onsa", STD_CORE);
    s.content("onsa:///std/dsp.onsa", STD_DSP);
    s.no_content("onsa:///std/nothing.onsa");

    // A change that is not saved: the next request answers with the new text.
    let edited = MAIN.replacen(
        "  double.(acc) + wave + chosen + (",
        "  let fresh = n + 1\n  double.(acc) + wave + chosen + (if fresh > 0 { 1.0 } else { 0.0 }) + (",
        1,
    );
    assert_ne!(edited, MAIN);
    s.change(m, &edited);
    s.hover(m, "let ⟦fresh⟧ =", text("fresh: U32"));
    // The other file changes, and the names in this one point into the new text.
    let moved = FILTER.replacen("/// Clips to the unit range.", "\n\n/// Clips, changed.", 1);
    assert_ne!(moved, FILTER);
    s.change(f, &moved);
    s.definition(m, "(base, ⟦clip⟧(base))", f, FILTER, "pub rt fn ⟦clip⟧(");
    s.hover(m, "(base, ⟦clip⟧(base))", text("/// Clips, changed.\npub rt fn clip(x: F32) -> F32"));
    assert_eq!(std::fs::read_to_string(&filter).expect("the file"), FILTER, "nothing was saved");

    let count = s.wrong.len();
    assert!(s.wrong.is_empty(), "{count} expectations do not hold:\n{}", s.wrong.join("\n"));
    let done = s.request("shutdown", Value::Null);
    assert!(done.get("result").is_some_and(Value::is_null), "{done}");
    s.notify("exit", Value::Null);
}

#[test]
fn nav_edges() {
    const SOURCE: &str = r#"use limits.{N}
pub flow lp(
  x: F32 at sample,
  @param(min: 1.0, max: 9.0 * 2.0, default: if true { 2.0 } else { 3.0 }, unit: "Hz")
  g: F32 at param,
) -> F32 at sample {
  x * g
}
pub fn gain(pp: lp.Params) -> F32 { pp.g }
@latency(samples: 8)
pub flow a(x: F32 at sample) -> F32 at sample { delay~(x, 8, 0.0) }
@latency(samples: { let q = N
  q + 1 })
pub flow c(x: F32 at sample) -> F32 at sample { delay~(x, 9, 0.0) }
priv struct Hidden { a: F32, priv b: F32 }
pub struct Wrap[T: Copy] { value: T }
"#;
    const LIMITS: &str = "pub const N: U32 = 8\n";
    const ERRORS: &str = "pub struct Held { a: Nope, b: F32 }\nfn f(_: U32) { let bad = nope }\n";
    let dir = crate::test_support::Dir::bare("nav_edges");
    dir.write("pkg/onsa.toml", MANIFEST);
    dir.write("pkg/main.onsa", SOURCE);
    dir.write("pkg/limits.onsa", LIMITS);
    let main = dir.root().join("pkg/main.onsa");
    let limits = uri(&dir.root().join("pkg/limits.onsa")).replacen("file://", "file://localhost", 1);

    let mut s = Lsp::start();
    s.request("initialize", json!({"processId": null, "rootUri": null, "capabilities": {}}));
    s.notify("initialized", json!({}));
    s.notify(
        "textDocument/didOpen",
        json!({"textDocument":{"uri":limits, "languageId":"onsa", "version":1, "text":LIMITS}}),
    );
    s.open(&main, SOURCE);
    for marked in ["min: ⟦1.0⟧", "9.0 ⟦*⟧ 2.0", "default: ⟦if⟧", "if ⟦true⟧", "unit: ⟦\"Hz\"⟧", "samples: ⟦8⟧"]
    {
        s.no_hover(&main, marked);
        s.no_definition(&main, marked);
    }
    for marked in ["let ⟦q⟧ = N", "⟦q⟧ + 1"] {
        s.hover(&main, marked, text("q: U32"));
        s.definition(&main, marked, &main, SOURCE, "let ⟦q⟧ = N");
    }
    s.definition_std(&main, "let q = ⟦N⟧", &limits, LIMITS, "const ⟦N⟧:");
    s.definition(&main, "pp.⟦g⟧", &main, SOURCE, "⟦g⟧: F32 at param");
    s.hover(&main, "Hidden { ⟦a⟧:", text("a: F32  // offset 0"));
    s.hover(&main, "priv ⟦b⟧:", text("priv b: F32  // offset 4"));
    s.hover(&main, "struct ⟦Wrap⟧", text("pub struct Wrap[T: Copy]"));
    s.no_content("onsa:///std/ath.onsa");

    #[cfg(unix)]
    {
        let link = dir.root().join("linked");
        std::os::unix::fs::symlink(dir.root().join("pkg"), &link).unwrap();
        s.notify("textDocument/didClose", json!({"textDocument":{"uri":uri(&main)}}));
        let linked = link.join("main.onsa");
        s.open(&linked, SOURCE);
        s.definition(&linked, "pp.⟦g⟧", &linked, SOURCE, "⟦g⟧: F32 at param");
    }

    let errors = dir.root().join("errors.onsa");
    s.open(&errors, ERRORS);
    s.hover(&errors, "struct ⟦Held⟧", text("pub struct Held"));
    s.no_hover(&errors, "let ⟦bad⟧ = nope");
    s.no_hover(&errors, "f(⟦_⟧:");
    s.no_definition(&errors, "f(⟦_⟧:");

    dir.write("broken/onsa.toml", MANIFEST);
    dir.file("broken/other.onsa", &[0xff]);
    let broken = dir.root().join("broken/main.onsa");
    s.open(&broken, LIMITS);
    s.no_hover(&broken, "const ⟦N⟧:");
    s.no_definition(&broken, "const ⟦N⟧:");

    assert!(s.wrong.is_empty(), "{}", s.wrong.join("\n"));
    let done = s.request("shutdown", Value::Null);
    assert!(done.get("result").is_some_and(Value::is_null), "{done}");
    s.notify("exit", Value::Null);
}
