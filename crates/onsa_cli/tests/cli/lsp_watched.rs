//! `workspace/didChangeWatchedFiles` and the second spelling of the std documents in `onsa lsp`
//! (LSP 3.17, 3.18 `workspace/textDocumentContent`; spec §15.1, §18.1, §18.2; S-1505 4 and its two
//! notes of 2026-12-24).
//!
//! - The text of a std document is also given for `onsa:/std/...` (VS Code drops the `//` of an
//!   empty authority). The server still answers `onsa:///std/...`.
//! - The notification of watched files checks the packages of the open documents again at once, one
//!   time for one notification, and publishes what a save would publish with the disk as it is. The
//!   delay asked for here is longer than the test, so nothing that comes waited for it.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::test_support::{
    Dir,
    lsp::{Client, Server, path_of, uri},
};

/// The waiting time before the check after a change: longer than a conversation may take.
const DELAY_MS: u64 = 60_000;
/// The whole conversation.
const LIMIT: Duration = Duration::from_secs(10);
/// The wait for more than one round of publications after the last file of the round has come.
const REST: Duration = Duration::from_millis(15);
/// The wait that shows that nothing comes.
const SILENCE: Duration = Duration::from_millis(60);

/// The kinds of a `FileEvent`.
const CREATED: u8 = 1;
const CHANGED: u8 = 2;
const DELETED: u8 = 3;

/// The files and the codes of the diagnostics each of them is sent.
type Files<'a> = &'a [(&'a Path, &'a [&'a str])];

/// One server and what it has sent.
struct Lsp {
    server: Server,
    /// Every `publishDiagnostics` in order: the file and its diagnostics.
    published: Vec<(PathBuf, Vec<Value>)>,
    /// The methods of the requests the server made.
    asked: Vec<String>,
    version: i64,
}

impl Client for Lsp {
    fn server(&mut self) -> &mut Server {
        &mut self.server
    }

    fn received(&mut self, _: Instant, m: &Value) {
        match m["method"].as_str() {
            Some("textDocument/publishDiagnostics") => {
                let file = path_of(m["params"]["uri"].as_str().unwrap_or_else(|| panic!("no uri: {m}")));
                let diags = m["params"]["diagnostics"].as_array().unwrap_or_else(|| panic!("no array: {m}"));
                self.published.push((PathBuf::from(file.expect("file URI")), diags.clone()));
            }
            Some(method) if m.get("id").is_some() => self.asked.push(method.to_string()),
            _ => {}
        }
    }
}

impl Lsp {
    /// A server that was initialized with the capabilities given.
    fn start(capabilities: Value) -> Lsp {
        let mut s = Lsp { server: Server::start(LIMIT), published: Vec::new(), asked: Vec::new(), version: 0 };
        let params = json!({
            "processId": null,
            "rootUri": null,
            "initializationOptions": { "diagnosticsDelayMs": DELAY_MS },
            "capabilities": capabilities,
        });
        let reply = s.request("initialize", params);
        assert!(reply.get("error").is_none(), "{reply}");
        s.notify("initialized", json!({}));
        s
    }

    fn mark(&self) -> usize {
        self.published.len()
    }

    /// The diagnostics each file was sent last.
    fn shown(&self) -> BTreeMap<PathBuf, Vec<Value>> {
        self.published.iter().cloned().collect()
    }

    /// The publications after `mark`: the file and the codes, sorted by the file.
    fn since(&self, mark: usize) -> Vec<(PathBuf, Vec<String>)> {
        let codes = |d: &[Value]| d.iter().map(|d| d["code"].as_str().unwrap_or("?").to_string()).collect();
        let mut got: Vec<_> = self.published[mark..].iter().map(|(p, d)| (p.clone(), codes(d))).collect();
        got.sort();
        got
    }

    /// Reads until the last publication after `mark` of each file has these codes, then the rest of
    /// the round. For what opening, saving and closing send, which other tests fix.
    fn settle(&mut self, what: &str, mark: usize, files: Files) {
        loop {
            let got = self.since(mark);
            let done = files.iter().all(|(path, codes)| {
                let last = self.published[mark..].iter().rev().find(|(p, _)| p == path);
                last.is_some_and(|(_, d)| d.iter().map(|d| d["code"].as_str().unwrap_or("?")).eq(codes.iter().copied()))
            });
            if done {
                break;
            }
            let until = self.server.deadline;
            assert!(self.take_one(until), "{what}: want {files:?}, got {got:?}");
        }
        self.read_for(REST);
    }

    /// One notification of watched files.
    fn watched(&mut self, changes: &[(&Path, u8)]) {
        let changes: Vec<Value> = changes.iter().map(|(p, kind)| json!({ "uri": uri(p), "type": kind })).collect();
        self.notify("workspace/didChangeWatchedFiles", json!({ "changes": changes }));
    }

    /// One notification, and the one round of publications it leads to: each of the files once, with
    /// these codes, and no other file.
    fn round(&mut self, what: &str, changes: &[(&Path, u8)], files: Files) {
        let mark = self.mark();
        self.watched(changes);
        while !files.iter().all(|(path, _)| self.published[mark..].iter().any(|(p, _)| p == path)) {
            let until = self.server.deadline;
            assert!(self.take_one(until), "{what}: want {files:?}, got {:?}", self.since(mark));
        }
        self.read_for(REST);
        let mut want: Vec<(PathBuf, Vec<String>)> =
            files.iter().map(|(p, c)| (p.to_path_buf(), c.iter().map(|c| c.to_string()).collect())).collect();
        want.sort();
        assert_eq!(self.since(mark), want, "{what}: one publication for each file of the open packages");
    }

    fn open(&mut self, path: &Path, text: &str) {
        self.version += 1;
        self.opened(path, self.version, text);
    }

    /// A change that is not saved (the whole text).
    fn change(&mut self, path: &Path, text: &str) {
        self.version += 1;
        self.changed(uri(path), self.version, text);
    }

    fn end(&mut self) {
        let done = self.shutdown();
        assert!(done.get("result").is_some_and(Value::is_null), "{done}");
    }
}

const STD: [(&str, &str); 3] = [
    ("math", include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/math.onsa"))),
    ("core", include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/core.onsa"))),
    ("dsp", include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/dsp.onsa"))),
];

#[test]
fn the_text_of_std_under_both_spellings() {
    let dir = Dir::bare("lsp_std_spelling");
    let source = "use std.math.sin\n\npub fn f(x: F32) -> F32 {\n  sin(x)\n}\n";
    dir.write("one.onsa", source);
    let one = dir.root().canonicalize().unwrap().join("one.onsa");
    let mut s = Lsp::start(json!({ "workspace": { "textDocumentContent": { "dynamicRegistration": false } } }));

    for (module, text) in STD {
        for spelled in [format!("onsa:/std/{module}.onsa"), format!("onsa:///std/{module}.onsa")] {
            let reply = s.request("workspace/textDocumentContent", json!({ "uri": spelled }));
            assert_eq!(reply["result"], json!({ "text": text }), "{spelled}: {reply}");
        }
    }
    // Every other spelling, and a path std does not have, stay errors.
    for spelled in [
        "onsa:/std/nothing.onsa",
        "onsa:///std/nothing.onsa",
        "onsa://x/std/math.onsa",
        "onsa://std/math.onsa",
        "onsa:std/math.onsa",
        "onsa:////std/math.onsa",
        "file:///std/math.onsa",
    ] {
        let reply = s.request("workspace/textDocumentContent", json!({ "uri": spelled }));
        assert_eq!(reply["error"]["code"], -32602, "{spelled}: {reply}");
    }
    // What the server answers with is spelled as before.
    s.open(&one, source);
    let at = json!({ "textDocument": { "uri": uri(&one) }, "position": { "line": 3, "character": 3 } });
    let reply = s.request("textDocument/definition", at);
    assert_eq!(reply["result"]["uri"], "onsa:///std/math.onsa", "{reply}");
    s.end();
}

fn manifest(name: &str) -> String {
    format!("[package]\nname = \"{name}\"\nedition = \"2026\"\n")
}

/// `manifest` with a key that the table does not have (E1102).
fn broken(name: &str) -> String {
    format!("{}foo = 1\n", manifest(name))
}

const MAIN: &str = "use util.helper\n\npub fn f() -> I32 {\n  helper()\n}\n";
const MAIN_WRONG: &str = "use util.helper\n\npub fn f() -> I32 {\n  helper() + nope\n}\n";
const UTIL: &str = "pub fn helper() -> I32 {\n  1\n}\n";
const UTIL_WRONG: &str = "pub fn helper() -> I32 {\n  nope\n}\n";

#[test]
fn watched_files_are_checked_again_at_once() {
    let dir = Dir::bare("lsp_watched");
    dir.write("p/onsa.toml", &manifest("p"));
    dir.write("p/main.onsa", MAIN);
    dir.write("p/util.onsa", UTIL);
    dir.write("q/onsa.toml", &manifest("q"));
    dir.write("q/main.onsa", UTIL);
    dir.write("q/other.onsa", UTIL);
    dir.write("lone/lone.onsa", UTIL_WRONG);
    let top = dir.root().canonicalize().unwrap();
    let [p_toml, p_main, p_util, p_extra] =
        ["onsa.toml", "main.onsa", "util.onsa", "extra.onsa"].map(|n| top.join("p").join(n));
    let [q_toml, q_main, q_other] = ["onsa.toml", "main.onsa", "other.onsa"].map(|n| top.join("q").join(n));
    let [lone_toml, lone] = ["onsa.toml", "lone.onsa"].map(|n| top.join("lone").join(n));
    let (notes, nowhere) = (top.join("notes.txt"), top.join("nowhere/gone.bin"));
    let (p_toml, p_main, p_util, p_extra) = (p_toml.as_path(), p_main.as_path(), p_util.as_path(), p_extra.as_path());
    let (q_toml, q_main, q_other) = (q_toml.as_path(), q_main.as_path(), q_other.as_path());
    let (lone_toml, lone) = (lone_toml.as_path(), lone.as_path());

    // The client says it can register watchers; the server does not ask it to.
    let mut s = Lsp::start(json!({ "workspace": {
        "didChangeWatchedFiles": { "dynamicRegistration": true, "relativePatternSupport": true } } }));

    // No document is open: nothing to check.
    s.watched(&[(p_toml, CHANGED), (p_main, CREATED)]);
    s.read_for(SILENCE);
    assert_eq!(s.since(0), [], "no document is open");

    let p_clean: Files = &[(p_toml, &[]), (p_main, &[]), (p_util, &[])];
    let clean: Files = &[(p_toml, &[]), (p_main, &[]), (p_util, &[]), (q_toml, &[]), (q_main, &[]), (q_other, &[])];
    let mark = s.mark();
    s.open(p_main, MAIN);
    s.settle("open p", mark, p_clean);
    let mark = s.mark();
    s.open(q_main, UTIL);
    s.settle("open q", mark, clean);

    // `onsa.toml` rewritten outside the editor: its diagnostics alone, with no save and no wait. The
    // other open package is checked too, though no change names it.
    dir.write("p/onsa.toml", &broken("p"));
    dir.write("q/other.onsa", UTIL_WRONG);
    let wrong: Files =
        &[(p_toml, &["E1102"]), (p_main, &[]), (p_util, &[]), (q_toml, &[]), (q_main, &[]), (q_other, &["E0302"])];
    s.round("a broken onsa.toml", &[(p_toml, CHANGED)], wrong);
    // A save with the disk as it is sends the same diagnostics, to the ranges and the messages.
    let told = s.shown();
    let mark = s.mark();
    s.saved(p_main);
    s.settle("save", mark, wrong);
    assert_eq!(s.shown(), told, "the notification sends what a save sends");

    dir.write("p/onsa.toml", &manifest("p"));
    dir.write("q/other.onsa", UTIL);
    s.round("onsa.toml mended", &[(p_toml, CHANGED)], clean);

    // Many changes in one notification: one check. A new file is found.
    dir.write("p/extra.onsa", "pub fn g() -> I32 {\n  nope\n}\n");
    let many =
        [(p_extra, CREATED), (p_util, CHANGED), (p_toml, CHANGED), (notes.as_path(), CHANGED), (p_extra, CHANGED)];
    let mut with_extra = clean.to_vec();
    with_extra.push((p_extra, &["E0302"]));
    s.round("five changes", &many, &with_extra);
    // A removed file.
    std::fs::remove_file(p_extra).unwrap();
    with_extra.pop();
    with_extra.push((p_extra, &[]));
    s.round("a removed file", &[(p_extra, DELETED)], &with_extra);

    // Neither the kind nor the name of a change matters.
    dir.write("p/util.onsa", UTIL_WRONG);
    let mut util_wrong = clean.to_vec();
    util_wrong[2] = (p_util, &["E0302"]);
    s.round("another name, created", &[(notes.as_path(), CREATED)], &util_wrong);
    dir.write("p/util.onsa", UTIL);
    s.round("another name, deleted", &[(nowhere.as_path(), DELETED)], clean);

    // The synced text of an open document wins over the disk, either way round.
    s.change(p_main, MAIN_WRONG);
    let mut main_wrong = clean.to_vec();
    main_wrong[1] = (p_main, &["E0302"]);
    s.round("wrong in the editor only", &[(p_main, CHANGED)], &main_wrong);
    s.change(p_main, MAIN);
    dir.write("p/main.onsa", MAIN_WRONG);
    s.round("wrong on the disk only", &[(p_main, CHANGED)], clean);
    dir.write("p/main.onsa", MAIN);

    // An open `onsa.toml` wins over the disk the same way.
    let mark = s.mark();
    s.open(p_toml, &manifest("p"));
    s.settle("open onsa.toml", mark, clean);
    dir.write("p/onsa.toml", &broken("p"));
    s.round("onsa.toml broken on the disk only", &[(p_toml, CHANGED)], clean);
    dir.write("p/onsa.toml", &manifest("p"));
    s.change(p_toml, &broken("p"));
    let mut toml_wrong = clean.to_vec();
    toml_wrong[0] = (p_toml, &["E1102"]);
    s.round("onsa.toml broken in the editor only", &[(p_toml, CHANGED)], &toml_wrong);
    s.change(p_toml, &manifest("p"));
    s.round("onsa.toml mended in the editor", &[(p_toml, CHANGED)], clean);
    let mark = s.mark();
    s.close(p_toml);
    s.settle("close onsa.toml", mark, clean);

    // An `onsa.toml` created above a file that had none.
    let mark = s.mark();
    s.open(lone, UTIL_WRONG);
    let mut opened = clean.to_vec();
    opened.push((lone, &["E0302"]));
    s.settle("open a file with no manifest", mark, &opened);
    dir.write("lone/onsa.toml", &broken("lone"));
    let mut created = clean.to_vec();
    created.extend_from_slice(&[(lone_toml, &["E1102"]), (lone, &[])]);
    s.round("a new onsa.toml", &[(lone_toml, CREATED)], &created);

    // Everything closed: nothing is sent.
    for path in [lone, p_main, q_main] {
        s.close(path);
    }
    // What the closing sends comes before the answer to a later request.
    s.request("workspace/textDocumentContent", json!({ "uri": "onsa:///std/math.onsa" }));
    s.read_for(REST);
    let mark = s.mark();
    s.watched(&[(p_toml, CHANGED)]);
    s.read_for(SILENCE);
    assert_eq!(s.since(mark), [], "every document is closed");
    assert!(!s.asked.iter().any(|m| m == "client/registerCapability"), "{:?}", s.asked);
    s.end();
}
