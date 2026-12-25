//! M7-01 U1b (S-1504): the requests of the compiler for a browser, through `onsa_web::answer`.
//! The table `web/web_cases.json` is run here and by `web/web.mjs` through `onsa_web.js` and the built
//! `.wasm`. Exit codes (spec §18.2), diagnostics (§18.1: the code, the place and the number, never
//! the message), the tree of files (§15.1) and the artifacts (§14.4, §18.2).

use std::panic::{AssertUnwindSafe, catch_unwind};

use onsa_tests::c;
use onsa_web::{Answer, answer};
use serde_json::{Map, Value, json};

const TABLE: &str = include_str!("web/web_cases.json");

fn table() -> Value {
    serde_json::from_str(TABLE).unwrap()
}

/// `"@name"` stands for the tree of that name.
fn expand(v: &Value, trees: &Value) -> Value {
    let mut request = v.clone();
    if let Some(name) = v["files"].as_str().and_then(|s| s.strip_prefix('@')) {
        request["files"] = trees.get(name).unwrap_or_else(|| panic!("no tree {name}")).clone();
    }
    request
}

/// The request of a case as text.
fn text(case: &Value, trees: &Value) -> String {
    match case.get("raw") {
        Some(raw) => raw.as_str().unwrap().to_string(),
        None => expand(&case["request"], trees).to_string(),
    }
}

fn object(a: &Answer) -> Map<String, Value> {
    match serde_json::from_str(&a.json) {
        Ok(Value::Object(o)) => o,
        other => panic!("the answer is not a JSON object: {other:?}: {}", a.json),
    }
}

// S-1505: compare whole lists, but only the specified fields (wording can change).
fn messages(want: &Value, got: &Value) -> bool {
    match (want, got) {
        (Value::Array(a), Value::Array(b)) => a.len() == b.len() && a.iter().zip(b).all(|(w, g)| messages(w, g)),
        (Value::Object(a), Value::Object(b)) => a.iter().all(|(k, w)| b.get(k).is_some_and(|g| messages(w, g))),
        _ => want == got,
    }
}

/// What differs between the answer and the case.
fn differences(case: &Value, a: &Answer) -> Vec<String> {
    let got = object(a);
    let mut out = vec![];
    let mut expect = |ok: bool, what: &str| {
        if !ok {
            out.push(what.to_string());
        }
    };
    expect(got.get("exit") == Some(&case["exit"]), "exit");
    if let Some(want) = case.get("messages") {
        expect(got.get("messages").is_some_and(|g| messages(want, g)), "messages");
    }

    // §18.1: `[code, file, line, col]`; `null` is a place the text does not fix.
    match case.get("diagnostics") {
        None => expect(!got.contains_key("diagnostics"), "diagnostics where none belong"),
        Some(want) => {
            let want = want.as_array().unwrap();
            let found = got.get("diagnostics").and_then(Value::as_array).cloned().unwrap_or_default();
            expect(got.get("diagnostics").is_some_and(Value::is_array), "no diagnostics");
            expect(found.len() == want.len(), "the number of diagnostics");
            for (w, d) in want.iter().zip(&found) {
                expect(d["code"] == w[0], "code");
                expect(d["span"]["file"] == w[1], "file");
                expect(w[2].is_null() || d["span"]["line"] == w[2], "line");
                expect(w[3].is_null() || d["span"]["col"] == w[3], "col");
                expect(d["span"]["end_line"].is_u64() && d["span"]["end_col"].is_u64(), "end of the span");
                expect(d["message"].is_string() && d["fixes"].is_array() && d["notes"].is_array(), "fields of §18.1");
            }
        }
    }

    let said = |key: &str| got.get(key).and_then(Value::as_str).is_some_and(|s| !s.is_empty());
    if case["error"] == true {
        expect(said("error"), "no error");
    } else {
        expect(!got.contains_key("error"), "error where none belongs");
    }
    match case.get("note").and_then(Value::as_bool) {
        Some(true) => expect(said("note"), "no note"),
        Some(false) => expect(!got.contains_key("note"), "note where none belongs"),
        None => {}
    }

    let answered = got.get("text").and_then(Value::as_str);
    if case["version"] == true {
        // §18.2, §15.3: the two lines of `onsa --version`.
        let v = env!("CARGO_PKG_VERSION");
        expect(answered.map(str::trim_end) == Some(format!("onsa {v}\nstd {v}").as_str()), "version");
    } else if let Some(want) = case.get("text") {
        let t = answered.unwrap_or_default();
        expect(answered.is_some(), "no text");
        if let Some(equals) = want["equals"].as_str() {
            expect(t == equals, "text");
        }
        if let Some(starts) = want["starts"].as_str() {
            expect(t.starts_with(starts), "the start of text");
        }
        for has in want["has"].as_array().into_iter().flatten() {
            expect(t.contains(has.as_str().unwrap()), &format!("text has no {has}"));
        }
    } else {
        expect(answered.is_none(), "text where none belongs");
    }

    match case.get("interface") {
        None => expect(!got.contains_key("interface"), "interface where none belongs"),
        Some(want) => {
            expect(got.get("interface").is_some_and(Value::is_object), "interface is not an object");
            // Check the original text: parsing and printing a JSON number can round an F64.
            let i = &a.json;
            for has in want["has"].as_array().unwrap() {
                expect(i.contains(has.as_str().unwrap()), &format!("interface has no {has}"));
            }
            for lacks in want["lacks"].as_array().unwrap() {
                expect(!i.contains(lacks.as_str().unwrap()), &format!("interface has {lacks}"));
            }
        }
    }

    // The values of `files` are numbers of `blobs`, one blob for each file.
    let files = got.get("files").and_then(Value::as_object);
    let mut numbers: Vec<u64> = files.into_iter().flatten().filter_map(|(_, n)| n.as_u64()).collect();
    numbers.sort_unstable();
    numbers.dedup();
    let count = files.map_or(0, Map::len);
    expect(numbers.len() == count && a.blobs.len() == count, "files and blobs");
    expect(numbers.iter().all(|&n| (n as usize) < a.blobs.len()), "a blob out of range");
    let mut names: Vec<&str> = files.into_iter().flatten().map(|(k, _)| k.as_str()).collect();
    names.sort_unstable();
    if let Some(want) = case.get("files") {
        let want: Vec<&str> = want.as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect();
        expect(got.get("files").is_some_and(Value::is_object) && names == want, "the names of the files");
        expect(a.blobs.iter().all(|b| !b.is_empty()), "an empty file");
    } else if case["wasm"] == true {
        expect(names.len() == 1 && names[0].ends_with(".wasm"), "one .wasm");
        expect(a.blobs.first().is_some_and(|b| b.starts_with(b"\0asm")), "not a .wasm");
    } else {
        expect(!got.contains_key("files"), "files where none belong");
    }
    out
}

#[test]
fn the_requests_of_the_table() {
    onsa_diag::stack::run(|| {
        let table = table();
        let mut wrong = vec![];
        for case in table["cases"].as_array().unwrap() {
            let request = text(case, &table["trees"]);
            let got = catch_unwind(AssertUnwindSafe(|| answer(&request)));
            let a = match got {
                Ok(a) => a,
                // `bug` is there to make the compiler fall; outside `.wasm` the 101 may be the caller's.
                Err(_) if case["request"]["cmd"] == "bug" => continue,
                Err(_) => {
                    wrong.push(format!("{}: panicked", case["name"]));
                    continue;
                }
            };
            let d = differences(case, &a);
            if !d.is_empty() {
                wrong.push(format!("{}: {}: {}", case["name"], d.join(", "), a.json));
            }
        }
        assert!(wrong.is_empty(), "{} cases:\n{}", wrong.len(), wrong.join("\n"));
    });
}

/// S-1504 (g1): an answer depends on the request alone.
#[test]
fn an_answer_depends_on_its_request_alone() {
    onsa_diag::stack::run(|| {
        let trees = &table()["trees"];
        let ask = |request: Value| {
            let a = answer(&expand(&request, trees).to_string());
            (object(&a), a.blobs)
        };
        let good = json!({"cmd": "build", "files": "@exported", "target": "web"});
        let first = ask(good.clone());
        assert_eq!(first.0["exit"], 0, "{:?}", first.0);
        ask(json!({"cmd": "check", "files": "@err"}));
        ask(json!({"cmd": "check", "files": "@bad_key"}));
        ask(json!({"cmd": "nope", "files": "@err"}));
        assert_eq!(ask(good), first);
    });
}

/// The artifacts are those of `onsa build` of the same tree on disk, to the byte.
#[test]
fn the_artifacts_are_those_of_the_build_on_disk() {
    onsa_diag::stack::run(|| {
        let trees = &table()["trees"];
        let dir = c::scratch_dir("onsa_test", "web");
        for (file, text) in trees["exported"].as_object().unwrap() {
            let path = dir.join(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text.as_str().unwrap()).unwrap();
        }
        for target in ["web", "c"] {
            let out = dir.join("out").join(target);
            let opts =
                onsa_driver::BuildOptions { target: target.into(), out: Some(out.clone()), ..Default::default() };
            assert!(onsa_driver::build(Some(&dir), &opts).is_ok(), "{target}: the build on disk");
            let a = answer(&json!({"cmd": "build", "files": trees["exported"], "target": target}).to_string());
            let got = object(&a);
            let files = got["files"].as_object().unwrap_or_else(|| panic!("{target}: {}", a.json));
            assert!(!files.is_empty(), "{target}: {}", a.json);
            for (name, n) in files {
                let disk = std::fs::read(out.join(name)).unwrap_or_else(|e| panic!("{target}/{name}: {e}"));
                assert!(a.blobs[n.as_u64().unwrap() as usize] == disk, "{target}/{name} differs");
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
    });
}

// R-667's `both2` with a smaller line: of the two copies of `old` one is left (M11-02 U1), the copy kept
// from the state at `prev~(^line)`, line 21, columns 13 to 25.
const BOTH2: &str = r#"const N: U32 = 512

struct Line: Default {
  buf: [F32; N],
  w: U32,
}

rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % N
  n
}

rt fn fade(a: Line, b: Line, d: U32) -> F32 {
  0.5 * (a.buf[(a.w + N - d) % N] + b.buf[(b.w + N - d) % N])
}

@export
pub flow both2(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = push(old, x)
  fade(line, old, 100)
}
"#;

const MANIFEST: &str = "[package]\nname = \"r667\"\nedition = \"2026\"\n[export]\nprefix = \"f_\"\n[targets.web]\nkind = \"wasm-worklet\"\nplatform = \"web\"\n";

// A named tuple taken apart: its elements are kept apart, with no copy. A probe of `t` reads it whole.
const TUPLE: &str = r#"@export
pub flow f(x: F32 at sample) -> F32 at sample {
  let a: [F32; 512] = [x; 512]
  let t = (a, x)
  let (c, d) = t
  c[1] + d
}
"#;

fn audition_both2(probes: bool) -> Map<String, Value> {
    audition_of(BOTH2, "both2", probes)
}

fn audition_of(source: &str, flow: &str, probes: bool) -> Map<String, Value> {
    let files = json!({"m.onsa": source, "onsa.toml": MANIFEST});
    let a = answer(&json!({"cmd": "audition", "files": files, "flow": flow, "probes": probes}).to_string());
    let got = object(&a);
    assert_eq!(got["exit"], 0, "{}", a.json);
    got
}

/// S-1539 (2): `copies` gives the place (§18.1), the size on wasm32 (`[F32; 512]` and a `U32`: 512 * 4 + 4
/// bytes) and the stage (the clock text of `probes`) of the copy, and `note` the line `build` gives it.
#[test]
fn audition_answers_the_copies_left() {
    onsa_diag::stack::run(|| {
        let got = audition_both2(false);
        let want = json!([{
            "span": {"file": "m.onsa", "line": 21, "col": 13, "end_line": 21, "end_col": 25},
            "bytes": 2052,
            "stage": "sample",
        }]);
        assert_eq!(got["copies"], want, "{got:?}");
        let files = json!({"m.onsa": BOTH2, "onsa.toml": MANIFEST});
        let built = object(&answer(&json!({"cmd": "build", "files": files, "target": "web"}).to_string()));
        let lines: Vec<&str> = built["note"].as_str().unwrap_or_default().lines().collect();
        let note = got["note"].as_str().unwrap();
        assert!(lines.contains(&note), "{note:?} is not a line of the note of build: {lines:?}");
    });
}

/// S-1539 (3): the copies audition adds to keep the signals are not in `copies`, and keeping them
/// changes no copy the writer's code leaves, nor adds one where `build` has none (`TUPLE`).
#[test]
fn probes_add_no_copies() {
    onsa_diag::stack::run(|| {
        let (plain, probed) = (audition_both2(false), audition_both2(true));
        assert!(probed["probes"].is_array(), "{probed:?}");
        assert!(plain["copies"].as_array().is_some_and(|c| !c.is_empty()), "{plain:?}");
        assert_eq!(plain["copies"], probed["copies"]);
        assert_eq!(plain["note"], probed["note"]);
        for probes in [false, true] {
            let got = audition_of(TUPLE, "f", probes);
            assert!(got.get("copies").is_none() && got.get("note").is_none(), "probes {probes}: {got:?}");
        }
    });
}

// Large aggregate signals (`[F32; 48000]`, a struct that holds one, the same in a part) beside small ones.
const LARGE: &str = r#"struct Zline {
  buf: [F32; 48000],
  w: U32,
}

flow zchild(v: F32 at sample) -> F32 at sample {
  let zz_inner: [F32; 48000] = [v; 48000]
  let zz_held = prev~(zz_inner)
  zz_held[3]
}

@export
pub flow big(x: F32 at sample) -> F32 at sample {
  let zz_fill: [F32; 48000] = [x; 48000]
  let zz_buf = prev~(zz_fill)
  let zz_line = Zline { buf: zz_fill, w: 7 }
  let zz_small = [x, x * 2.0, x * 3.0, x * 4.0]
  let c = zchild~(x)
  let y = zz_buf[5] + x + c + zz_line.buf[1] + zz_small[3]
  y
}
"#;

/// The JSON of the custom section `onsa` of a `.wasm` (§14.4).
fn section(wasm: &[u8]) -> Value {
    let leb = |at: &mut usize| {
        let (mut n, mut shift) = (0, 0);
        loop {
            let byte = wasm[*at];
            *at += 1;
            n |= usize::from(byte & 127) << shift;
            shift += 7;
            if byte < 128 {
                return n;
            }
        }
    };
    let mut at = 8;
    while at < wasm.len() {
        let id = wasm[at];
        at += 1;
        let len = leb(&mut at);
        let end = at + len;
        if id == 0 {
            let mut name = at;
            let len = leb(&mut name);
            if &wasm[name..name + len] == b"onsa" {
                return serde_json::from_slice(&wasm[name + len..end]).unwrap();
            }
        }
        at = end;
    }
    panic!("no custom section `onsa`");
}

/// S-1540: `probes` keeps no large aggregate signal. The table gives it the `reason` "large" and neither a
/// field nor a mark, and the memory of the state (fast and bulk, §14.4) grows by the small signals only.
#[test]
fn probes_keep_no_large_signal() {
    onsa_diag::stack::run(|| {
        let ask = |probes: bool| {
            let files = json!({"m.onsa": LARGE, "onsa.toml": MANIFEST});
            let a = answer(&json!({"cmd": "audition", "files": files, "flow": "big", "probes": probes}).to_string());
            let got = object(&a);
            assert_eq!(got["exit"], 0, "{}", a.json);
            let blob = got["files"].as_object().unwrap().values().next().unwrap().as_u64().unwrap();
            let table = section(&a.blobs[blob as usize]);
            let flow = &table["flows"][0];
            let memory = flow["size"].as_u64().unwrap() + flow["bulk_size"].as_u64().unwrap();
            (got, memory)
        };
        let (_, plain) = ask(false);
        let (got, probed) = ask(true);
        // The delayed arrays are 192000 bytes each: one more of them would not stay below this.
        assert!(plain >= 2 * 192_000, "the delays are in the state: {plain}");
        assert!(probed.saturating_sub(plain) < 4096, "no large signal is kept: {plain} then {probed}");

        let parts = got["probes"][0]["parts"].as_array().unwrap();
        let part = parts.iter().find(|p| p["name"] == "c").unwrap_or_else(|| panic!("no part c: {parts:?}"));
        let child = part["body"].as_u64().unwrap() as usize;
        let signal = |body: usize, name: &str| {
            let signals = got["probes"][body]["signals"].as_array().unwrap();
            let found = signals.iter().find(|s| s["names"] == json!([name]));
            found.unwrap_or_else(|| panic!("no signal {name}: {signals:?}")).clone()
        };
        for (body, name) in [(0, "zz_fill"), (0, "zz_buf"), (0, "zz_line"), (child, "zz_inner"), (child, "zz_held")] {
            let s = signal(body, name);
            assert_eq!(s["reason"], "large", "{name}: {s}");
            for key in ["offset", "mark", "shape"] {
                assert!(s.get(key).is_none(), "{name} has no {key}: {s}");
            }
        }
        for (body, name) in [(0, "x"), (0, "y"), (0, "zz_small"), (child, "v")] {
            let s = signal(body, name);
            assert!(s.get("reason").is_none(), "{name}: {s}");
            assert!(s["offset"].is_u64() && s["mark"].is_u64() && s["shape"].is_array(), "{name}: {s}");
        }
    });
}
