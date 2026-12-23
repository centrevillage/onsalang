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
