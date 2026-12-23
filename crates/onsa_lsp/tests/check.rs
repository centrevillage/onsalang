//! §15.1, §18.1 and S-1505. Check one open document, including the empty publications.
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use clap::Parser;
use lsp_types::{Diagnostic, DiagnosticSeverity, NumberOrString, Position, Range, Uri};
use onsa_lsp::{check, to_path, to_uri};
use serde_json::{Value, json};

const TOML: &str = "[package]\nname = \"p\"\nedition = \"2026\"\n";
const BAD: &str = "fn f() -> I32 { true }\n";

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("onsa_lsp_{}_{name}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir.canonicalize().unwrap())
    }

    fn uri(&self, name: &str) -> Uri {
        to_uri(&self.0.join(name))
    }

    fn expect(&self, open: &[(&str, &str)], document: &str, expected: &[(&str, &[&str])]) {
        let docs = open.iter().map(|&(name, text)| (self.uri(name), text)).collect::<Vec<_>>();
        let result = check(&docs, &self.uri(document));
        assert_eq!(result.failure, None);
        assert_eq!(result.files.len(), expected.len(), "{:?}", result.files);
        for &(name, codes) in expected {
            let ds = result.files[&self.uri(name)].as_ref().unwrap();
            assert_eq!(
                ds.iter().map(|d| d.code.clone()).collect::<Vec<_>>(),
                codes.iter().map(|c| Some(NumberOrString::String(c.to_string()))).collect::<Vec<_>>(),
                "{name}: {ds:?}"
            );
        }
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn unsaved_changes_and_new_siblings() {
    let d = Dir::new("overlay");
    fs::write(d.0.join("onsa.toml"), TOML).unwrap();
    fs::write(d.0.join("a.onsa"), "").unwrap();
    fs::write(d.0.join("b.onsa"), BAD).unwrap();
    fs::write(d.0.join("c.onsa"), BAD).unwrap();
    let open = [("a.onsa", BAD), ("b.onsa", ""), ("new.onsa", BAD)];
    let expected: &[(&str, &[&str])] = &[
        ("a.onsa", &["E0401"]),
        ("b.onsa", &[]),
        ("c.onsa", &["E0401"]),
        ("new.onsa", &["E0401"]),
        ("onsa.toml", &[]),
    ];
    d.expect(&open, "a.onsa", expected);
    d.expect(&open, "new.onsa", expected);
}

#[test]
fn manifest_stops_before_sources() {
    let d = Dir::new("manifest");
    let broken = format!("{TOML}unknown = true\n");
    let docs = [("onsa.toml", broken.as_str()), ("a.onsa", BAD)];
    for name in ["a.onsa", "onsa.toml"] {
        d.expect(&docs, name, &[("onsa.toml", &["E1102"]), ("a.onsa", &[])]);
    }
}

#[test]
fn package_boundaries_and_hidden_focus() {
    let d = Dir::new("scope");
    for name in [".hid", "tests", "target", "sub"] {
        fs::create_dir(d.0.join(name)).unwrap();
    }
    let docs = [
        ("onsa.toml", TOML),
        ("a.onsa", BAD),
        (".hid/x.onsa", ""),
        ("tests/a.onsa", ""),
        ("target/y.onsa", ""),
        ("sub/onsa.toml", TOML),
        ("sub/z.onsa", ""),
    ];
    d.expect(&docs, ".hid/x.onsa", &[(".hid/x.onsa", &["E0320"])]);
    d.expect(&docs, "tests/a.onsa", &[("tests/a.onsa", &["E0200"]), ("a.onsa", &["E0401"]), ("onsa.toml", &[])]);
    d.expect(&docs, "sub/z.onsa", &[("sub/z.onsa", &[]), ("sub/onsa.toml", &[])]);
    let open = docs.into_iter().map(|(name, text)| (d.uri(name), text)).collect::<Vec<_>>();
    let result = check(&open, &d.uri("target/y.onsa"));
    assert!(result.files.is_empty());
    assert!(result.failure.unwrap().contains("target/"));
}

#[test]
fn unreadable_source_is_a_failure() {
    let d = Dir::new("read");
    fs::write(d.0.join("b.onsa"), [0xff]).unwrap();
    let result = check(&[(d.uri("onsa.toml"), TOML)], &d.uri("onsa.toml"));
    assert!(result.files.is_empty());
    assert!(result.failure.unwrap().contains("b.onsa"));
}

#[test]
fn single_file_and_uri_spelling() {
    let d = Dir::new("日 %#?");
    let uri = d.uri("a.onsa");
    assert!(uri.as_str().ends_with("%E6%97%A5%20%25%23%3F/a.onsa"));
    let original = uri.as_str().replace("/a.onsa", "/%61.onsa").parse().unwrap();
    assert_eq!(to_path(&original).unwrap(), d.0.join("a.onsa"));
    let open = [(original.clone(), BAD), (d.uri("b.onsa"), BAD)];
    let result = check(&open, &original);
    assert_eq!(result.files.len(), 1);
    assert_eq!(result.files[&original].as_ref().unwrap().len(), 1);
    for s in ["untitled:foo", "file://remote/foo", "file:///a%2fb", "file:///a%00b", "file:///a%FF"] {
        let uri = s.parse().unwrap();
        assert_eq!(to_path(&uri), None);
        let result = check(&open, &uri);
        assert!(result.files.is_empty() && result.failure.is_none());
    }
}

#[cfg(unix)]
#[test]
fn link_keeps_editor_uri() {
    let d = Dir::new("link");
    fs::create_dir(d.0.join("pkg")).unwrap();
    fs::write(d.0.join("pkg/onsa.toml"), TOML).unwrap();
    fs::write(d.0.join("pkg/a.onsa"), "").unwrap();
    std::os::unix::fs::symlink(d.0.join("pkg/a.onsa"), d.0.join("alias.onsa")).unwrap();
    d.expect(&[("alias.onsa", BAD)], "alias.onsa", &[("pkg/onsa.toml", &[]), ("alias.onsa", &["E0401"])]);
    std::os::unix::fs::symlink(d.0.join("pkg/a.onsa"), d.0.join("pkg/other.onsa")).unwrap();
    let result = check(&[(d.uri("alias.onsa"), BAD)], &d.uri("alias.onsa"));
    assert!(result.files.is_empty());
    assert!(result.failure.unwrap().contains("other.onsa"));
}

#[cfg(unix)]
#[test]
fn manifest_link_and_new_file_through_directory_link() {
    use std::os::unix::fs::symlink;
    let d = Dir::new("manifest_link");
    fs::create_dir(d.0.join("pkg")).unwrap();
    symlink(d.0.join("pkg"), d.0.join("link")).unwrap();
    fs::write(d.0.join("config"), "").unwrap();
    symlink(d.0.join("config"), d.0.join("pkg/onsa.toml")).unwrap();

    let manifest: Uri = d.uri("link/onsa.toml").as_str().replace("onsa.toml", "%6Fnsa.toml").parse().unwrap();
    let open = [(d.uri("link/new.onsa"), BAD), (manifest.clone(), TOML)];
    for (uri, _) in &open {
        let result = check(&open, uri);
        assert_eq!(result.failure, None);
        assert_eq!(result.files[&manifest], Some(vec![]));
        assert_eq!(result.files[&d.uri("link/new.onsa")].as_ref().unwrap().len(), 1);
    }
}

#[test]
fn utf16_boundaries() {
    let mut sources = onsa_diag::SourceMap::default();
    let id = sources.add("a.onsa", "日😀\rX\r\n\t\n");
    let f = sources.file(id);
    for (offset, line, col) in
        [(0, 0, 0), (3, 0, 1), (7, 0, 3), (8, 0, 4), (9, 0, 5), (11, 1, 0), (12, 1, 1), (13, 2, 0)]
    {
        assert_eq!(f.utf16_position(offset), (line, col));
        assert_eq!(f.utf16_offset(line, col), Some(offset));
    }
    for (line, col) in [(0, 2), (1, 2), (2, 1), (3, 0), (u32::MAX, 0)] {
        assert_eq!(f.utf16_offset(line, col), None);
    }
}

fn diagnostics(text: &str) -> Vec<Diagnostic> {
    let d = Dir::new("diag");
    let uri = d.uri("a.onsa");
    let mut result = check(&[(uri.clone(), text)], &uri);
    assert_eq!(result.failure, None);
    result.files.remove(&uri).unwrap().unwrap()
}

#[test]
fn ranges_and_notes() {
    let ds = diagnostics("// 日😀\r\nfn f() -> U32 {\n  (true\n  )\n}\n");
    assert_eq!(ds[0].range, Range::new(Position::new(2, 2), Position::new(3, 3)));
    let ds = diagnostics("// 日😀\u{2028}\n");
    assert_eq!(ds[0].range, Range::new(Position::new(0, 6), Position::new(0, 7)));
    assert_eq!(ds[0].severity, Some(DiagnosticSeverity::ERROR));
    assert_eq!(ds[0].source.as_deref(), Some("onsa"));
    assert!(ds[0].data.is_none() && ds[0].code_description.is_none());
    let ds = diagnostics("pub(super) fn f() {}\n");
    assert!(ds[0].message.contains('\n'));
    let ds = diagnostics("use std.core.num.add_parts\n");
    let note = &ds[0].related_information.as_ref().unwrap()[0];
    assert_eq!(note.location.uri.as_str(), "onsa:///std/core/num.onsa");
    assert!(!note.message.is_empty());
}

// The CLI counts Unicode scalars from one. Count UTF-16 independently, using the fixture text.
fn location(path: &Path, uri: &Uri, input: &str, span: &Value) -> (Uri, Range) {
    let name = span["file"].as_str().unwrap();
    let other;
    let (text, uri) = if path == Path::new(name) {
        (input, uri.clone())
    } else {
        let (file, uri) = if name.starts_with("std/") {
            (Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(name), format!("onsa:///{name}").parse().unwrap())
        } else {
            let root = path.ancestors().skip(1).find(|p| p.join("onsa.toml").is_file()).unwrap();
            (root.join(name), to_uri(&root.join(name)))
        };
        other = fs::read_to_string(file).unwrap();
        (other.as_str(), uri)
    };
    let pos = |line: &str, col: &str| {
        let row = span[line].as_u64().unwrap() as usize - 1;
        let line = text.split('\n').nth(row).unwrap();
        let count = span[col].as_u64().unwrap() as usize - 1;
        let units: usize = line.chars().take(count).map(char::len_utf16).sum();
        Position::new(row as u32, units as u32)
    };
    (uri, Range::new(pos("line", "col"), pos("end_line", "end_col")))
}

fn cli_json(path: &Path) -> (u8, Value) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let cli = onsa_cli::Cli::parse_from(["onsa", "check", "--json", path.to_str().unwrap()]);
    let status = onsa_cli::run_command(cli.command, &mut onsa_cli::Io::new(&mut out, &mut err, &onsa_cli::Disk));
    assert!(matches!(status, 0..=2), "{path:?}: {status}: {}", String::from_utf8_lossy(&err));
    let json: Value =
        serde_json::from_slice(&out).unwrap_or_else(|e| panic!("{path:?}: {e}: {}", String::from_utf8_lossy(&err)));
    let ds = json["diagnostics"].as_array().unwrap();
    assert!(status != 2 || !ds.is_empty());

    (status, json)
}

fn compare(path: &Path) -> usize {
    let (status, json) = cli_json(path);
    let ds = json["diagnostics"].as_array().unwrap();
    let uri = to_uri(path);
    let text = fs::read_to_string(path).unwrap();
    let result = check(&[(uri.clone(), text.as_str())], &uri);
    assert_eq!(result.failure, None, "{path:?}");
    assert!(result.files.contains_key(&uri), "{path:?}");

    let mut expected = BTreeMap::new();
    for d in ds {
        let (file, range) = location(path, &uri, &text, &d["span"]);
        let mut message = d["message"].as_str().unwrap().to_string();
        let mut related = Vec::new();
        for note in d["notes"].as_array().unwrap() {
            let msg = note["message"].as_str().unwrap();
            if let Some(span) = note.get("span") {
                let (uri, range) = location(path, &uri, &text, span);
                related.push(lsp_types::DiagnosticRelatedInformation {
                    location: lsp_types::Location::new(uri, range),
                    message: msg.into(),
                });
            } else {
                message.push('\n');
                message.push_str(msg);
            }
        }
        expected.entry(file.as_str().to_owned()).or_insert_with(Vec::new).push(Diagnostic {
            range,
            message,
            code: Some(NumberOrString::String(d["code"].as_str().unwrap().into())),
            severity: Some(DiagnosticSeverity::ERROR),
            source: Some("onsa".into()),
            related_information: (!related.is_empty()).then_some(related),
            ..Default::default()
        });
    }
    // File arguments filter the CLI output. The manifest argument checks the entire package.
    for (file, actual) in result.files {
        let actual = actual.unwrap();
        if path.ends_with("onsa.toml") || file == uri || status == 2 {
            assert_eq!(actual, expected.remove(file.as_str()).unwrap_or_default(), "{path:?}: {file:?}");
        }
    }
    assert!(expected.is_empty(), "{path:?}: {expected:?}");
    ds.len()
}

#[test]
#[ignore = "heavy: compare check --json on all of tests/spec"]
fn heavy_check_matches_cli_json() {
    fn walk(dir: &Path, files: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if entry.file_type().unwrap().is_dir() {
                walk(&path, files);
            } else if path.ends_with("onsa.toml") || entry.file_name().to_str().unwrap().ends_with(".onsa") {
                files.push(path);
            }
        }
    }
    let mut paths = Vec::new();
    walk(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/spec").canonicalize().unwrap(), &mut paths);
    paths.sort();
    assert!(!paths.is_empty());
    let total = std::thread::scope(|s| {
        let workers: Vec<_> = (0..4)
            .map(|i| {
                let shard = paths.iter().skip(i).step_by(4);
                onsa_diag::stack::spawn_scoped(s, "check", move || shard.map(|p| compare(p)).sum::<usize>()).unwrap()
            })
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).sum::<usize>()
    });
    assert!(total > 0);
    eprintln!("{} files, {total} diagnostics", paths.len());
}

fn actions(uri: &Uri, text: &str, range: Range, context: Value) -> Value {
    let request = json!({"id":"x","method":"textDocument/codeAction","params":{
        "textDocument":{"uri":uri},"range":range,"context":context
    }});
    let reply = onsa_lsp::handle(request, &[(uri.clone(), (17, text.to_string()))].into());
    assert_eq!(reply["id"], "x");
    assert!(reply["result"].is_array(), "{reply}");
    reply["result"].clone()
}

fn apply(text: &str, edits: Vec<lsp_types::TextEdit>) -> String {
    let mut sources = onsa_diag::SourceMap::default();
    let id = sources.add("a.onsa", text);
    let offset = |p: Position| sources.file(id).utf16_offset(p.line, p.character).unwrap() as usize;
    let mut result = text.to_owned();
    for edit in edits.iter().rev() {
        result.replace_range(offset(edit.range.start)..offset(edit.range.end), &edit.new_text);
    }
    result
}

#[test]
fn actions_match_check() {
    onsa_diag::stack::run(|| {
        for name in [
            "e0003_else_line",
            "e0811_flow_without_tilde",
            "e0020_type_args_angle",
            "e0002_comma_or_merge_strings",
            "e0020_semicolon_next",
        ] {
            let path = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../tests/spec/fixes")
                .join(format!("{name}.onsa"))
                .canonicalize()
                .unwrap();
            let uri = to_uri(&path);
            let text = fs::read_to_string(&path).unwrap();
            let (_, json) = cli_json(&path);
            let fixes: Vec<_> =
                json["diagnostics"].as_array().unwrap().iter().flat_map(|d| d["fixes"].as_array().unwrap()).collect();
            assert!(!fixes.is_empty(), "{name}");
            let range = Range::new(Position::default(), Position::new(text.lines().count() as u32, 0));
            let actual = actions(&uri, &text, range, json!({"diagnostics":[{"message":"error","range":range}]}));
            assert_eq!(actual.as_array().unwrap().len(), fixes.len(), "{name}");
            for (action, fix) in actual.as_array().unwrap().iter().zip(fixes) {
                assert_eq!(action["kind"], "quickfix");
                assert_eq!(action["title"], fix["title"]);
                let changes = action["edit"]["documentChanges"].as_array().unwrap();
                assert_eq!(changes.len(), 1);
                assert_eq!(changes[0]["textDocument"], json!({"uri":uri,"version":17}));
                let edits = serde_json::from_value(changes[0]["edits"].clone()).unwrap();
                let expected = fix["edits"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|e| {
                        let (target, range) = location(&path, &uri, &text, &e["span"]);
                        assert_eq!(target, uri);
                        lsp_types::TextEdit::new(range, e["replace"].as_str().unwrap().into())
                    })
                    .collect();
                assert_eq!(apply(&text, edits), apply(&text, expected), "{name}");
            }
        }
    });
}

#[test]
fn actions_only_for_requested_file() {
    let dir = Dir::new("actions");
    fs::write(dir.0.join("onsa.toml"), TOML).unwrap();
    let text = "fn f() -> I32 {\n  if true { 1 }\n  else { 2 }\n}\n";
    fs::write(dir.0.join("b.onsa"), text).unwrap();
    let p = Position::new(2, 2);
    let here = Range::new(p, p);
    let context = json!({"diagnostics":[{"message":"error","range":here}]});
    let a = dir.uri("a.onsa");
    let result = actions(&a, text, here, context);
    assert_eq!(result.as_array().unwrap().len(), 1);
    assert_eq!(result[0]["edit"]["documentChanges"][0]["textDocument"]["uri"], json!(a));
}

#[test]
fn cursor_and_context() {
    let uri = to_uri(&std::env::temp_dir().join("cursor.onsa"));
    let text = "fn f() -> I32 {\n  if true { 1 }\n  else { 2 }\n}\n";
    let p = Position::new(2, 2);
    let here = Range::new(p, p);
    let mut context = json!({"diagnostics":[{"message":"error","range":here}],"only":["quickfix"]});
    assert_eq!(actions(&uri, text, here, context.clone()).as_array().unwrap().len(), 1);
    assert_eq!(actions(&uri, text, Range::default(), context.clone()), json!([]));
    assert_eq!(actions(&uri, text, here, json!({"diagnostics":[]})), json!([]));
    context["only"] = json!([""]);
    assert_eq!(actions(&uri, text, here, context.clone()).as_array().unwrap().len(), 1);
    context["only"] = json!(["refactor"]);
    assert_eq!(actions(&uri, text, here, context), json!([]));

    let text = "fn f() {\n  let xs = [\"日😀\" \"b\"]\n}\n";
    let pos = Position::new(1, 18);
    let range = Range::new(pos, pos);
    let result = actions(&uri, text, range, json!({"diagnostics":[{"message":"error","range":range}]}));
    assert_eq!(result.as_array().unwrap().len(), 2);
    let edits = serde_json::from_value(result[0]["edit"]["documentChanges"][0]["edits"].clone()).unwrap();
    assert_eq!(apply(text, edits), text.replace("\" \"", "\", \""));
}
