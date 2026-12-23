use super::*;
use std::fs;

#[test]
fn last_change_sets_deadline() {
    let (server, client) = Connection::memory();
    let mut state = State::default();
    let uri = onsa_lsp::to_uri(&std::env::temp_dir().join("a.onsa"));
    state.open.insert(uri.clone(), (1, String::new()));
    let start = Instant::now();
    let delay = Duration::from_secs(2);
    let mut deadline = None;
    for i in 0..2 {
        let change = Notification::new(
            "textDocument/didChange".into(),
            json!({
                "textDocument":{"uri":uri,"version":2+i},
                "contentChanges":[{"text":"first"},{"text":"fn f() {}"}]
            }),
        );
        let now = start + Duration::from_secs(i);
        state.sync(&server, change, now, delay, &mut deadline).unwrap();
        assert_eq!(deadline, Some(now + delay));
        assert!(client.receiver.is_empty());
    }
    assert_eq!(state.open[&uri], (3, "fn f() {}".into()));
}

#[test]
fn expired_deadline_precedes_queued_request() {
    let (server, client) = Connection::memory();
    let request = lsp_server::Request::new(1.into(), "textDocument/formatting".into(), json!({}));
    client.sender.send(request.into()).unwrap();
    let at = Instant::now() + Duration::from_secs(2);
    assert!(recv_until(&server, at, at + Duration::from_millis(1)).unwrap().is_none());
    assert!(matches!(server.receiver.try_recv(), Ok(Message::Request(_))));
}

fn messages(c: &Connection) -> Vec<Notification> {
    c.receiver
        .try_iter()
        .map(|msg| match msg {
            Message::Notification(n) => n,
            _ => panic!("{msg:?}"),
        })
        .collect()
}

#[test]
fn repeated_failure_and_internal_error() {
    let (server, client) = Connection::memory();
    let mut state = State::default();
    let uri: Uri = "file:///a.onsa".parse().unwrap();
    state.open.insert(uri.clone(), (1, String::new()));
    state.published.insert(uri.clone());
    let failed = |_: &[(Uri, &str)], _: &Uri| Check {
        files: [(uri.clone(), None), ("file:///never.onsa".parse().unwrap(), None)].into(),
        failure: Some("internal error".into()),
    };
    state.review(&server, failed).unwrap();
    let first = messages(&client);
    assert_eq!(first.len(), 1);
    assert_eq!(first[0].method, "window/showMessage");
    assert_eq!(first[0].params["message"], "internal error");
    state.review(&server, failed).unwrap();
    assert!(messages(&client).is_empty());
    let shifted = |docs: &[(Uri, &str)], doc: &Uri| Check {
        failure: Some("internal error at line 2".into()),
        ..failed(docs, doc)
    };
    state.review(&server, shifted).unwrap();
    assert!(messages(&client).is_empty());
    state.review(&server, |_, _| Check { files: [(uri.clone(), Some(vec![]))].into(), failure: None }).unwrap();
    assert_eq!(messages(&client)[0].method, "textDocument/publishDiagnostics");
    state.review(&server, shifted).unwrap();
    assert_eq!(messages(&client)[0].method, "window/showMessage");
    let open = std::mem::take(&mut state.open);
    state.review(&server, failed).unwrap();
    let cleared = messages(&client);
    assert_eq!(cleared.len(), 1);
    assert_eq!(cleared[0].params, json!({"uri":uri,"diagnostics":[]}));
    state.open = open;
    state.review(&server, failed).unwrap();
    assert_eq!(messages(&client).len(), 1);
}

#[test]
fn diagnostics_follow_path_across_open_and_close() {
    let dir = std::env::temp_dir().join(format!("onsa_日本_{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let dir = dir.canonicalize().unwrap();
    let b = dir.join("b.onsa");
    let bad = "fn f() -> I32 { true }";
    fs::write(dir.join("onsa.toml"), "[package]\nname = \"p\"\nedition = \"2026\"\n").unwrap();
    fs::write(&b, bad).unwrap();
    let server_uri = onsa_lsp::to_uri(&b);
    let uri = server_uri.as_str().replace("%E6%97%A5%E6%9C%AC", "%e6%97%a5%e6%9c%ac");
    assert_ne!(uri, server_uri.as_str());
    let (server, client) = Connection::memory();
    let mut state = State::default();
    state.open.insert(onsa_lsp::to_uri(&dir.join("a.onsa")), (1, String::new()));
    state.review(&server, onsa_lsp::check).unwrap();
    let mut editor = BTreeMap::new();
    for (method, code) in [("textDocument/didOpen", "E0302"), ("textDocument/didClose", "E0401")] {
        let doc = json!({"uri":uri,"languageId":"onsa","version":1,"text":"fn f() -> I32 { nope }"});
        let n = Notification::new(method.into(), json!({"textDocument":doc}));
        state.sync(&server, n, Instant::now(), Duration::ZERO, &mut None).unwrap();
        for n in messages(&client) {
            let file: Uri = serde_json::from_value(n.params["uri"].clone()).unwrap();
            editor.insert(onsa_lsp::to_path(&file).unwrap(), n.params["diagnostics"].clone());
        }
        assert_eq!(editor[&b][0]["code"], code, "{method}");
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn packages_hidden_and_removed() {
    let dir = std::env::temp_dir().join(format!("onsa_loop_{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let dir = dir.canonicalize().unwrap();
    let uri = |name: &str| onsa_lsp::to_uri(&dir.join(name));
    let (server, client) = Connection::memory();
    let mut state = State::default();
    for package in ["p", "q"] {
        fs::create_dir(dir.join(package)).unwrap();
        fs::write(dir.join(package).join("onsa.toml"), "[package]\nname = \"p\"\nedition = \"2026\"\n").unwrap();
    }
    for name in ["p/a.onsa", "p/b.onsa", "p/.hidden.onsa", "q/a.onsa"] {
        state.open.insert(uri(name), (1, "fn f() -> I32 { true }".into()));
    }
    fs::write(dir.join("q/old.onsa"), "fn g() -> I32 { true }").unwrap();
    let mut review = || {
        let mut calls = 0;
        state
            .review(&server, |open, doc| {
                calls += 1;
                onsa_lsp::check(open, doc)
            })
            .unwrap();
        assert_eq!(calls, 3);
        let mut counts = std::collections::BTreeMap::new();
        for n in messages(&client) {
            assert_eq!(n.method, "textDocument/publishDiagnostics", "{n:?}");
            let file: Uri = serde_json::from_value(n.params["uri"].clone()).unwrap();
            assert!(counts.insert(file, n.params["diagnostics"].as_array().unwrap().len()).is_none());
        }
        counts
    };
    let first = review();
    assert_eq!(first.len(), 7);
    for name in ["p/a.onsa", "p/b.onsa", "p/.hidden.onsa", "q/a.onsa", "q/old.onsa"] {
        assert!(first[&uri(name)] > 0);
    }
    fs::rename(dir.join("q/old.onsa"), dir.join("q/new.onsa")).unwrap();
    let renamed = review();
    assert_eq!(renamed[&uri("q/old.onsa")], 0);
    assert_eq!(renamed[&uri("q/new.onsa")], 1);
    fs::remove_file(dir.join("q/new.onsa")).unwrap();
    let removed = review();
    assert_eq!(removed[&uri("q/new.onsa")], 0);
    assert!(!removed.contains_key(&uri("q/old.onsa")));
    fs::remove_dir_all(dir).unwrap();
}
