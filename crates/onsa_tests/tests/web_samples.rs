//! S-1504: copies of the answers seen by the IDE. Rewrite with
//! UPDATE_GOLDEN=1 cargo test -p onsa_tests --test web_samples.

use std::collections::BTreeSet;
use std::fs;

use onsa_tests::{case::repo_root, golden::Update};
use serde_json::Value;

#[test]
fn web_samples() {
    onsa_diag::stack::run(|| {
        let dir = repo_root().join("crates/onsa_web/samples");
        let update = Update::from_env().writes();
        let mut differences = Vec::new();
        let mut changes = Vec::new();
        let samples = [("basic", 6), ("check", 5), ("interface", 2), ("build", 3), ("audition", 7), ("lsp", 13)];
        let samples = samples.map(|(name, count)| (format!("{name}.json"), count));
        let files: BTreeSet<_> = fs::read_dir(&dir)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "json"))
            .collect();
        assert_eq!(files, samples.iter().map(|(file, _)| dir.join(file)).collect());
        for (file, count) in samples {
            let path = dir.join(&file);
            let old = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{file}: {e}"));
            let mut pairs: Vec<Value> = serde_json::from_str(&old).unwrap_or_else(|e| panic!("{file}: {e}"));
            assert_eq!(pairs.len(), count, "{file}");
            let mut plans = Vec::new();
            for (i, pair) in pairs.iter_mut().enumerate() {
                let at = format!("{file}[{i}]");
                assert!(pair["request"]["cmd"].is_string() && pair["answer"].is_object(), "{at}: invalid pair");
                if let Err(diff) = check_pair(pair, &mut plans, &at, update) {
                    differences.push(diff);
                }
            }
            let new = serde_json::to_string_pretty(&pairs).unwrap() + "\n";
            if old != new {
                if update {
                    changes.push((path, new));
                } else {
                    differences.push(format!("{file}: expected pretty JSON with sorted keys and a final LF"));
                }
            }
        }
        assert!(differences.is_empty(), "\n{}", differences.join("\n"));
        for (path, new) in changes {
            fs::write(&path, new).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        }
    });
}

fn check_pair(pair: &mut Value, plans: &mut Vec<Option<Value>>, at: &str, update: bool) -> Result<(), String> {
    // Keep the pair number even when a reference cannot be resolved.
    let i = plans.len();
    plans.push(None);
    let mut request = pair["request"].clone();
    if request["cmd"] == "map" {
        for key in ["old", "new"] {
            request[key] = resolve(&request[key], plans, &format!("{at}.request.{key}"))?;
        }
    }
    let raw = onsa_web::answer(&request.to_string());
    let mut answer: Value = serde_json::from_str(&raw.json).map_err(|e| format!("{at}: {e}"))?;
    let path = format!("{at}.answer");
    let exit = answer["exit"].as_u64().ok_or_else(|| format!("{path}.exit: expected a number"))?;
    let unexpected_bug = exit == 101 && request["cmd"] != "bug";
    let mut detail = String::new();
    if (unexpected_bug || pair["answer"]["exit"] != exit)
        && let Some(s) = answer["error"].as_str().or_else(|| answer["diagnostics"][0]["message"].as_str())
    {
        detail = format!(" ({s})");
    }
    if unexpected_bug {
        return Err(format!("{path}.exit: unexpected 101{detail}"));
    }
    let plan = answer.get("plan").cloned();
    mark(&mut answer, "", &request, raw.blobs.len(), &path).map_err(|e| format!("{e}{detail}"))?;
    plans[i] = plan;
    if update {
        pair["answer"] = answer;
    } else if let Some(diff) = difference(&path, Some(&pair["answer"]), Some(&answer)) {
        return Err(format!("{diff}{detail}"));
    }
    Ok(())
}

fn resolve(reference: &Value, plans: &[Option<Value>], at: &str) -> Result<Value, String> {
    let s = reference.as_str().ok_or_else(|| format!("{at}: expected a plan reference, got {reference}"))?;
    let digits = s.strip_prefix('@').and_then(|s| s.strip_suffix(".plan")).unwrap_or("");
    if !digits.bytes().all(|c| c.is_ascii_digit()) {
        return Err(format!("{at}: invalid plan reference {s}"));
    }
    let i: usize = digits.parse().map_err(|_| format!("{at}: invalid plan reference {s}"))?;
    plans.get(i).and_then(Option::clone).ok_or_else(|| format!("{at}: no plan at {s}"))
}

// The paths below are in answers only. [] is one array element. Use the same paths for
// the interface returned directly and the one in an LSP result.
fn mark(v: &mut Value, path: &str, request: &Value, blobs: usize, at: &str) -> Result<(), String> {
    let cmd = &request["cmd"];
    let method = &request["message"]["method"];
    let path = match path {
        ".messages[].result" if method == "onsa/interface" => ".interface",
        ".messages[].result" if method == "onsa/flowPlan" => "flowPlan",
        _ => path,
    };
    let text = |v: &mut Value| -> Result<(), String> {
        v.as_str().ok_or_else(|| format!("{at}: expected text, got {v}"))?;
        *v = "<text>".into();
        Ok(())
    };
    let number = |v: &mut Value, suffix: &str| -> Result<(), String> {
        v.as_u64().ok_or_else(|| format!("{at}{suffix}: expected a layout number, got {v}"))?;
        *v = "<number>".into();
        Ok(())
    };
    let layout = |v: &mut Value, offsets: &[&str]| -> Result<(), String> {
        for &k in ["size", "align", "bulk_size", "bulk_align"].iter().chain(offsets) {
            if let Some(n) = v.get_mut(k).filter(|n| !n.is_null()) {
                number(n, &format!(".{k}"))?;
            }
        }
        Ok(())
    };
    let keep = |v: &mut Value, keys: &[&str]| -> Result<(), String> {
        let fields = v.as_object_mut().ok_or_else(|| format!("{at}: expected object"))?;
        fields.retain(|k, _| keys.contains(&k.as_str()));
        Ok(())
    };

    match path {
        ".note"
        | ".error"
        | ".diagnostics[].message"
        | ".diagnostics[].notes[].message"
        | ".diagnostics[].fixes[].title"
        | ".interface.modules[].items[].boundary_note"
        | ".messages[].error.message"
        | ".messages[].params.message"
        | ".messages[].params.diagnostics[].message"
        | ".messages[].params.diagnostics[].relatedInformation[].message" => text(v)?,
        ".messages[].result[].title" if method == "textDocument/codeAction" => text(v)?,
        ".messages[].result.contents.value" if method == "textDocument/hover" => text(v)?,
        ".messages[].result.text" if method == "workspace/textDocumentContent" => text(v)?,
        ".text" if cmd == "graph" => text(v)?,
        ".text" if cmd == "version" => {
            let s = v.as_str().ok_or_else(|| format!("{at}: expected version text"))?;
            let mut lines = s.split('\n');
            for name in ["onsa ", "std "] {
                let version = lines.next().and_then(|line| line.strip_prefix(name)).unwrap_or("");
                if !version.split('.').all(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit())) {
                    return Err(format!("{at}: {s:?}"));
                }
            }
            if !lines.eq([""]) {
                return Err(format!("{at}: {s:?}"));
            }
            *v = "onsa <version>\nstd <version>\n".into();
        }
        ".files" => {
            let files = v.as_object_mut().ok_or_else(|| format!("{at}: expected files"))?;
            let mut indices = BTreeSet::new();
            for (name, file) in files.iter_mut() {
                indices.insert(file.as_u64().ok_or_else(|| format!("{at}.{name}: expected a blob index, got {file}"))?);
                *file = "<bytes>".into();
            }
            if files.len() != blobs || !indices.into_iter().eq(0..blobs as u64) {
                return Err(format!("{at}: invalid blob indices"));
            }
            return Ok(());
        }
        ".plan" if cmd == "audition" => {
            keep(v, &["id"])?;
            v["id"].as_str().ok_or_else(|| format!("{at}: expected plan.id"))?;
            v["id"] = "<id>".into();
        }
        ".map" if cmd == "map" && !v.is_null() => {
            keep(v, &["from", "to", "init"])?;
            for (key, side) in [("from", "old"), ("to", "new")] {
                if v[key] != request[side]["id"] {
                    return Err(format!("{at}.{key}: expected {}, got {}", request[side]["id"], v[key]));
                }
                v[key] = "<id>".into();
            }
            v["init"].as_array().ok_or_else(|| format!("{at}: expected map.init"))?;
        }
        ".interface.modules[].items[]" | ".interface.modules[].items[].members[]"
            if v["kind"] == "struct" || v["kind"] == "enum" =>
        {
            layout(v, &[])?;
        }
        ".interface.modules[].items[].fields[]"
        | ".interface.modules[].items[].members[].fields[]"
        | ".interface.modules[].items[].members[].fields[].parts[]" => layout(v, &["offset", "bulk_offset"])?,
        ".probes[].parts[].offset"
        | ".probes[].signals[].offset"
        | ".probes[].signals[].mark"
        | ".probes[].signals[].size" => number(v, "")?,
        ".probes[].parts[].replicas" if v.is_null() => {}
        ".probes[].parts[].replicas"
        | ".probes[].signals[].shape[].Fields[]"
        | ".probes[].signals[].shape[].Array"
        | ".probes[].signals[].shape[].Burst" => {
            number(v.get_mut(1).ok_or_else(|| format!("{at}[1]: missing layout number"))?, "[1]")?;
        }
        "flowPlan" if !v.is_null() => keep(v, &["bodies"])?,
        "flowPlan.bodies[]" => keep(v, &["flow", "inputs", "fast", "bulk", "rows"])?,
        "flowPlan.bodies[].rows[]" => keep(v, &["key", "path", "kind", "ty", "bulk", "offset", "size", "bulk_offset"])?,
        "flowPlan.bodies[].fast"
        | "flowPlan.bodies[].bulk"
        | "flowPlan.bodies[].rows[].offset"
        | "flowPlan.bodies[].rows[].size" => number(v, "")?,
        "flowPlan.bodies[].rows[].bulk_offset" if !v.is_null() => number(v, "")?,
        _ => {}
    }
    match v {
        Value::Object(obj) => {
            for (k, field) in obj {
                mark(field, &format!("{path}.{k}"), request, blobs, &format!("{at}.{k}"))?;
            }
        }
        Value::Array(items) => {
            for (i, item) in items.iter_mut().enumerate() {
                mark(item, &format!("{path}[]"), request, blobs, &format!("{at}[{i}]"))?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn difference(path: &str, expected: Option<&Value>, got: Option<&Value>) -> Option<String> {
    let show = |v: Option<&Value>| match v {
        None => "missing".to_string(),
        Some(v) if expected.is_none() || got.is_none() => v.to_string().chars().take(200).collect(),
        Some(v) => v.to_string(),
    };
    match (expected, got) {
        (Some(Value::Object(a)), Some(Value::Object(b))) => a
            .keys()
            .chain(b.keys())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .find_map(|k| difference(&format!("{path}.{k}"), a.get(k), b.get(k))),
        (Some(Value::Array(a)), Some(Value::Array(b))) => {
            (0..a.len().max(b.len())).find_map(|i| difference(&format!("{path}[{i}]"), a.get(i), b.get(i)))
        }
        _ if expected == got => None,
        _ => Some(format!("{path}: expected {}, got {}", show(expected), show(got))),
    }
}
