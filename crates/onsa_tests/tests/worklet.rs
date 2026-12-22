//! S-1488: run each page against the build products, with Node standing in for Web Audio.
use onsa_driver::{BuildOptions, build};
use onsa_tests::c;
use std::{fs, path::Path, process::Command};

#[test]
fn worklet() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let data = root.join("tests/data/worklet");
    let mut cases: Vec<_> = fs::read_dir(data).unwrap().map(|e| e.unwrap().path()).collect();
    cases.sort();
    assert!(!cases.is_empty());
    let dir = c::scratch_dir("onsa_test", "worklet");
    let mut node = Command::new("node");
    node.arg(root.join("src/worklet.js"));
    for case in cases {
        let out = dir.join(case.file_name().unwrap());
        let opts = BuildOptions { target: "web".into(), out: Some(out.clone()), html: true, ..Default::default() };
        let report = build(Some(&case), &opts).unwrap_or_else(|e| panic!("{}: {e:?}", case.display()));
        let js = report.files.iter().find(|p| p.ends_with(".js")).unwrap();
        node.arg(case.join("page.js")).arg(out.join(js));
    }
    let status = node.status().unwrap();
    if let Some(note) = c::keep_or_remove(&dir, "worklet builds") {
        eprintln!("{note}");
    }
    assert!(status.success(), "node: {status}");
}
