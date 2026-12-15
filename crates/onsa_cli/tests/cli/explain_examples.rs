//! The examples of the long explanations (`crates/onsa_diag/explain/<code>.md`,
//! `onsa explain`) are checked as the compiler reports them (M9).
//!
//! A ```onsa block is one whole file, checked as `onsa check main.onsa` checks
//! it. A line whose comment starts with a code (`// E0401`) expects that
//! diagnostic on that line, and the lines and codes of the check equal the
//! marks: a block with no mark checks clean. Other fences (```text) are not
//! checked. The files written before this check (E0010, E0200, E0806, E0811)
//! hold fragments or no block and are left out.

use std::path::PathBuf;

use crate::test_support::sweep::check_file;

const FRAGMENTS: [&str; 4] = ["E0010", "E0200", "E0806", "E0811"];

fn explain_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../onsa_diag/explain")
}

/// The ```onsa blocks of `text`: the line of the fence and the lines inside.
fn blocks(text: &str) -> Vec<(usize, Vec<&str>)> {
    let mut out = Vec::new();
    let mut cur: Option<(usize, Vec<&str>)> = None;
    for (i, line) in text.lines().enumerate() {
        match &mut cur {
            None if line.trim() == "```onsa" => cur = Some((i + 1, Vec::new())),
            Some(_) if line.trim() == "```" => out.extend(cur.take()),
            Some((_, lines)) => lines.push(line),
            None => {}
        }
    }
    assert!(cur.is_none(), "a ```onsa block is not closed");
    out
}

/// The marks of a block: the line (from 1) and the code of each `// Exxxx`.
fn marks(lines: &[&str]) -> Vec<(u64, String)> {
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let Some(at) = line.find("// E") else { continue };
        let code: String = line[at + 3..].chars().take(5).collect();
        if code.len() == 5 && code[1..].chars().all(|c| c.is_ascii_digit()) {
            out.push((i as u64 + 1, code));
        }
    }
    out.sort();
    out
}

#[test]
fn the_examples_of_the_explanations_report_what_they_mark() {
    let mut files: Vec<PathBuf> = std::fs::read_dir(explain_dir())
        .expect("read the explain directory")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "md"))
        .collect();
    files.sort();
    let mut checked = 0;
    let mut wrong = Vec::new();
    for path in &files {
        let code = path.file_stem().and_then(|s| s.to_str()).expect("a code").to_string();
        if FRAGMENTS.contains(&code.as_str()) {
            continue;
        }
        let text = std::fs::read_to_string(path).expect("read an explanation");
        let bs = blocks(&text);
        assert!(!bs.is_empty(), "{code}.md has no ```onsa block");
        for (fence, lines) in bs {
            let source = format!("{}\n", lines.join("\n"));
            let checked_file = check_file("main.onsa", &source);
            assert!(checked_file.code == 0 || checked_file.code == 1, "{code}.md:{fence}: {}", checked_file.stderr);
            let mut got: Vec<(u64, String)> = checked_file.diags.iter().map(|d| (d.line, d.code.clone())).collect();
            got.sort();
            let want = marks(&lines);
            if got != want {
                wrong.push(format!("{code}.md:{fence}: marks {want:?}, check {got:?}"));
            }
            checked += 1;
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(checked > 0);
}
