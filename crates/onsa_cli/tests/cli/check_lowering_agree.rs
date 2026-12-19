//! A net for the lowering that `onsa check` runs (spec §18.2 the row of `check`, §18.1, §4.5, §15.1,
//! S-224, S-636, S-1362; W8-18 C3/t): the commands that read a package and lower it report one set of
//! diagnostics for one input (the mistakes of the check and the diagnostics of the lowering of the units that
//! pass the checks, together: S-1362), and the diagnostics of the package are those of its files. The sample is a
//! few inputs of the test corpus (`tests/spec`) picked by a fixed seed, one from each group that has a
//! diagnostic of the lowering, so the cost is a handful of runs of `onsa` (the whole corpus is swept by
//! `tools/compare.py`, not by the gate).
//!
//! What is read, for an input `p` (a file or a package):
//! - `check --json p` exits with 0 or 1 and prints its diagnostics (§18.1);
//! - `test --json --filter <nothing> p`: with a diagnostic of `check` (of the check and of the lowering as one
//!   step, "検査の誤りと Core への降下の診断（§18.1）、`--filter` の照合…の順に調べ、誤りがあればそこで止まる"),
//!   it stops there with the same `diagnostics` and 1; without one, the filter matches no test and the exit
//!   code is 2 (a usage error: "空でない値が一つも当たらなければ使い方の誤り");
//! - `dump --core p` has the exit code of `check` and prints the diagnostics of `check` (the command is
//!   not in §18.2: only what it shares with `check`, the same diagnostics, is read);
//! - `interface p` prints the diagnostics of `check` without the E0200 (§4.5: a command that lowers reports
//!   the diagnostics of lowering; `interface` leaves the E0200 of lowering out, a name or a syntax E0200 stays),
//!   exits with 0 when there is none of its own and with 1 when it prints one;
//! - for a package, `check --json <package>` has the diagnostics of the files given one by one
//!   (§15.1: "位置がそのファイルにある診断だけを出す", S-636): the diagnostics of the package are the union of those
//!   of its files.
//!
//! The sample is not vacuous: each pick must show a diagnostic of its group. An input that ends in 2
//! (the manifest) or with a signal fails the test; the groups and the picks are listed by the failure
//! message of an empty group.

use crate::test_support::*;
use serde_json::Value;
use std::path::{Path, PathBuf};

const NOWHERE: &str = "zzqq-no-test-has-this-name";

/// The seed of the picks. A pick is `hash(seed, group) % (number of the candidates)` in the sorted list
/// of the candidates, so the sample is the same until the corpus changes.
const SEED: u64 = 0x1337_0236;

/// The root of the repository.
fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A group of the sample: its name, the text that a candidate has, and the code the pick must show.
struct Group {
    name: &'static str,
    marks: &'static [&'static str],
    code: &'static str,
}

/// Single files: a case that keeps a lowering E0200 off its markers (`unlowered`), and the codes of the
/// lowering that the cases mark. The E0423 (the limit of the instances, §4.5) has no input of the corpus
/// that is cheap: its cases run 65536 instances.
const SINGLES: &[Group] = &[
    Group { name: "unlowered", marks: &["unlowered = ["], code: "E0200" },
    Group { name: "e0422", marks: &["//~ E0422"], code: "E0422" },
    Group { name: "e0903", marks: &["//~ E0903"], code: "E0903" },
];

/// Packages of two files or more: the codes of the lowering that the cases mark (the E0200 of a package
/// is the one a lowered `Str` has in another file).
const PACKAGES: &[Group] = &[
    Group { name: "e0200", marks: &["//~ E0200"], code: "E0200" },
    Group { name: "e0422", marks: &["//~ E0422"], code: "E0422" },
    Group { name: "e0903", marks: &["//~ E0903"], code: "E0903" },
];

fn entries(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    v.sort();
    v
}

fn hidden(p: &Path) -> bool {
    let n = p.file_name().unwrap().to_string_lossy();
    n.starts_with('.') || n == "target"
}

/// The `.onsa` files below `dir` that no manifest below it owns (the files of the package of `dir`, or
/// the single files when `dir` has no manifest), sorted; the packages found on the way go to `packages`.
fn walk(dir: &Path, files: &mut Vec<PathBuf>, packages: &mut Vec<PathBuf>) {
    for p in entries(dir) {
        if hidden(&p) {
            continue;
        }
        if p.is_dir() {
            if p.join("onsa.toml").is_file() {
                packages.push(p);
            } else {
                walk(&p, files, packages);
            }
        } else if p.extension().is_some_and(|e| e == "onsa") {
            files.push(p);
        }
    }
}

fn has_mark(files: &[PathBuf], g: &Group) -> bool {
    files.iter().any(|f| {
        let text = std::fs::read_to_string(f).unwrap_or_default();
        g.marks.iter().any(|m| text.contains(m))
    })
}

/// The pick of the group `n`: the `k`-th candidate after the seeded start, so that the next one is taken
/// when a candidate does not show the code of its group.
fn pick(n: usize, k: usize, len: usize) -> usize {
    let h = SEED.wrapping_mul(6364136223846793005).wrapping_add(n as u64 + 1).wrapping_mul(1442695040888963407);
    ((h >> 33) as usize + k) % len
}

/// The header lines of the diagnostics of a text output: `file:line:col: error[code]: message`.
fn headers(text: &str) -> Vec<String> {
    let mut v: Vec<String> = text
        .lines()
        .filter(|l| !l.starts_with(' '))
        .filter(|l| {
            let Some(i) = l.find(": error[E") else { return false };
            let mut tail = l[..i].rsplitn(3, ':');
            let numbers = tail.next().is_some_and(|c| c.parse::<u64>().is_ok())
                && tail.next().is_some_and(|c| c.parse::<u64>().is_ok());
            numbers && tail.next().is_some()
        })
        .map(str::to_string)
        .collect();
    v.sort();
    v
}

/// The header line of a diagnostic of a document, the form `headers` reads from the text.
fn header_of(d: &Value) -> String {
    let s = span_of(&d["span"]);
    format!("{}:{}:{}: error[{}]: {}", s.file, s.line, s.col, code_of(d), str_of(d, "message"))
}

/// The diagnostics of `check --json path`: its exit code (0 or 1) and the diagnostics.
fn checked(path: &str) -> (i32, Vec<Value>) {
    let out = run(&std::env::temp_dir(), &["check", "--json", path]);
    assert!(out.code == 0 || out.code == 1, "check --json {path}: exit {}: {}", out.code, out.stderr);
    (out.code, diagnostics(&doc_of(&out)).clone())
}

/// The five readings of one input agree (the list above); the diagnostics of `check` are returned.
fn agree(path: &str) -> Vec<Value> {
    let tmp = std::env::temp_dir();
    let (code1, diags) = checked(path);
    assert_eq!(code1 == 1, !diags.is_empty(), "{path}: the exit code of check and its diagnostics");
    let mut all: Vec<String> = diags.iter().map(header_of).collect();
    all.sort();

    // test: the diagnostics of check, or the usage error of a filter that matches nothing.
    let tested = run(&tmp, &["test", "--json", "--filter", NOWHERE, path]);
    if diags.is_empty() {
        assert_eq!(tested.code, 2, "{path}: test with a filter that matches nothing, no diagnostic: {}", tested.stdout);
    } else {
        assert_eq!(tested.code, 1, "{path}: test: {}{}", tested.stdout, tested.stderr);
        assert_eq!(diagnostics(&doc_of(&tested)), &diags, "{path}: test and check report one set of diagnostics");
    }

    // dump --core: the exit code and the diagnostics of check.
    let dumped = run(&tmp, &["dump", "--core", path]);
    assert_eq!(dumped.code, code1, "{path}: dump --core: {}", dumped.stderr);
    if !diags.is_empty() {
        assert_eq!(headers(&dumped.stdout), all, "{path}: dump --core prints the diagnostics of check");
    }

    // interface: the diagnostics of check, and the E0200 of the lowering are left out.
    let iface = run(&tmp, &["interface", path]);
    let printed = headers(&iface.stdout);
    let mut kept: Vec<String> = diags.iter().filter(|d| code_of(d) != "E0200").map(header_of).collect();
    kept.sort();
    if code1 == 0 {
        assert_eq!(iface.code, 0, "{path}: interface of a package that check passes: {}", iface.stderr);
    } else if iface.code == 0 {
        assert!(kept.is_empty(), "{path}: interface passes with a diagnostic of check that is no E0200: {kept:?}");
        assert!(printed.is_empty(), "{path}: interface passes and prints {printed:?}");
    } else {
        assert_eq!(iface.code, 1, "{path}: interface: {}", iface.stderr);
        assert!(
            kept.iter().all(|h| printed.contains(h)) && printed.iter().all(|h| all.contains(h)),
            "{path}: interface prints the diagnostics of check but the E0200 of the lowering\n  printed: {printed:#?}\n  check: {all:#?}"
        );
    }
    diags
}

/// §18.2 and §4.5: one file of the corpus from each group of the lowering diagnostics.
#[test]
fn the_commands_that_lower_agree_on_single_files() {
    let spec = repo().join("tests/spec");
    let (mut files, mut packages) = (Vec::new(), Vec::new());
    walk(&spec, &mut files, &mut packages);
    // One read of each file, for all the groups.
    let mut groups: Vec<Vec<&PathBuf>> = vec![Vec::new(); SINGLES.len()];
    for f in &files {
        let text = std::fs::read_to_string(f).unwrap_or_default();
        for (n, g) in SINGLES.iter().enumerate() {
            if g.marks.iter().any(|m| text.contains(m)) {
                groups[n].push(f);
            }
        }
    }
    for (n, g) in SINGLES.iter().enumerate() {
        let candidates = &groups[n];
        assert!(!candidates.is_empty(), "no file of the group {} in tests/spec", g.name);
        // The first candidate from the seeded start that shows the code of the group (at most 6 runs).
        let found = (0..candidates.len().min(6)).find_map(|k| {
            let path = candidates[pick(n, k, candidates.len())].to_string_lossy().into_owned();
            let diags = agree_or_skip(&path)?;
            diags.iter().any(|d| code_of(d) == g.code).then_some(path)
        });
        assert!(found.is_some(), "no pick of the group {} shows {}", g.name, g.code);
    }
}

/// `agree`, or `None` when `check` of the input ends in 2 (a manifest of a fragment that the file alone
/// does not have is no reason to fail; the input is not the net's).
fn agree_or_skip(path: &str) -> Option<Vec<Value>> {
    let out = run(&std::env::temp_dir(), &["check", "--json", path]);
    if out.code == 2 {
        return None;
    }
    Some(agree(path))
}

/// §15.1, S-636, §18.2: one package of two files or more from each group; the commands agree on the
/// package, and its diagnostics are those of its files given one by one.
#[test]
fn the_commands_that_lower_agree_on_packages_and_their_files() {
    let spec = repo().join("tests/spec");
    let (mut files, mut packages) = (Vec::new(), Vec::new());
    walk(&spec, &mut files, &mut packages);
    // Packages that have no package inside and two modules or more.
    let mut wanted: Vec<(PathBuf, Vec<PathBuf>)> = Vec::new();
    for p in packages {
        let (mut mods, mut inner) = (Vec::new(), Vec::new());
        walk(&p, &mut mods, &mut inner);
        mods.retain(|f| !f.starts_with(p.join("tests")));
        if inner.is_empty() && mods.len() >= 2 {
            wanted.push((p, mods));
        }
    }
    for (n, g) in PACKAGES.iter().enumerate() {
        let candidates: Vec<&(PathBuf, Vec<PathBuf>)> = wanted.iter().filter(|(_, m)| has_mark(m, g)).collect();
        assert!(!candidates.is_empty(), "no package of the group {} in tests/spec", g.name);
        let found = (0..candidates.len().min(6)).find_map(|k| {
            let (dir, mods) = candidates[pick(n, k, candidates.len())];
            let path = dir.to_string_lossy().into_owned();
            let whole = agree_or_skip(&path)?;
            whole.iter().any(|d| code_of(d) == g.code).then_some((path, mods, whole))
        });
        let (path, mods, whole) = found.unwrap_or_else(|| panic!("no pick of the group {} shows {}", g.name, g.code));

        // The files one by one: their diagnostics are those of the package.
        let mut union: Vec<Value> = Vec::new();
        for f in mods {
            union.extend(checked(&f.to_string_lossy()).1);
        }
        let key = |d: &Value| header_of(d);
        let mut a: Vec<String> = whole.iter().map(key).collect();
        let mut b: Vec<String> = union.iter().map(key).collect();
        a.sort();
        b.sort();
        assert_eq!(a, b, "{path}: the diagnostics of the package and those of its files given one by one");
    }
}
