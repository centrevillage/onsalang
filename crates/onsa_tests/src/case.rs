//! Finding the cases: every `.onsa` file and every package directory (with
//! `onsa.toml`) under `tests/`, except [`EXCLUDED`] (plan D-05, R-80 (5)).

use std::path::{Path, PathBuf};

use onsa_driver::{Loaded, PackageInput, SourceFile};

use crate::fragment::{self, TestSettings};
use crate::pending::{Kind, Pending};

/// The directory scanned, relative to the repository root.
pub const TESTS: &str = "tests";

/// The cases too slow to run every time (X-24): [`collect_heavy`], not [`collect`].
pub const HEAVY: &str = "tests/heavy";

/// Directories under `tests/` that hold no cases, with the reason. Every other
/// directory is scanned, so a new one is never skipped silently.
pub const EXCLUDED: &[(&str, &str)] = &[
    (
        "tests/review-phase1",
        "reproduction inputs of the phase-1 review, with the expected and current output in comments; \
         a work that fixes one moves it into a case (plan §8.3 10)",
    ),
    (
        "tests/fuzz",
        "inputs the fuzzing of `check` and `fmt` saved (Q-06, W1-04): mutated sources that crashed the compiler \
         or broke a fix candidate, replayed by `tools/fuzz.py` (the gate item `fuzz`) and walked by the fix \
         loop (the gate item `fix-loop`, `onsa_tests::fix_loop`; [`onsa_files`]), not cases",
    ),
    (
        "tests/flow_ref/corpus",
        "fixed inputs of the comparison of the reference evaluator with the interpreter (W7-19 U4): flows a script \
         generated, with `test`s that call them and have no assert (the evaluator and the interpreter give the \
         values), read by `crates/onsa_tests/tests/flow_ref.rs`, not cases",
    ),
    (
        HEAVY,
        "cases too slow for every run (X-24): each reader of the cases would pay for them, so the ignored test \
         `heavy_cases` of `tests/cases.rs` runs them, for the gate item `heavy`",
    ),
];

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub enum CaseKind {
    File,
    Package,
}

/// A case, read and with its fragment parsed.
#[derive(Debug, Clone)]
pub struct Case {
    /// From the repository root, `/`-separated (the form of `tests/pending.toml`).
    pub path: String,
    pub kind: CaseKind,
    /// The name of its golden files: the file stem or the directory name.
    pub name: String,
    /// The input and the settings, or why the case cannot be read.
    pub setup: Result<Setup, String>,
}

/// The input and the settings of a case. Its manifest is read once, when a
/// run loads the input ([`Loaded::from_input`], D-15): the problems of the
/// manifest are the run's, not the setup's.
#[derive(Debug, Clone)]
pub struct Setup {
    pub input: PackageInput,
    pub test: TestSettings,
}

impl Setup {
    /// Target names of the manifest, sorted, for what is not a run (the list
    /// of the cases, the golden files, the C checks); a run takes them from
    /// the package it loads ([`target_names`]). The error is the run's too.
    pub fn targets(&self) -> Result<Vec<String>, String> {
        Loaded::from_input(self.input.clone()).map(|l| target_names(&l))
    }
}

/// Target names of the manifest of `loaded`, sorted (none without one).
pub fn target_names(loaded: &Loaded) -> Vec<String> {
    loaded.manifest().map(|m| m.targets.keys().cloned().collect()).unwrap_or_default()
}

/// Every case under `root/tests`, sorted by path, and the directories that
/// cannot be read. `tests/` itself is never a package, even with an `onsa.toml`.
pub fn collect(root: &Path) -> (Vec<Case>, Vec<String>) {
    let top = root.join(TESTS);
    let (cases, mut errors) = scan(root, &top, None);
    if top.join("onsa.toml").exists() {
        errors
            .push(format!("{TESTS}/onsa.toml: the root of the cases is not a package; move it into a case directory"));
    }
    (cases, errors)
}

/// [`collect`] of this repository, once a process: reading every case takes seconds in a debug build, and each part of a
/// split test asks for them.
pub fn all() -> &'static (Vec<Case>, Vec<String>) {
    static ALL: std::sync::OnceLock<(Vec<Case>, Vec<String>)> = std::sync::OnceLock::new();
    ALL.get_or_init(|| collect(&repo_root()))
}

/// Every case under `root/tests/heavy`, as [`collect`].
pub fn collect_heavy(root: &Path) -> (Vec<Case>, Vec<String>) {
    scan(root, &root.join(HEAVY), None)
}

/// The single-file cases of [`collect`] whose paths `keep` takes, read alone (no package is read).
pub fn collect_files(root: &Path, keep: &dyn Fn(&str) -> bool) -> (Vec<Case>, Vec<String>) {
    scan(root, &root.join(TESTS), Some(keep))
}

/// The cases under `top`, sorted by path: [`EXCLUDED`] holds none, but when it is `top` itself. With `files`,
/// only the single files whose paths it takes.
fn scan(root: &Path, top: &Path, files: Option<&dyn Fn(&str) -> bool>) -> (Vec<Case>, Vec<String>) {
    let (paths, errors) = paths(root, top, files);
    let mut out: Vec<_> = paths.into_iter().map(|p| p.read(root)).collect();
    out.sort_by(|a, b| a.path.cmp(&b.path));
    (out, errors)
}

/// `case` for a net that runs every case and takes it to have no diagnostic, or to run: `None` when `list` holds
/// it whole (a `test-case` entry of its path), else without the host sequences `list` holds by name
/// (`<path>::<name>`), as `run::reconcile` reads the list. A case that cannot be read is kept (its error is never
/// pending); a test held by name stays in its source.
pub fn unlisted(list: &Pending, mut case: Case) -> Option<Case> {
    let path = case.path.clone();
    let held = |name: &str| list.get(Kind::TestCase, name).is_some();
    if case.setup.is_ok() && held(&path) {
        return None;
    }
    if let Ok(s) = case.setup.as_mut() {
        s.test.host.retain(|h| !held(&format!("{path}::{}", h.name)));
    }
    Some(case)
}

/// Defer parsing the fragments so each WASM worker can prepare a whole case.
pub struct CasePath(PathBuf, CaseKind);

impl CasePath {
    pub fn read(self, root: &Path) -> Case {
        match self.1 {
            CaseKind::File => read_file(root, &self.0),
            CaseKind::Package => read_package(root, &self.0),
        }
    }
}

/// All possible host cases, including heavy cases and packages.
pub fn host_paths(root: &Path) -> (Vec<CasePath>, Vec<String>) {
    let (mut all, mut errors) = paths(root, &root.join(TESTS), None);
    let (heavy, more) = paths(root, &root.join(HEAVY), None);
    all.extend(heavy);
    errors.extend(more);
    all.sort_by(|a, b| a.0.cmp(&b.0));
    (all, errors)
}

fn paths(root: &Path, top: &Path, files: Option<&dyn Fn(&str) -> bool>) -> (Vec<CasePath>, Vec<String>) {
    let mut out = Vec::new();
    let mut errors = Vec::new();
    let mut stack = vec![top.to_path_buf()];
    while let Some(d) = stack.pop() {
        let rel = rel_path(root, &d);
        if d != top && EXCLUDED.iter().any(|(x, _)| *x == rel) {
            continue;
        }
        if d != top && d.join("onsa.toml").exists() {
            out.extend(files.is_none().then_some(CasePath(d, CaseKind::Package)));
            continue;
        }
        let entries = match std::fs::read_dir(&d) {
            Ok(e) => e,
            Err(e) => {
                errors.push(format!("{rel}: cannot read the directory: {e}"));
                continue;
            }
        };
        for e in entries {
            let p = match e {
                Ok(e) => e.path(),
                Err(e) => {
                    errors.push(format!("{rel}: cannot read an entry: {e}"));
                    continue;
                }
            };
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "onsa") && files.is_none_or(|keep| keep(&rel_path(root, &p))) {
                out.push(CasePath(p, CaseKind::File));
            }
        }
    }
    (out, errors)
}

/// The `.onsa` files directly in the directory `dir` (relative to `root`;
/// one of [`EXCLUDED`], which hold inputs that are not cases), sorted, or
/// why it cannot be read (it is missing too).
pub fn onsa_files(root: &Path, dir: &str) -> Result<Vec<PathBuf>, String> {
    let entries = std::fs::read_dir(root.join(dir)).map_err(|e| format!("{dir}: cannot read the directory: {e}"))?;
    let mut out = Vec::new();
    for e in entries {
        let p = e.map_err(|e| format!("{dir}: cannot read an entry: {e}"))?.path();
        if p.is_file() && p.extension().is_some_and(|x| x == "onsa") {
            out.push(p);
        }
    }
    out.sort();
    Ok(out)
}

/// `p` relative to `root`, `/`-separated.
pub fn rel_path(root: &Path, p: &Path) -> String {
    let rel = p.strip_prefix(root).unwrap_or(p);
    rel.components().map(|c| c.as_os_str().to_string_lossy().into_owned()).collect::<Vec<_>>().join("/")
}

fn read_file(root: &Path, p: &Path) -> Case {
    let path = rel_path(root, p);
    let name = p.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let setup = (|| {
        let text = std::fs::read_to_string(p).map_err(|e| format!("cannot read: {e}"))?;
        let frag = fragment::parse(&text)?.unwrap_or_default();
        // With a manifest the file is the one module of a package (its path
        // is relative to that package root); without, it is shown by its path.
        let file_path = if frag.manifest.is_some() {
            p.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
        } else {
            path.clone()
        };
        let manifest = frag.manifest_source(&file_path);
        let input =
            PackageInput { manifest, files: vec![SourceFile { path: file_path, text }], ..PackageInput::default() };
        Ok(Setup { input, test: frag.test })
    })();
    Case { path, kind: CaseKind::File, name, setup }
}

fn read_package(root: &Path, dir: &Path) -> Case {
    let path = rel_path(root, dir);
    let name = dir.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let setup = (|| {
        let input = onsa_driver::read_input(Some(dir))?;
        unread_markers(dir, &input)?;
        let mut test = None;
        for f in &input.files {
            let Some(frag) = fragment::parse(&f.text).map_err(|e| format!("{}: {e}", f.path))? else { continue };
            if frag.manifest.is_some() {
                return Err(format!(
                    "{}: the fragment of a package holds only `[test]` (the manifest is its onsa.toml)",
                    f.path
                ));
            }
            if test.is_some() {
                return Err(format!("{}: a second fragment; a package has at most one", f.path));
            }
            test = Some(frag.test);
        }
        Ok(Setup { input, test: test.unwrap_or_default() })
    })();
    Case { path, kind: CaseKind::Package, name, setup }
}

/// A `.onsa` file under the case directory `dir` that holds markers (`//~`)
/// but is not a file of `input` (a module or a file of the root's `tests/`)
/// is an error of the case: its markers would never be compared, so a
/// compiler that drops the file silently would pass. The walk is the case
/// reader's own (every name, links not followed), not the compiler's tree.
fn unread_markers(dir: &Path, input: &PackageInput) -> Result<(), String> {
    let read: std::collections::HashSet<&str> =
        input.files.iter().chain(&input.root_tests).map(|f| f.path.as_str()).collect();
    let mut dirs = vec![dir.to_path_buf()];
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).map_err(|e| format!("{}: cannot read the directory: {e}", d.display()))? {
            let e = e.map_err(|e| format!("{}: cannot read an entry: {e}", d.display()))?;
            let p = e.path();
            let ty = e.file_type().map_err(|e| format!("{}: {e}", p.display()))?;
            if ty.is_dir() {
                dirs.push(p);
            } else if ty.is_file() && p.extension().is_some_and(|x| x == "onsa") {
                let rel = rel_path(dir, &p);
                let text = std::fs::read(&p).map_err(|e| format!("{rel}: cannot read: {e}"))?;
                // Markers as the runner reads them: a `//~` it does not read
                // as one (prose, a malformed marker) holds none.
                let marked = crate::parse_markers(&String::from_utf8_lossy(&text))
                    .is_ok_and(|m| !m.expected.is_empty() || !m.testfails.is_empty() || !m.panics.is_empty());
                if marked && !read.contains(rel.as_str()) {
                    return Err(format!("{rel}: holds markers, but the package does not read it"));
                }
            }
        }
    }
    Ok(())
}

/// The repository root, from this crate.
pub fn repo_root() -> PathBuf {
    let p = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    p.canonicalize().unwrap_or(p)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The list leaves out the case it names whole, and the host sequence it names, as `run::reconcile` reads it.
    #[test]
    fn unlisted_leaves_out_what_the_list_holds() {
        let seq = |n: &str| {
            format!(
                "// [[test.host]]\n// name = \"{n}\"\n// target = \"t\"\n// fn = \"m.f\"\n// steps = [{{ call = \"fn\", args = {{}}, status = 0 }}]\n"
            )
        };
        let text = format!("// onsa.toml\n// [test]\n{}{}\nfn f() {{}}\n", seq("a"), seq("b"));
        let case = |path: &str| {
            let test = fragment::parse(&text).unwrap().unwrap().test;
            let input = PackageInput::default();
            Case { path: path.into(), kind: CaseKind::File, name: "x".into(), setup: Ok(Setup { input, test }) }
        };
        let entry = |t: &str| {
            format!(
                "[[pending]]\nkind = \"test-case\"\ntarget = \"{t}\"\nreasons = [\"R-1\"]\nuntil = \"W1-01\"\nnote = \"n\"\n"
            )
        };
        let list = Pending::parse(&(entry("tests/whole.onsa") + &entry("tests/part.onsa::b"))).unwrap();
        let hosts =
            |c: Option<Case>| c.map(|c| c.setup.unwrap().test.host.into_iter().map(|h| h.name).collect::<Vec<_>>());
        assert_eq!(hosts(unlisted(&list, case("tests/whole.onsa"))), None);
        assert_eq!(hosts(unlisted(&list, case("tests/part.onsa"))), Some(vec!["a".to_string()]));
        assert_eq!(hosts(unlisted(&list, case("tests/other.onsa"))), Some(vec!["a".to_string(), "b".to_string()]));
        let unread = Case { setup: Err("bad".into()), ..case("tests/whole.onsa") };
        assert!(unlisted(&list, unread).is_some());
    }

    #[test]
    fn specialized_flow_inputs() {
        use crate::golden::Update;
        use crate::run::{HostSteps, RunOptions, run_case};
        onsa_diag::stack::run(|| {
            let root = Path::new(env!("CARGO_MANIFEST_DIR"));
            let case = read_file(root, &root.join("src/case/special.onsa"));
            let opts = RunOptions { golden: Update::Off, host_steps: HostSteps::Run };
            let run = run_case(root, &case, opts);
            assert!(run.problems.is_empty(), "{:?}", run.problems);
            assert_eq!((run.tests.len(), run.hosts.len()), (12, 22));
            let out = &run.builds[0].output;
            let groups = out.module.flows.iter().filter(|fl| !fl.fns.flow.is_decl());
            let names: Vec<_> = groups
                .map(|fl| {
                    let f = &fl.fns;
                    assert!(f.process.is_none() && f.process_inplace.is_none() && f.render.is_none());
                    assert!(f.params_default.is_none() && f.c_output.is_none());
                    if fl.name.ends_with("tap.__at_pi") || fl.name.ends_with("tap.__at_ip") {
                        let reset = out.module.fn_(f.reset_kept.unwrap());
                        assert_eq!(reset.name, format!("{}.__reset_kept", fl.name));
                    }
                    fl.name.as_str()
                })
                .collect();
            assert!(!names.is_empty());
            for name in ["mid.__at_pi", "mid.__at_ip", "tap.__at_pi", "tap.__at_ip", "p3.__at_p"] {
                assert!(names.iter().any(|s| s.ends_with(name)), "{names:?}");
            }
            assert!(!out.unit.source.contains("mid____tick("));
        });
    }
}
