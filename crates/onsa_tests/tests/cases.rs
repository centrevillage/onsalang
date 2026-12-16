//! Every case under `tests/` (plan D-05, R-80 (5)): found by scanning, run
//! through the driver as the CLI and `onsa build` run them, and checked
//! against `tests/pending.toml` and the golden files ([`onsa_tests::run`]).
//! `UPDATE_GOLDEN=1` rewrites the golden files and the copies `.fixK` of the
//! cases that are not pending, but the copies the guard refuses
//! (`onsa_tests::copy_guard`); `UPDATE_GOLDEN=worse` rewrites those too.
//! The cases with a pair of redundant parentheses added are in [`redundant_parens`] and, near the edits of the
//! candidates the run checked, in [`paren_fix_net`] (after the run, from what it found); the candidates of the errors of names in parentheses and the text of an `assert`
//! with parentheses in [`paren_candidates`].

#[path = "cases/constant_values.rs"]
mod constant_values;
#[path = "cases/paren_candidates.rs"]
mod paren_candidates;
#[path = "cases/paren_fix_net.rs"]
mod paren_fix_net;
#[path = "cases/redundant_parens.rs"]
mod redundant_parens;

#[test]
fn cases() {
    let root = onsa_tests::case::repo_root();
    let report = onsa_tests::run::run_all(&root);
    eprintln!("{}", report.summary());
    assert!(!report.cases.is_empty(), "no case under {}", root.join("tests").display());
    // The net of the copies runs on what the run found even when a case failed, so that both are told at once.
    let (broken, counts) = paren_fix_net::check(&report);
    eprintln!("{counts}");
    let mut told = if report.failed() { report.failures_text() } else { String::new() };
    if !broken.is_empty() {
        told.push_str(&format!(
            "\n{} copies break the contract of §18.1 or the pair:\n{}",
            broken.len(),
            broken.join("\n")
        ));
    }
    assert!(told.is_empty(), "{told}");
}

/// The cases too slow to run every time (X-24): the gate item `heavy`.
#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_cases() {
    let root = onsa_tests::case::repo_root();
    let report = onsa_tests::run::run_heavy(&root);
    eprintln!("{}", report.summary());
    assert!(!report.cases.is_empty(), "no case under {}", root.join(onsa_tests::case::HEAVY).display());
    assert!(!report.failed(), "{}", report.failures_text());
}
