//! The notes of `onsa build` on the large copies left after omission (S-1520): lines that start with
//! `note:` after the list of artifacts (`spec/tools.md` §4; their text is not promised). Which copies
//! are noted is in `onsa_tests` (`moves.rs`); here, that they reach the output of the command.

use crate::test_support::{Dir, run};

/// A copy of 2 KiB every sample: one note after that of `kind = "source"`, at its place.
#[test]
fn build_notes_a_large_copy_after_the_artifacts() {
    let d = Dir::bare("copy_notes");
    d.write(
        "onsa.toml",
        "[package]\nname = \"t\"\nedition = \"2026\"\n[export]\nprefix = \"t_\"\n\
         [targets.c]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n",
    );
    d.write(
        "t.onsa",
        "const ROW: [F32; 512] = [1.0; 512]\nrt fn read(x: U32) -> F32 {\n  let a = ROW\n  a[x % 512]\n}\n\
         @export\npub flow f(x: U32 at sample) -> F32 at sample { read(x) }\n",
    );
    let out = run(d.root(), &["build", "--target", "c", "--out", &d.path("out"), &d.arg()]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let notes: Vec<_> = out.stdout.lines().skip_while(|l| !l.starts_with("note:")).collect();
    assert_eq!(notes.len(), 2, "{}", out.stdout);
    assert!(notes.iter().all(|l| l.starts_with("note: ")), "{}", out.stdout);
    assert!(notes[1].starts_with("note: t.onsa:3:11: "), "{}", out.stdout);
}

#[test]
fn clock_limit_notes_report_the_place_limit_and_final_stage() {
    let d = Dir::bare("clock_limit");
    d.write(
        "onsa.toml",
        "[package]\nname = \"t\"\nedition = \"2026\"\n[export]\nprefix = \"t_\"\n\
         [targets.c]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n",
    );
    d.write(
        "t.onsa",
        "fn dive(n: U32) -> U32 { if n == 0 { 0 } else { 1 + dive(n - 1) } }
@export
pub flow f(x: U32 at sample) -> U32 at sample {
  let v = dive(300)
  if x > 0 { x + v + [1; 1100000][0] } else { x }
}
",
    );
    let out = run(d.root(), &["build", "--target", "c", "--out", &d.path("out"), &d.arg()]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    // The array at the step limit also has a stack note (S-1537).
    let notes: Vec<_> = out.stdout.lines().filter(|s| s.starts_with("note:") && s.contains("compile-time")).collect();
    assert_eq!(notes.len(), 2, "{}", out.stdout);
    for (place, why, at) in [("t.onsa:4:11", "depth", "init"), ("t.onsa:5:22", "step", "sample")] {
        assert!(notes.iter().any(|s| s.contains(place) && s.contains(why) && s.contains(at)), "{notes:?}");
    }
}

#[test]
fn e0815_notes_why_the_constant_became_an_init_expression() {
    use crate::test_support::{check, code_of};
    let d = Dir::bare("clock_limit_e0815");
    let file = d.file(
        "test.onsa",
        "fn dive(n: U32) -> U32 { if n == 0 { 0 } else { 1 + dive(n - 1) } }
pub flow f(x: U32 at sample) -> U32 at sample {
  if x > 0 { x + dive(300) } else { x }
}
",
    );
    let ds = check(&file);
    assert_eq!(ds.len(), 1, "{ds:?}");
    assert_eq!(code_of(&ds[0]), "E0815");
    assert!(
        ds[0]["notes"].as_array().unwrap().iter().any(|n| {
            let msg = n["message"].as_str().unwrap();
            msg.contains("depth") && msg.contains("init")
        }),
        "{ds:?}"
    );
}
