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
