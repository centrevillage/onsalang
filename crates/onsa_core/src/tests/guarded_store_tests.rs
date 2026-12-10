//! The argument of a guarded delay (§11.10, R-558): evaluated while the
//! guard stops it too, so a place left unnamed whose index may panic is
//! named where it is evaluated, its check there, once, and the store under
//! `_ran` reads the name. One whose indices are literals or named constants
//! in range is read by the store as it is. The Core of the lowering (`tests::core`).

const SRC: &str = "const K: U32 = 2\n\
pub flow past(x: F32 at sample, c: Bool at sample) -> F32 at sample {\n  let xs = [x, x, x, x]\n  prev~(xs[4]).when~(c)\n}\n\
pub flow inside(x: F32 at sample, c: Bool at sample) -> F32 at sample {\n  let xs = [x, x, x, x]\n  prev~(xs[3]).when~(c)\n}\n\
pub flow nested(x: F32 at sample, c: Bool at sample) -> F32 at sample {\n  let xs = [[x, x], [x, x]]\n  delay~(xs[1][2], 3).when~(c)\n}\n\
pub flow named(x: F32 at sample, c: Bool at sample) -> F32 at sample {\n  let xs = [x, x, x, x]\n  prev~(xs[K]).when~(c)\n}\n\
pub flow open(x: F32 at sample) -> F32 at sample {\n  let xs = [x, x, x, x]\n  prev~(xs[4])\n}\n";

/// The Core of the tick of the flow `t.<name>` of [`SRC`].
fn tick(name: &str) -> String {
    thread_local!(static M: crate::ir::Module = crate::tests::core(SRC));
    M.with(|m| crate::dump::dump_item(m, &format!("t.{name}.__tick")))
}

/// An index at the length and past it in a nested array may panic: the argument is named before the `if` of `_ran`, which reads
/// the name.
#[test]
fn an_argument_that_may_panic_is_named_where_it_is_evaluated() {
    for (name, read, stored) in [
        ("past", "let __store: F32 = xs[4:U32]", "s.0 = __store"),
        ("nested", "let __store: F32 = xs[known 1:U32][2:U32]", "] = __store"),
    ] {
        let d = tick(name);
        let at = |w: &str| d.find(w).unwrap_or_else(|| panic!("{w}\n{d}"));
        assert!(at(read) < at("if s.") && at("if s.") < at(stored), "{d}");
        assert_eq!(d.matches("xs[").count(), 1, "{d}");
    }
}

/// Literals and named constants in range need no name; a delay no guard stops is stored where
/// it is evaluated.
#[test]
fn an_argument_that_panics_nowhere_or_is_not_guarded_is_not_named() {
    let d = tick("inside");
    assert!(d.contains("s.0 = xs[known 3:U32]") && !d.contains("__store"), "{d}");
    let d = tick("named");
    assert!(d.contains("s.0 = xs[known const t.K]") && !d.contains("__store"), "{d}");
    let d = tick("open");
    assert!(d.contains("s.0 = xs[4:U32]") && !d.contains("__store"), "{d}");
}
