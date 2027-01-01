"""The items of the gate (`tools/gate.sh`, Q-08), in the order they run.

To add an item, add one `Step`. An item may be listed in `tests/pending.toml`
(kind `gate`) only if it says `pendable=True`: the items that keep the gate
complete (formatting, lints, tests, the fuzzing, the spec examples, the list
itself, the static checks of W1-02, the self-tests, the fmt properties of W1-07)
are never pending. Later works add checks that wait for a later decision as
pendable items (the C checks of W1-06). The CST round trip (W3-01) is never
pending.

A pendable item may also apply the list case by case: the entries
`<item>/<case>` are the item's own to apply (the C checks, `onsa_tests::ccheck`;
the test vectors, `onsa_tests::vectors`; the fix loop, `onsa_tests::fix_loop::gate`); the gate applies only the entry of
the whole item. An item with `by_case_only=True` may be listed only by case
(`tools/pending.py` refuses its whole entry: it would hide every new failure).
An item with `expect_internal=True` may hold an internal error of the compiler
by a case entry with `expect = "internal"` (W1-04, W2-02). An item with
`counts_rows=True` counts the failing rows of a case: its case entries must
say how many (`rows = N`), and the item fails when the count differs.

An item listed whole (not by case) is known to fail, so the gate skips it
unless the run names its `until` (`--work`) or ends a stage (`--stage-end`).
An item with `slow=True` (the fuzzing, the fix loop, the self-test, the C,
the fmt properties) is left out by `--quick`, a check for the middle of a work that
is not the gate's verdict (2026-10-08). An item with `stage_end_only=True`
(the deep fuzzing) runs only with `--stage-end`, for the load on the machine
(W3-03).

The forms of a run (X-1; `tools/gate.py` builds the arguments):
- the whole (no option) and the stage end (`--stage-end`) run every item, the
  heavy ones whole;
- the work check (`--work ID`) narrows the items with `narrows` (`--changed-since
  auto --sample SAMPLE --salt <the first ID>`, `tools/narrowing.py`), also when the diff
  touches their tools. With the syntax side unchanged, fmt-props takes just the diff
  and tests/spec/fmt (no sample or codes). A work check runs an item
  with `touches` only when the diff touches those places other than its `touches_except`
  (the self-test: `tools/` other than SELFTEST_UNREAD, the data it does not read), and
  passes `--changed-since auto` to an item with `picks` (the self-tests the diff reads);
- the sweep (`--sweep`, the main tree only) runs `save-base`, the `static` items,
  the items with `narrows` and those with `sweep`. In a cycle of SHARDS sweeps the
  number modulo each item's shard count picks its shard (fmt 4, fuzz and heavy 2)
  and runs the items of ALTERNATE only in their sweeps. Once all shards of a fmt item passed
  with this syntax it takes only changed sources. An item with `touches` runs
  unless its places are unchanged since every shard's last clean PASS (`gate.read_since`);
- `--only NAMES` runs the items named (`static`: the static items) in the form of
  the other options.
- `web` checks the .wasm against onsa only at a stage end and with `--only web`.
The work check warns past BUDGET_WORK seconds, a sweep past BUDGET_SWEEP. The
narrowed runs with a sample keep the tools' cap of the codes (`narrowing.CODE_CAP`).
An item with `parent=True` exits PARENT when what is left waits
for the parent (in a worktree, the marks of `tools/gap_marks.py` to register; the documents changed
after the last docs check, `docs.py due`): status PARENT, not a failure.
"""
import sys
from dataclasses import dataclass
from pathlib import Path

import notices
import repo

TOOLS = Path(__file__).resolve().parent
PY = (sys.executable, "-B")
SAMPLE = 0.1  # the fraction of the sample of the work check (X-1 M-1)
SHARDS = 4  # sweeps in a cycle
# The items a sweep runs only in some sweeps of a cycle (zero-based; the other forms run them every time; X-35).
ALTERNATE = {"c-x86": (0, 2), "c-header-strict": (1, 3), "c-gcc": (1,), "c-sanitize": (3,)}
BUDGET_WORK = 300  # seconds of the items of a work check before the warning (M-8)
BUDGET_SWEEP = 300  # seconds of the items of a sweep before the warning
BASES_KEPT = 8  # the base binaries kept in target/base (M-3; 8 for the narrowed fuzzing of the worktrees, X-1 U4)
# The size of the main tree's `target/debug` past which a run of the main tree warns: cargo keeps the
# outputs of the builds before (about 5 times a build from nothing, 1.6 GB on 2026-10-16), and the
# cache of the incremental builds (X-38) about 8 GB more (10 to 15 GB in all on 2027-01-01).
DEBUG_DIR_LIMIT = 16 * 2**30
PARENT = 3  # the exit of an item whose findings wait for the parent (M-5): not 1, not CANNOT_RUN
# The tools of the narrowable items: the note of a work check whose diff touches them names them.
FUZZ_TOOLS = ("tools/fuzz.py", "tools/batch.py", "tools/narrowing.py")
FMT_TOOLS = ("tools/fmt_props.py", "tools/batch.py", "tools/narrowing.py")
# The single-file commands (including their entry through onsa_cases --serve), the tools
# fmt_props.py imports and what lists the cases: a change of one can change any input.
SYNTAX = (*FMT_TOOLS, "tools/fuzz.py", "tools/repo.py", "tools/pending.py", "tools/builtin_names.py",
          "crates/onsa_tests/src/case.rs", "crates/onsa_tests/src/fragment.rs", "crates/onsa_driver/src/manifest/",
          "rust-toolchain.toml", "Cargo.lock", "Cargo.toml", "crates/onsa_syntax/", "crates/onsa_diag/",
          "crates/onsa_cli/src/", "crates/onsa_sema/src/lib.rs", "crates/onsa_driver/src/lib.rs",
          "crates/onsa_driver/src/file_commands.rs", "crates/onsa_driver/src/input.rs",
          "crates/onsa_driver/src/internal.rs", "crates/onsa_driver/src/reduce.rs",
          "crates/onsa_tests/src/bin/onsa_cases.rs", "crates/onsa_tests/src/serve.rs",
          "crates/onsa_tests/src/single_files.rs")
SYNTAX_EXCEPT = ("crates/onsa_diag/src/codes.rs", "crates/onsa_diag/src/unsupported.rs", "crates/onsa_diag/explain/")
# The data under tools/ the self-test does not read: a diff in tools/ that touches only these does not run it in a
# work check (X-1 U10). The self-test writes its own table of the allowed names; `builtin-names` checks the real one.
SELFTEST_UNREAD = ("tools/builtin_names.toml",)
# The C checks (Q-07, W1-06): one item per row of `onsa_tests::c::ITEMS`.
C_CHECK = (*repo.CASES_CMD, "--c")
# The test vectors against an implementation (W2-02): `interp` or `c`.
VECTORS = (*repo.CASES_CMD, "--vectors")


@dataclass(frozen=True)
class Step:
    name: str
    argv: tuple
    info: bool = False  # shows something for the parent to read; a failure to show it fails
    pendable: bool = False  # may be listed in tests/pending.toml
    stage_args: bool = False  # receives `--stage-end STAGE`
    gate_steps: bool = False  # receives `--gate-steps <pendable items>`
    by_case_only: bool = False  # a pendable item listed only by case (`<item>/<case>`)
    expect_internal: bool = False  # its case entries may say `expect = "internal"`
    counts_rows: bool = False  # its case entries must say `rows = N`, the failing rows they hold
    slow: bool = False  # left out by `--quick`
    stage_end_only: bool = False  # runs only at a stage end (`--stage-end`)
    stage_and_sweeps: tuple = None  # only at a stage end, when named or in these sweeps (zero-based)
    not_in_work: bool = False  # a work check leaves it out: the sweeps after a commit, a stage end and `--only` run it
    narrows: tuple = ()  # its tools: narrowed in a work check, a shard in a sweep (X-1)
    shards: int = 0  # a shorter cycle for this item (0 uses the sweep cycle)
    shard_env: str = ""  # the variable that gives the item its shard in a sweep
    touches: tuple = ()  # a work check runs it only when the diff touches one of these
    touches_except: tuple = ()  # the places in `touches` that do not count
    picks: bool = False  # a work check passes it `--changed-since auto` (it picks what the diff reads)
    static: bool = False  # a static check: in every sweep, `--only static`
    sweep: bool = False  # in the sweep (the `static` and `narrows` items are, without it)
    sweep_only: bool = False  # only in the sweep; the other forms do not list it
    parent: bool = False  # its exit PARENT is the status PARENT


STEPS = [
    # The binaries of HEAD for the narrowed fuzzing of later works (X-1 M-3); first in a sweep.
    Step("save-base", (*PY, str(TOOLS / "gate.py"), "--save-base"), slow=True, sweep=True, sweep_only=True),
    Step("fmt", ("cargo", "fmt", "--all", "--", "--check")),
    Step("clippy", ("cargo", "clippy", "--workspace", "--all-targets", "--", "-D", "warnings")),
    # Every test binary runs, the ones after a failing one too (X9-70), four side by side (X-38).
    Step("test", (*PY, str(TOOLS / "tests.py"))),
    # X-24: the tests and the cases too slow for every run, the ignored tests named `heavy_…`. The sweeps run them when
    # what they try changed; a work check leaves them out (190th session: the work check was past its budget, X-20).
    Step("heavy", (*PY, str(TOOLS / "heavy.py")), slow=True, sweep=True, not_in_work=True, shards=2,
         shard_env="ONSA_HEAVY_SHARD",
         touches=("crates/", "std/", "runtime/", "tests/", "Cargo.toml", "Cargo.lock",
                  "rust-toolchain.toml", "tools/heavy.py"),
         touches_except=("crates/onsa_lsp/", "crates/onsa_web/", "crates/onsa_backend_js/",
                         "crates/onsa_backend_wasm/")),
    Step("web", (*PY, str(TOOLS / "web.py")), slow=True, stage_and_sweeps=()),
    # The compiler does not fail inside on mutated inputs (Q-06, W1-04).
    Step("fuzz", (*PY, str(TOOLS / "fuzz.py")), slow=True, narrows=FUZZ_TOOLS, shards=2),
    # The mutants that nest thousands deep (S-183, W3-14), with the replay: heavy on the machine
    # (1 to 2.5 minutes on 10 cores), so only at a stage end (W3-03, 2026-10-08).
    Step("fuzz-deep", (*PY, str(TOOLS / "fuzz.py"), "--deep"), slow=True, stage_end_only=True),
    # The fix candidates applied again and again until the loop stops (S-236, rules/criteria.md 7.27,
    # W3-22): the cases of tests/spec/fixes and the saved inputs of the fuzzing. It fails on a cycle or the
    # limit of the steps (S-475; a known one is a case entry `fix-loop/<file>`, onsa_tests::fix_loop::gate),
    # when it walks nothing, runs out of its time, or a walk ends in an internal error.
    Step("fix-loop", (*repo.CASES_CMD, "--fix-loop-gate"), pendable=True, by_case_only=True, slow=True),
    Step("spec-examples", (*PY, str(TOOLS / "check_spec_examples.py")), static=True),
    Step("spec-sections", (*PY, str(TOOLS / "spec_sections.py"), "--check"), static=True),
    # The documents write the `init` of a delay in the omitted form (S-539 (c3a)): the ```onsa blocks of the spec
    # and of spec/tools.md, and the files of examples/ and std/.
    Step("default-inits", (*PY, str(TOOLS / "default_inits.py")), static=True),
    # The documents (X-2 DT-5): now the tables (d). The lines `fmt` would break are shown, never a failure (DT-4, DF-8).
    Step("docs", (*PY, str(TOOLS / "docs.py"), "check"), static=True),
    Step("docs-fmt", (*PY, str(TOOLS / "docs.py"), "fmt", "--list"), info=True, static=True),
    # The documents changed after the last check of onsa-docs taken in (the trailer `Docs-Checked:`, X-9 U1).
    Step("docs-due", (*PY, str(TOOLS / "docs.py"), "due"), stage_args=True, static=True, parent=True),
    Step("pending", (*PY, str(TOOLS / "pending.py")), stage_args=True, gate_steps=True, static=True),
    # The ignores of the Rust tests whose reason names a work that is done or not in tasks/W/ (R-224).
    Step("ignores", (*PY, str(TOOLS / "ignores.py"), "stale"), stage_args=True, static=True),
    Step("diag-registry", (*PY, str(TOOLS / "diag_codes.py"), "--registry"), static=True),
    Step("diag-negatives", (*PY, str(TOOLS / "diag_codes.py"), "--negatives"), static=True),
    Step("gap-marks", (*PY, str(TOOLS / "gap_marks.py")), static=True, parent=True),
    Step("builtin-names", (*PY, str(TOOLS / "builtin_names.py")), static=True),
    # What a tool reads from another part of the repository, against that part (W4-18 U10b): the self-tests read none.
    Step("cross-check", (*PY, str(TOOLS / "crosscheck.py")), static=True),
    # Every member selected alone resolves the features of the libraries as the workspace: no second build of
    # the crates above them (X-22, the crate onsa_workspace_hack).
    Step("cargo-features", (*PY, str(TOOLS / "cargo_features.py")), static=True),
    Step("notices", (*PY, str(TOOLS / "notices.py"), "--check"), static=True,
         touches=("Cargo.lock", *notices.FIXED, "tools/notices.py", notices.OUTPUT)),
    # The cases of the evaluation order that tools/evalorder.py writes from its seeds, with the values of its oracle of §3.5 (W8-03 C1b):
    # as the seeds write them, so that no hand changes an expected value.
    Step("evalorder", (*PY, str(TOOLS / "evalorder.py"), "check"), static=True),
    # The test vectors of 3.3 / 3.4 (W2-01): regenerated byte for byte, the registry against the spec, the
    # cross-check recorded for this data.
    Step("vectors", (*PY, str(TOOLS / "vectors" / "gen.py"), "--check")),
    # The precision tables of std.math (D-12) against their fingerprint: the generator and the tables as made (no mpmath).
    Step("precision-tables", (*PY, str(TOOLS / "gen_precision_tables.py"), "--verify"), static=True),
    # The interpreter against the vectors (W2-02): one case per operation, `vectors-interp/<op>`.
    Step(
        "vectors-interp", (*VECTORS, "interp"), pendable=True, by_case_only=True, expect_internal=True, counts_rows=True
    ),
    Step("ignored-files", (*PY, str(TOOLS / "ignored_files.py"))),
    # The keywords of the lexer against the list of §2.2 (W3-02): one case per word, `keywords/<word>`.
    Step("keywords", (*PY, str(TOOLS / "keywords.py")), pendable=True, by_case_only=True),
    Step("gate-selftest", (*PY, str(TOOLS / "selftest.py")), slow=True, touches=("tools/",),
         touches_except=SELFTEST_UNREAD, picks=True, sweep=True),
    Step("golden", (*PY, str(TOOLS / "gate.py"), "--golden"), info=True),
    Step("spec-coverage", (*PY, str(TOOLS / "spec_sections.py"), "--list"), info=True),
    # The generated C (Q-07, W1-06): Clang and gcc-15 with -Wall -Wextra -Werror -pedantic and
    # conformance, the sanitizers, x86_64 under Rosetta, the public headers in C11, C99 and C++11.
    # A `-strict` item keeps the warnings its pair switches off for a known cause (the `off` of
    # the row in `onsa_tests::c::ITEMS`; none since W2-09): the list holds the strict one, the
    # pair always runs. A work check runs Clang alone; the sweeps run the others, the vectors of C
    # and the CST (199th session: in 972 work checks the four toolchains failed together, 4 times,
    # and the headers, the vectors of C and the CST never; a third of the work check's time).
    Step("c-clang", (*C_CHECK, "c-clang"), pendable=True, slow=True),
    Step("c-gcc", (*C_CHECK, "c-gcc"), pendable=True, slow=True, sweep=True, not_in_work=True),
    Step("c-sanitize", (*C_CHECK, "c-sanitize"), pendable=True, slow=True, sweep=True, not_in_work=True),
    Step("c-x86", (*C_CHECK, "c-x86"), pendable=True, slow=True, sweep=True, not_in_work=True),
    Step("c-header", (*C_CHECK, "c-header"), pendable=True, slow=True, sweep=True, not_in_work=True),
    Step("c-header-strict", (*C_CHECK, "c-header-strict"), pendable=True, slow=True, sweep=True, not_in_work=True),
    # The generated C against the vectors (W2-02), with every toolchain of the C checks:
    # one case per operation and toolchain, `vectors-c/<op>[<toolchain>]`.
    Step("vectors-c", (*VECTORS, "c"), pendable=True, by_case_only=True, counts_rows=True, slow=True, sweep=True,
         not_in_work=True),
    # The properties of `onsa fmt` on perturbed case sources (Q-03, W1-07): the
    # same program, idempotence, the comments on the line of their element
    # (R-70), the normal form.
    Step("fmt-props", (*PY, str(TOOLS / "fmt_props.py")), slow=True, narrows=FMT_TOOLS),
    # The CST gives the source back byte for byte (R-86, W3-01).
    Step("fmt-cst", (*PY, str(TOOLS / "fmt_props.py"), "--property", "cst"), slow=True, narrows=FMT_TOOLS,
         not_in_work=True),
]


def pendable(steps=None):
    return [s.name for s in (STEPS if steps is None else steps) if s.pendable and not s.info]


def by_case_only(steps=None):
    """The pendable items that may be listed only by case."""
    return [s.name for s in (STEPS if steps is None else steps) if s.pendable and not s.info and s.by_case_only]


def expect_internal(steps=None):
    """The pendable items whose case entries may say `expect = "internal"`."""
    return [s.name for s in (STEPS if steps is None else steps) if s.pendable and not s.info and s.expect_internal]


def counts_rows(steps=None):
    """The pendable items whose case entries must say `rows = N`."""
    return [s.name for s in (STEPS if steps is None else steps) if s.pendable and not s.info and s.counts_rows]


def static_names(steps=None):
    """The static items (`--only static`)."""
    return [s.name for s in (STEPS if steps is None else steps) if s.static]
