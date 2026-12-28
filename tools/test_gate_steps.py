#!/usr/bin/env python3
"""Self-tests of tools/gate_steps.py (tools/selftest.py runs every self-test).

Alone: python3 -B tools/test_gate_steps.py
"""
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gate  # noqa: E402
import gate_steps  # noqa: E402
import pending  # noqa: E402


class RealSteps(unittest.TestCase):
    # the C items against the rows of onsa_tests::c::ITEMS (W1-06) are the cross-check item's (tools/crosscheck.py)
    @staticmethod
    def c_items():
        return [s.name for s in gate_steps.STEPS if s.argv[: len(gate_steps.C_CHECK)] == gate_steps.C_CHECK]
    def test_required_items(self):
        names = [s.name for s in gate_steps.STEPS]
        self.assertEqual(len(names), len(set(names)))
        required = (
            "fmt", "clippy", "test", "spec-examples", "spec-sections", "pending", "gate-selftest", "golden",
            "diag-registry", "diag-negatives", "gap-marks", "builtin-names", "ignored-files", "fuzz",
            "fmt-props", "vectors", "ignores", "default-inits", "docs", "docs-fmt", "cargo-features", "evalorder",
        )  # fmt: skip
        for r in required + ("spec-coverage",):
            self.assertIn(r, names)
        by_name = {s.name: s for s in gate_steps.STEPS}
        self.assertTrue(by_name["golden"].info)
        # every test binary runs, the ones after a failing one too (X9-70)
        self.assertEqual(by_name["test"].argv, (*gate_steps.PY, str(gate_steps.TOOLS / "tests.py")))
        self.assertTrue(by_name["spec-coverage"].info)
        # the convergence of the fix candidates fails on a cycle or the limit, a known one listed by case (S-475)
        fix_loop = by_name["fix-loop"]
        self.assertTrue(not fix_loop.info and fix_loop.pendable and fix_loop.by_case_only and fix_loop.slow)
        self.assertFalse(by_name["spec-sections"].info)
        # the documents (X-2 DT-5): the checks fail the gate; the lines `fmt` would break are only shown (DT-4, DF-8)
        self.assertTrue(by_name["docs"].static and not by_name["docs"].info)
        self.assertEqual(by_name["docs"].argv[-2:], (str(gate_steps.TOOLS / "docs.py"), "check"))
        self.assertTrue(by_name["docs-fmt"].info and by_name["docs-fmt"].static and not by_name["docs-fmt"].pendable)
        self.assertEqual(by_name["docs-fmt"].argv[-3:], (str(gate_steps.TOOLS / "docs.py"), "fmt", "--list"))
        self.assertTrue(by_name["pending"].stage_args and by_name["pending"].gate_steps)
        # the ignores of the Rust tests: light, so also in `--quick`, and failing at a stage end like the list (R-224)
        self.assertTrue(by_name["ignores"].stage_args and not by_name["ignores"].pendable)
        self.assertFalse(by_name["fmt-props"].pendable)
        # `--quick` leaves out the fuzzing, the self-test, the C and the fmt properties (2026-10-08)
        slow = ["save-base", "heavy", "web", "fuzz", "fuzz-deep", "fix-loop", "gate-selftest"] + self.c_items() + ["vectors-c", "fmt-props", "fmt-cst"]
        self.assertEqual([s.name for s in gate_steps.STEPS if s.slow], slow)
        # the deep fuzzing runs only at a stage end (W3-03)
        self.assertEqual([s.name for s in gate_steps.STEPS if s.stage_end_only], ["fuzz-deep"])
        # a work check runs Clang alone of the C checks (199th session)
        self.assertEqual([s.name for s in gate_steps.STEPS if s.not_in_work],
                         ["heavy"] + [c for c in self.c_items() if c != "c-clang"] + ["vectors-c", "fmt-cst"])
        # the only items that may be listed: the fix loop (S-475, by case only), the test vectors against the
        # interpreter and the C (W2-02, by case only), the keywords (W3-02, by case only) and the C checks (W1-06)
        self.assertEqual(gate_steps.pendable(),
                         ["fix-loop", "vectors-interp", "keywords"] + self.c_items() + ["vectors-c"])
        self.assertEqual(gate_steps.by_case_only(), ["fix-loop", "vectors-interp", "keywords", "vectors-c"])
        vectors = [s for s in gate_steps.STEPS if s.argv[: len(gate_steps.VECTORS)] == gate_steps.VECTORS]
        self.assertEqual([(s.name, s.argv[len(gate_steps.VECTORS) :]) for s in vectors],
                         [("vectors-interp", ("interp",)), ("vectors-c", ("c",))])  # fmt: skip
        self.assertTrue(all(s.by_case_only for s in vectors))
        for n in names:
            self.assertRegex(n, pending.TARGET_FORMS["gate"])
            self.assertNotIn("/", n)

    def test_the_forms_of_the_items(self):
        # X-1 U2: the attributes behind the work check, the sweep and `--only`
        steps = gate_steps.STEPS
        self.assertEqual(sorted(gate_steps.static_names()), sorted(
            ["pending", "ignores", "gap-marks", "diag-registry", "diag-negatives", "builtin-names", "spec-examples",
             "spec-sections", "default-inits", "docs", "docs-fmt", "docs-due", "cargo-features", "cross-check", "evalorder",
             "precision-tables", "notices"]))  # fmt: skip
        self.assertEqual({s.name: s.narrows for s in steps if s.narrows},
                         {"fuzz": ("tools/fuzz.py", "tools/batch.py", "tools/narrowing.py"),
                          **{n: ("tools/fmt_props.py", "tools/batch.py", "tools/narrowing.py")
                             for n in ("fmt-props", "fmt-cst")}})  # fmt: skip
        for s in steps:
            for p in s.narrows:
                self.assertTrue((gate.TOOLS / Path(p).relative_to("tools")).is_file(), p)
        self.assertEqual({s.name: s.touches for s in steps if s.touches},
                         {"heavy": ("crates/", "std/", "runtime/", "tests/", "Cargo.toml", "Cargo.lock",
                                    "rust-toolchain.toml", "tools/heavy.py"), "gate-selftest": ("tools/",),
                          "notices": ("Cargo.lock", "std/math/NOTICE", "runtime/third_party/clap/LICENSE",
                                      "tools/rust-library.txt", "tools/notices.py", "THIRD-PARTY-NOTICES.txt")})
        # the self-test is not run by a diff of the table of the allowed names alone (X-1 U10)
        self.assertEqual({s.name: s.touches_except for s in steps if s.touches_except},
                         {"heavy": ("crates/onsa_lsp/", "crates/onsa_web/", "crates/onsa_backend_js/",
                                    "crates/onsa_backend_wasm/"),
                          "gate-selftest": ("tools/builtin_names.toml",)})  # fmt: skip
        # every shard of an item comes in a cycle of the sweeps, as often as the others
        for k in [s.shards for s in steps if s.shards]:
            self.assertEqual(gate_steps.SHARDS % k, 0)
        # the items of ALTERNATE are sweep items, in sweeps of a cycle; c-x86 or c-header-strict in each (X-35)
        self.assertTrue(set(gate_steps.ALTERNATE) <= {s.name for s in steps if s.sweep})
        self.assertTrue(all(0 <= k < gate_steps.SHARDS for ks in gate_steps.ALTERNATE.values() for k in ks))
        self.assertEqual(sorted(gate_steps.ALTERNATE["c-x86"] + gate_steps.ALTERNATE["c-header-strict"]),
                         list(range(gate_steps.SHARDS)))
        for s in steps:
            for p in s.touches_except:
                if not p.startswith("tools/"):
                    continue
                self.assertTrue((gate.TOOLS / Path(p).relative_to("tools")).is_file(), p)
        self.assertEqual([s.name for s in steps if s.parent], ["docs-due", "gap-marks"])
        # the documents changed after the last docs check (X-9 U1): `--stage-end` makes it fail
        due = next(s for s in steps if s.name == "docs-due")
        self.assertEqual(due.argv[-2:], (str(gate_steps.TOOLS / "docs.py"), "due"))
        self.assertTrue(due.stage_args and not due.pendable and not due.slow)
        sweep = [s.name for s in steps if gate._in_form(s, gate.Form(sweep=(0, 4)), None)]
        self.assertEqual(sweep[0], "save-base")
        self.assertEqual(sorted(sweep), sorted(["save-base", "heavy", "gate-selftest", "fuzz", "fmt-props", "fmt-cst"]
                                               + [c for c in self.c_items() if c != "c-clang"] + ["vectors-c"]
                                               + gate_steps.static_names()))  # fmt: skip
        for form in (gate.Form(), gate.Form(works=("W3-07",)), gate.Form(stage_end="W3"), gate.Form(quick=True)):
            left = ["save-base"] if form.stage_end else ["save-base", "web"]
            self.assertEqual([s.name for s in steps if not gate._in_form(s, form, None)], left)
        # the narrowed runs keep the cap of the tools: the gate holds no copy of it
        self.assertFalse(hasattr(gate_steps, "CODE_CAP"))
        self.assertEqual(gate_steps.PARENT, 3)

    def test_stage_and_sweeps(self):
        for numbers in ((1,), ()):
            step = gate_steps.Step("a", (), stage_and_sweeps=numbers)

            def runs(form):
                named = form.names([step])
                return gate._in_form(step, form, named) and gate._skipped(step, None, form, named) is None

            self.assertEqual([i for i in range(4) if runs(gate.Form(sweep=(i, 4)))], list(numbers))
            self.assertTrue(runs(gate.Form(stage_end="M7")))
            self.assertTrue(runs(gate.Form(only=("a",))))
            self.assertFalse(runs(gate.Form(works=("M7-01",))))
            self.assertFalse(runs(gate.Form()))


if __name__ == "__main__":
    unittest.main(verbosity=1)
