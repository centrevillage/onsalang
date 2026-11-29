#!/usr/bin/env python3
"""Self-tests of tools/evalorder.py (tools/selftest.py runs every self-test): the oracle on forms whose order §3.5 states, the marks of the
panics, the model of the windows, the files.

Alone: python3 -B tools/test_evalorder.py
"""
import re
import sys
import tempfile
import unittest
from unittest import mock
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import evalorder as eo  # noqa: E402
import repo  # noqa: E402
from selftest_support import quiet_out  # noqa: E402

XS = lambda e, uid=1: ("pl", "xs", [("i", e, uid)])  # noqa: E731
WS = lambda i, *fields: ("pl", "ws", [("i", i, 1)] + [("f", f) for f in fields])  # noqa: E731
KMOD = ("mod", ("v", "k"), 3)


def case(*stmts):
    return {"stmts": list(stmts), "kind": "test", "style": "val", "pos": "x", "i": 0}


def end(*stmts):
    r = eo.Run()
    r.run(list(stmts))
    return r.st


class Oracle(unittest.TestCase):
    def test_right_hand_side_before_the_place(self):  # §3.5: `ys[next(inout k)] = next(inout k)`
        st = end(("asg", XS(("next",)), ("next",)))
        self.assertEqual((st["xs"], st["k"]), ([10, 20, 1, 40], 2))

    def test_arguments_in_order_before_the_call(self):  # the place is read where the argument stands, `next` writes `k` after it
        st = end(("let", "u", ("wr", "set_to", XS(KMOD), ("next",))))
        self.assertEqual((st["xs"], st["k"], st["u"]), ([1, 20, 30, 40], 1, 1))

    def test_first_panic_in_the_order(self):
        boom = ("boom", 3, 7)
        self.assertEqual(eo.expect(case(("asg", XS(("nine",), 5), boom))), ("panic", 7))  # `xs[i] = f()`: `f`
        self.assertEqual(eo.expect(case(("asg", XS(("nine",), 5), ("n", 1)))), ("panic", 5))
        grid = ("pl", "g", [("i", ("nine",), 1), ("i", ("div", ("n", 7), ("zero",), 9), 2)])  # `g[i][1 / z]`: the range of `i`
        self.assertEqual(eo.expect(case(("let", "u", ("rd", grid)))), ("panic", 1))
        self.assertEqual(eo.expect(case(("let", "u", ("add", ("n", 1), boom)))), ("panic", 7))

    def test_short_circuit_and_exit(self):
        c = ("and", ("gt", ("n", 1), 5), ("gt", ("tick", 3), 0))
        self.assertEqual(end(("let", "u", ("ifc", c)))["log"], 0)
        c = case(("let", "u", ("ex", "ret", -1)), ("asg", ("pl", "t", []), ("n", 5)))  # `return` skips the rest
        self.assertEqual(eo.expect(c), ("val", eo.fold(eo.init())))

    def test_loop_exits(self):
        body = [("asg", ("pl", "t", []), ("add", ("v", "t"), ("n", 1))), ("let", "u", ("ex", "cnt", -1))]
        self.assertEqual(end(("loop", 3, body))["t"], 3)  # `continue` ends the pass, not the loop
        self.assertEqual(end(("loop", 3, [("let", "u", ("ex", "brk", -1))] + body))["t"], 0)

    def test_binding_is_a_value(self):  # §5.4: a local is not the origin of a borrow, a Copy binding keeps the value it had
        st = end(("alias", "q", XS(("n", 0))), ("asg", XS(("n", 0)), ("n", 99)), ("asg", ("pl", "t", []), ("rd", ("pl", "q", []))))
        self.assertEqual((st["t"], st["xs"][0]), (10, 99))


class OracleExt(unittest.TestCase):  # the forms of the positions of `EXT`
    RK = ("pl", "r", [("f", "k")])

    def test_match_binds_the_payload_when_the_arm_is_chosen(self):  # §5.4: a Copy binding keeps the value it had; the arm writes the place it was bound from
        es = ("pl", "r", [("f", "es"), ("i", ("n", 1), 1)])
        arms = [("n", 0), ("add", ("v", "m2"), ("wr", "set_e", es, ("n", 9))), ("n", 0)]
        r = eo.Run(True)
        self.assertEqual(r.ev(("mt", ("rdagg", es), ("m1", "m2"), [("v", "m1")] + arms[1:])), 11)  # `B(2)`: 2 + 9
        self.assertEqual(r.st["r"]["es"][1], (1, 9))

    def test_source_of_a_for_is_read_once(self):  # `for s in g[next3(inout k)]` reads the row g[1] and calls `next3` once
        r = eo.Run(True)
        r.run([("var", "n", 0), ("each", ("pl", "g", [("i", ("next3",), 1)]), [("asg", ("pl", "n", []), ("add", ("v", "n"), ("v", "s")))])])
        self.assertEqual((r.st["n"], r.st["k"]), (15, 1))

    def test_a_write_in_a_block_comes_after_the_operand_before_it(self):  # `xs[k] + { k = 9; 1 }`: `k` is read first; the other way round `k` is 9 and the index is out of range
        xk, w = ("rd", ("pl", "xs", [("i", ("rd", ("pl", "k", [])), 1)])), ("blk", [("asg", ("pl", "k", []), ("n", 9))], ("n", 1))
        self.assertEqual(end(("let", "u", ("add", xk, w)))["u"], 11)
        self.assertEqual(eo.expect(case(("let", "u", ("add", w, xk)))), ("panic", 1))

    def test_deep_place_and_callee_of_the_root(self):
        deep = ("pl", "r", [("f", "ws"), ("i", ("vnext", "vbump"), 1), ("f", "ps"), ("i", ("n", 2), 2), ("f", "a")])
        r = eo.Run(True)
        r.run([("asg", deep, ("n", 99))])
        self.assertEqual((r.st["r"]["ws"][1]["ps"][2]["a"], r.st["r"]["k"]), (99, 1))
        self.assertTrue(eo.fold(eo.init(True)) != eo.fold(eo.init(False)))


class OracleStmt(unittest.TestCase):  # W8-03 C1y: the call that writes is a statement of the block that stands after the read
    K = ("pl", "k", [])
    BUMP = [("call", ("bump", K))]

    def test_read_before_a_block_that_writes_it(self):  # `k + { bump(inout k); 1 }`: `k` is read first, the block writes it
        st = end(("let", "u", ("add", ("v", "k"), ("blk", self.BUMP, ("n", 1)))))
        self.assertEqual((st["u"], st["k"]), (1, 1))
        st = end(("let", "u", ("add", ("blk", self.BUMP, ("n", 1)), ("v", "k"))))  # the other way round it reads the new value
        self.assertEqual(st["u"], 2)

    def test_let_and_assignment_of_a_call(self):  # `{ let w = next(inout k); w }`, `{ w = next(inout k); w }`
        blk = lambda s: ("blk", [s], ("v", "w"))  # noqa: E731
        for stmt in (("let", "w", ("nextp", self.K)), ("asg", ("pl", "w", []), ("nextp", self.K))):
            self.assertEqual(end(("var", "w", 0), ("let", "u", ("add", ("v", "k"), blk(stmt))))["u"], 1)

    def test_tuple_and_condition(self):
        st = end(("let", "v", ("tup", [("v", "k"), ("blk", self.BUMP, ("n", 4))])), ("obs2", "v", "tup"))
        self.assertEqual(st["t"], 4)  # (0 % 1000) * 100 + 4
        st = end(("let", "u", ("ifc", ("gt", ("v", "k"), ("blk", self.BUMP, ("n", 0))))))  # `k > { .. }`: 0 > 0
        self.assertEqual(st["u"], 0)
        self.assertEqual(eo.pc(("gt", ("v", "k"), ("blk", self.BUMP, ("n", 0)))).split(" ", 2)[:2], ["k", ">"])

    def test_exit_and_panic_order(self):  # the left operand panics before the block that returns, and the exit is taken when the left one is in range
        ret = ("blk", [("ifx", "ret", 1)] + self.BUMP, ("n", 3))
        self.assertEqual(eo.expect(case(("let", "u", ("add", ("rd", XS(("nine",), 5)), ret)))), ("panic", 5))
        self.assertEqual(eo.expect(case(("let", "u", ("add", ("rd", XS(("n", 1))), ret)))), ("val", eo.fold(eo.init())))  # `if k < 1 { return }` is before the write

    def test_made_apart_panics_after_the_left_one(self):
        t = ("blk", [("let", "w", ("tup", [("mkp", ("div", ("n", 7), ("zero",), 8)), ("n", 1)]))], ("tf", "w", 1))
        self.assertEqual(eo.expect(case(("let", "u", ("add", ("rd", XS(("nine",), 5)), t)))), ("panic", 5))
        self.assertEqual(eo.expect(case(("let", "u", ("add", ("rd", XS(("n", 1))), t)))), ("panic", 8))
        self.assertEqual(eo.strip(eo.pe(("bump", XS(("n", 1))))), "bump(inout xs[1])")


class Model(unittest.TestCase):
    def test_windows_of_the_new_forms(self):
        deep = lambda i: ("pl", "r", [("f", "ws"), ("i", i, 1), ("f", "m")])  # noqa: E731
        self.assertFalse(eo.legal(case(("let", "u", ("rd", deep(("vnext", "vnext")))))))  # `r.ws[vnext(inout r)]`: the index writes its base
        self.assertTrue(eo.legal(case(("let", "u", ("rd", XS(("vnext", "vnext")))))))
        self.assertFalse(eo.legal(case(("let", "u", ("peek", XS(("boom", 1, 5)))))))  # `peek(inout log, xs[boom(inout log, 1)])`
        k = ("v", "k")
        self.assertFalse(eo.legal(case(("let", "u", ("apl", "first", ("slit", ("next",), ("n", 1)), k)))))  # `k` is held while the literal writes it
        src, body = ("pl", "g", [("i", ("mod", k, 3), 1)]), ("asg", ("pl", "k", []), ("n", 1))
        self.assertFalse(eo.legal(case(("each", src, [body]))))  # the body writes what the index of the source reads
        self.assertFalse(eo.legal(case(("each", src, [("asg", ("pl", "g", [("i", ("n", 0), 2), ("i", ("n", 0), 3)]), ("n", 1))]))))  # E0715
        self.assertTrue(eo.legal(case(("each", src, [("asg", ("pl", "t", []), ("n", 1))]))))

    def test_windows(self):
        mix = lambda *a: case(("let", "u", ("mix",) + a))  # noqa: E731
        self.assertFalse(eo.legal(mix(("next",), ("v", "k"), ("n", 1))))  # `k` changed in another argument while it is borrowed
        self.assertFalse(eo.legal(mix(("v", "k"), ("next",), ("n", 1))))
        self.assertTrue(eo.legal(mix(("rd", XS(("n", 0))), ("tick", 1), ("n", 1))))
        index = lambda e: case(("let", "u", ("rd", ("pl", "ws", [("i", ("n", 0), 1), ("f", "ps"), ("i", e, 2)]))))  # noqa: E731
        self.assertTrue(eo.legal(index(("wr", "set_to", WS(("n", 0), "m"), ("n", 1)))))  # another field of the element: S-1275 does not bite
        self.assertFalse(eo.legal(index(("wr", "set_wm", WS(("n", 0)), ("n", 1)))))
        planar = ("wr", "put2", ("planar", [("pl", "xs", []), XS(("n", 0))]), ("n", 1))
        self.assertFalse(eo.legal(case(("let", "u", planar))))  # the two places overlap


class Files(unittest.TestCase):
    def test_marks(self):
        self.assertEqual(eo.strip("a \x011\x02b \x017\x02c", 7, "n"), 'a b c //~ PANIC "n" @5')
        self.assertEqual(eo.strip("a \x011\x02b"), "a b")

    def test_lines_of_the_first_panics(self):  # the steps of C name the line of each first panic (`AT`), a `boom` the line of its `panic`
        text = 'x = 1\n// a { panic_line = \x04 }\n// b { panic_line = \x05 }\n// c { panic_line = \x04 }\ny\x03 / z\n  panic("boom")\nw\x03'
        self.assertEqual(eo.lines_at(text), 'x = 1\n// a { panic_line = 5 }\n// b { panic_line = 6 }\n// c { panic_line = 7 }\ny / z\n  panic("boom")\nw')
        for pos in ("operand", "index", "alias", "while"):
            lines = eo.build(pos, 106, 15, True).split("\n")
            got = [(m, int(n)) for m, n in (re.findall(r'panic_message = "([^"]+)", panic_line = (\d+)', "\n".join(lines)))]
            self.assertTrue(got, pos)
            for m, n in got:  # the line holds a form of that kind
                form = {"division by zero": "/ zero()", "index out of range": "nine()]", "boom": 'panic("boom")', "slice out of range": ".slice("}[m]
                self.assertIn(form, lines[n - 1], (pos, m, n))

    def test_stmt_cases_and_extra_seeds(self):  # the position `stmt` has the forms of its statements; the seeds of the sweeps are placed as files
        kinds = {n[0] for i in range(60) for n in eo.nodes(eo.make_case("stmt", 29, i)["stmts"])}
        self.assertLessEqual({"call", "bump", "ifx", "tf", "obs2", "nextp", "mt"}, kinds)
        self.assertEqual(len(eo.place_files()), 2 * len(eo.PLACED) + len(eo.EXTRA))
        self.assertTrue(all(pos in eo.POSITIONS and n > 0 for pos, _, n in eo.EXTRA))

    def test_sweep_next(self):  # `sweep --next` gives `run_cases.py` the flag, without it not
        for flag in (False, True):
            with tempfile.TemporaryDirectory() as tmp, mock.patch.object(eo.subprocess, "run") as run:
                run.return_value = mock.Mock(stdout="ok a\n", stderr="", returncode=0)
                quiet_out(eo.main, ["sweep", "--bin", "b", "--work", tmp, "--seeds", "1:2", "--count", "2", "--pos", "stmt"] + ["--next"] * flag)
                self.assertEqual("--next" in run.call_args[0][0], flag)

    def test_cases_are_of_their_names(self):
        for pos in eo.POSITIONS:
            self.assertEqual(eo.make_case(pos, 1, 3), eo.make_case(pos, 1, 3))
            for host in (False, True):
                text = eo.build(pos, 2, 3, host)
                self.assertIn(f"// evalorder: {pos} 2 3", text.replace("# ", ""))
                self.assertNotIn("\x01", text)

    def test_help(self):  # rules/tools.md 9.4
        for name, c in eo.COMMANDS.items():
            for text in (c.purpose, c.when, c.example):
                self.assertTrue(text.strip() and "\n" not in text, text)
            self.assertEqual([r for r in c.roles if r not in repo.ROLES], [])
            self.assertRegex(c.example, rf"^evalorder\.py {name}( |$)")
            code, lines = quiet_out(eo.main, ["help", name])
            self.assertEqual(code, 0)
            self.assertIn(f"  例:   {c.example}", lines)


if __name__ == "__main__":
    unittest.main()
