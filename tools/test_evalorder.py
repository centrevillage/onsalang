#!/usr/bin/env python3
"""Self-tests of tools/evalorder.py (tools/selftest.py runs every self-test): the oracle on forms whose order §3.5 states, the marks of the
panics, the model of the windows, the files.

Alone: python3 -B tools/test_evalorder.py
"""
import re
import sys
import unittest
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
    def test_place_before_the_right_hand_side(self):  # §3.5: `ys[next(inout k)] = next(inout k)`
        st = end(("asg", XS(("next",)), ("next",)))
        self.assertEqual((st["xs"], st["k"]), ([10, 2, 30, 40], 2))

    def test_assignment_keeps_the_index_across_a_write(self):
        st = end(("asg", XS(KMOD), ("next",)))
        self.assertEqual((st["xs"], st["k"]), ([1, 20, 30, 40], 1))

    def test_arguments_in_order_before_the_call(self):  # the place is read where the argument stands, `next` writes `k` after it
        st = end(("let", "u", ("wr", "set_to", XS(KMOD), ("next",))))
        self.assertEqual((st["xs"], st["k"], st["u"]), ([1, 20, 30, 40], 1, 1))

    def test_first_panic_in_the_order(self):
        boom = ("boom", 3, 7)
        self.assertEqual(eo.expect(case(("asg", XS(("nine",), 5), boom))), ("panic", 5))  # `xs[i] = f()`: `i`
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


class OracleNest(unittest.TestCase):  # W8-03 C4t: a literal that is taken apart, a block that wraps a value, the order-dependent pairs
    def test_literal_taken_apart_evaluates_every_element_in_order(self):  # `(tick(7), tick(8)).0`: the value is the first element, the log has both, 7 then 8
        st = end(("let", "u", ("proj", ("tup", [("tick", 7), ("tick", 8)]), 0)))
        self.assertEqual((st["u"], st["log"]), (7, 78))
        st = end(("let", "u", ("proj", ("slit", ("tick", 7), ("tick", 8)), "b")))  # `(P { a: tick(7), b: tick(8) }).b`
        self.assertEqual((st["u"], st["log"]), (8, 78))
        st = end(("let", "u", ("proj", ("arr", [("tick", 4), ("tick", 5), ("tick", 6)]), 2)))  # `[tick(4), tick(5), tick(6)][2]`
        self.assertEqual((st["u"], st["log"]), (6, 456))
        self.assertEqual(eo.pe(("proj", ("tup", [("n", 1), ("n", 2)]), 1)), "(1, 2).1")
        self.assertEqual(eo.pe(("proj", ("slit", ("n", 1), ("n", 2)), "a")), "(P { a: 1, b: 2 }).a")
        self.assertEqual(eo.pe(("proj", ("arr", [("n", 1), ("n", 2), ("n", 3)]), 0)), "[1, 2, 3][0]")
        boom = ("boom", 3, 7)  # the first element that panics is reported, not the one that is taken
        self.assertEqual(eo.expect(case(("let", "u", ("proj", ("tup", [("n", 1), ("add", boom, ("rd", XS(("nine",), 5)))]), 0)))), ("panic", 7))
        self.assertEqual(eo.expect(case(("let", "u", ("proj", ("tup", [("rd", XS(("nine",), 5)), boom]), 1)))), ("panic", 5))

    def test_statements_of_a_wrapped_value(self):  # `({ bump(inout xs[1]); for _ in 0 ..< 2 { bump(inout xs[1]) }; let _ = tick(inout log, 3); if k > 0 { .. } else { xs[0] = 7 }; xs[1] })`
        bump = ("call", ("bump", XS(("n", 1))))
        stmts = [bump, ("loop", 2, [bump]), ("disc", ("tick", 3)), ("ife", ("gt", ("v", "k"), 0), [("asg", XS(("n", 3)), ("n", 1))], [("asg", XS(("n", 0)), ("n", 7))]),
                 ("call", ("wr", "put_a", ("pl", "ps", [("i", ("n", 2), 1)]), ("n", 55)))]
        r = eo.Run()
        self.assertEqual(r.ev(("blk", stmts, ("rd", XS(("n", 1))))), 23)  # 20 + 1 + 2
        self.assertEqual((r.st["log"], r.st["xs"], r.st["ps"][2]["a"]), (3, [7, 23, 30, 40], 55))
        text = eo.strip(eo.ps(("let", "u", ("add", ("v", "k"), ("blk", stmts, ("rd", XS(("n", 1)))))), 2))
        self.assertEqual(text.split("\n")[0], "  let u = k + ({")
        self.assertIn("    for _ in 0 ..< 2 {\n      bump(inout xs[1])\n    }\n    let _ = tick(inout log, 3)\n", text)  # the statements are one level in, the loop body two
        self.assertEqual(text.split("\n")[-3:], ["    xs[1]", "  })", ""])

    def test_a_block_in_a_block_prints_at_its_own_level(self):  # the line of the value of the outer block is not moved by what the statements before it printed
        inner = ("blk", [("ife", ("gt", ("v", "k"), 0), [("asg", XS(("n", 0)), ("n", 1))], [("asg", XS(("n", 0)), ("n", 2))])], ("n", 3))
        text = eo.ps(("let", "u", ("blk", [("asg", XS(("n", 1)), inner), ("loop", 2, [("asg", XS(("n", 2)), ("n", 4))])], ("v", "k"))), 2)
        self.assertEqual(text.split("\n")[-3:], ["    k", "  }", ""])

    def test_the_generator_wraps_by_the_chance_and_never_without_it(self):
        import random
        g = eo.G(random.Random("w"), False, [], False, False, 1.0)
        e = g.val(2)
        self.assertEqual(e[0], "blk")  # a chance of 1 wraps the value that stands at depth 2
        self.assertEqual(g.val(0)[0] != "blk", True)  # a leaf at depth 0 is not wrapped (the statements need a depth to stand in)
        kinds = {x[0] for i in range(40) for n in eo.nodes(eo.make_case("operand_w", 1, i)["stmts"]) if n[0] == "blk" for x in n[1]}
        self.assertLessEqual({"asg", "call", "ife", "loop", "disc"} - kinds, set())  # the statements of a block of the axis
        plain = {x[0] for i in range(40) for n in eo.nodes(eo.make_case("operand", 1, i)["stmts"]) if n[0] == "blk" for x in n[1]}
        self.assertEqual(plain, {"asg"})  # without the axis a block has only assignments
        for pos in eo.WRAPPED:  # a block of the axis never has an `inout` window that sema rejects, by the coarse model
            self.assertTrue(all(eo.legal(eo.make_case(pos, 3, i)) for i in range(6)), pos)

    def test_nest_goes_deeper_than_the_other_positions_and_stays_small(self):
        def depth(x):
            if isinstance(x, list):
                return max([depth(y) for y in x] + [0])
            if isinstance(x, tuple) and x and isinstance(x[0], str):
                return max([depth(y) for y in x[1:]] + [0]) + (x[0] in ("add", "mix", "wr", "bor", "blk", "if", "mt", "apl", "proj", "mod"))
            return 0
        deepest = lambda pos: max(depth(eo.make_case(pos, 1, i)["stmts"]) for i in range(40))  # noqa: E731
        self.assertGreaterEqual(deepest("nest"), 6)
        self.assertGreater(deepest("nest"), deepest("operand"))
        self.assertLess(max(sum(1 for _ in eo.nodes(eo.make_case("nest", 1, i)["stmts"])) for i in range(40)), 400)  # the budget keeps the text small
        self.assertTrue({"proj", "mt", "apl", "peek"} <= {n[0] for i in range(60) for n in eo.nodes(eo.make_case("nest", 1, i)["stmts"])})  # the forms of every position

    def test_pairs_whose_order_matters(self):  # `sens`: siblings, one of which writes what the other reads or writes
        k, bump = ("v", "k"), ("call", ("bump", ("pl", "k", [])))
        self.assertEqual(eo.sens(case(("let", "u", ("add", k, ("blk", [bump], ("n", 1)))))), 1)  # `k + { bump(inout k); 1 }`
        self.assertEqual(eo.sens(case(("let", "u", ("add", ("blk", [bump], ("n", 1)), k)))), 1)  # the other way round
        self.assertEqual(eo.sens(case(("let", "u", ("add", ("n", 1), ("n", 2))))), 0)  # two constants
        self.assertEqual(eo.sens(case(("let", "u", ("add", ("tick", 1), ("tick", 2))))), 1)  # two calls that log: the log shows the order
        self.assertEqual(eo.sens(case(("let", "u", ("add", ("tick", 1), ("rd", XS(("n", 1))))))), 0)  # a write of `log` and a read of `xs`
        self.assertEqual(eo.sens(case(("let", "u", ("add", ("rd", XS(("nine",), 1)), ("boom", 2, 3))))), 1)  # two forms that may panic: the first one is reported
        arms = ("if", ("gt", k, 0), ("tick", 1), ("tick", 2))
        self.assertEqual(eo.sens(case(("let", "u", arms))), 0)  # one arm is taken: the arms are not siblings, the condition reads `k` and the arms write `log`
        stmts = [bump, ("asg", ("pl", "k", []), ("n", 5))]  # two statements that write `k`
        self.assertEqual(eo.sens(case(*stmts)), 1)


class OracleView(unittest.TestCase):  # W8-03 C4b3t: a read through a view (a slice, a block, an `if`, a `match`) is a read of the place it was made of, at the point where it stands
    XSP, GP, PSP, K = ("pl", "xs", []), ("pl", "g", []), ("pl", "ps", []), ("pl", "k", [])
    bp = lambda s, pl: ("bp", pl)  # noqa: E731
    sl = lambda s, b, lo, hi, uid=1, bad=False: ("bsl", b, ("n", lo), ("n", hi), uid, bad)  # noqa: E731
    ix = lambda s, e, uid=2: ("i", e if isinstance(e, tuple) else ("n", e), uid)  # noqa: E731
    gi = lambda s, i, uid=4: ("pl", "g", [("i", ("n", i), uid)])  # noqa: E731
    asg = lambda s, pl, e: ("asg", pl, e)  # noqa: E731

    def test_projection_is_read_before_the_sibling_writes_its_place(self):  # `[g.slice(0, 2)[0][({ k = 2; 1 }) % 2], ({ g[0] = [9, 8, 7]; 3 })]`: the element g[0][1] is 2, read first (§3.5, R-544)
        idx = ("mod", ("blk", [self.asg(self.K, ("n", 2))], ("n", 1)), 2)
        a = ("brd", self.sl(self.bp(self.GP), 0, 2), [self.ix(0), self.ix(idx, 3)])
        b = ("blk", [self.asg(self.gi(0), ("arr", [("n", 9), ("n", 8), ("n", 7)]))], ("n", 3))
        r = eo.Run()
        self.assertEqual(r.ev(("arr", [a, b])), [2, 3])
        self.assertEqual((r.st["k"], r.st["g"][0]), (2, [9, 8, 7]))
        r = eo.Run()  # the other way round the block comes first and the projection sees the new row: 8
        self.assertEqual(r.ev(("arr", [b, a])), [3, 8])

    def test_field_after_the_projection(self):  # `ps.slice(0, 2)[1].a` is 3; a sibling writes `ps[1].a = 99` after it
        a = ("brd", self.sl(self.bp(self.PSP), 0, 2), [self.ix(1), ("f", "a")])
        b = ("blk", [self.asg(("pl", "ps", [("i", ("n", 1), 5), ("f", "a")]), ("n", 99))], ("n", 3))
        r = eo.Run()
        self.assertEqual((r.ev(("arr", [a, b])), r.st["ps"][1]["a"]), ([3, 3], 99))

    def test_slice_of_a_slice_and_the_window(self):  # `xs.slice(1, 4).slice(1, 3)[0]` is xs[2]; the range and the index are of the window, not of the array
        inner = self.sl(self.bp(self.XSP), 1, 4, 7)
        window = lambda lo, hi, i: ("brd", ("bsl", inner, ("n", lo), ("n", hi), 9, False), [self.ix(i)])  # noqa: E731
        r = eo.Run()
        self.assertEqual((r.ev(window(1, 3, 0)), r.ev(window(1, 3, 1))), (30, 40))
        self.assertEqual(eo.expect(case(("let", "u", window(1, 4, 0)))), ("panic", 9))  # 4 is past the end of the window of 3
        self.assertEqual(eo.expect(case(("let", "u", window(1, 3, 2)))), ("panic", 2))  # the index 2 is past the end of the window of 2
        self.assertEqual(eo.expect(case(("let", "u", ("brd", self.sl(self.bp(self.XSP), 3, 5, 7), [self.ix(0)])))), ("panic", 7))  # xs has 4

    def test_if_takes_one_arm_and_block_runs_first(self):  # `(if k > 0 { xs.slice(0, 2) } else { g[1].slice(1, 3) })[1]`
        arms = ("bif", ("gt", ("v", "k"), 0), self.sl(self.bp(self.XSP), 0, 2), ("bsl", self.bp(self.gi(1)), ("add", ("n", 1), ("mod", ("tick", 5), 1)), ("n", 3), 8, False))
        e = ("brd", arms, [self.ix(1)])
        r = eo.Run()
        self.assertEqual((r.ev(e), r.st["log"]), (6, 5))  # k = 0: g[1][2], and only the arm taken has run its bound
        r = eo.Run()
        r.st["k"] = 1
        self.assertEqual((r.ev(e), r.st["log"]), (20, 0))
        blk = ("bblk", [self.asg(self.K, ("n", 1))], arms)  # `({ k = 1; (if ..) })[1]`: the block sets `k` before the `if` reads it
        self.assertEqual(eo.Run().ev(("brd", blk, [self.ix(1)])), 20)

    def test_chain_of_blocks(self):  # `({ k = 1; ({ xs[0] = 5; g })[1] })[0]` is g[1][0] = 4, and both statements have run
        row = ("bblk", [self.asg(("pl", "xs", [("i", ("n", 0), 6)]), ("n", 5))], self.bp(self.GP))
        e = ("brd", ("bblk", [self.asg(self.K, ("n", 1))], ("bel", row, [self.ix(1)])), [self.ix(0)])
        r = eo.Run()
        self.assertEqual((r.ev(e), r.st["k"], r.st["xs"][0]), (4, 1, 5))

    def test_match_binds_and_takes_one_arm(self):  # `(match mke(1, 2) { E.A(m1) => .., E.B(m2) => g[2].slice(1, 3), E.C => .. })[0]` is g[2][1] = 8
        arms = [self.sl(self.bp(self.XSP), 0, 2), self.sl(self.bp(self.gi(2)), 1, 3), self.sl(self.bp(self.XSP), 2, 4)]
        r = eo.Run(True)
        self.assertEqual(r.ev(("brd", ("bmt", ("mke", ("n", 1), ("n", 2)), ("m1", "m2"), arms), [self.ix(0)])), 8)
        self.assertEqual(r.st["m2"], 2)

    def test_temporary_array(self):  # `[tick(1), 5, 6].slice(1, 3)[0]`: every element is evaluated, in order, then one is taken
        r = eo.Run()
        e = ("brd", ("bsl", ("btm", ("arr", [("tick", 1), ("n", 5), ("tick", 6)])), ("n", 1), ("n", 3), 3, False), [self.ix(0)])
        self.assertEqual((r.ev(e), r.st["log"]), (5, 16))

    def test_window_as_an_argument_is_read_in_the_call(self):  # `sumw(xs.slice(0, 2), tick(3))`: 10 + 20 * 3 + 3 * 7, the other argument first, then the elements
        r = eo.Run()
        e = ("spc", self.sl(self.bp(self.XSP), 0, 2), ("tick", 3))
        self.assertEqual((r.ev(e), r.st["log"]), (10 + 20 * 3 + 3 * 7, 3))
        self.assertEqual(eo.strip(eo.pe(e)), "sumw(xs.slice(0, 2), tick(inout log, 3))")
        w = ("blk", [self.asg(("pl", "xs", [("i", ("n", 0), 5)]), ("n", 1))], ("n", 0))
        self.assertFalse(eo.legal(case(("let", "u", ("spc", self.sl(self.bp(self.XSP), 0, 2), w)))))  # the other argument writes the window
        self.assertFalse(eo.legal(case(("let", "u", ("spc", ("bblk", [self.asg(self.K, ("n", 1))], self.sl(self.bp(self.XSP), 0, 2)), ("v", "k"))))))  # the window writes `k`, which the other argument holds
        self.assertTrue(eo.legal(case(("let", "u", ("spc", self.sl(self.bp(self.XSP), 0, 2), ("tick", 3))))))

    def test_windows_of_the_views(self):  # E0702: an index of a view, or a bound of its slice, does not write what the view is of, an arm of an `if` included
        w = lambda pl, v=("n", 1): ("blk", [self.asg(pl, v)], ("n", 0))  # noqa: E731
        under = lambda b, e: case(("let", "u", ("brd", b, [self.ix(e)])))  # noqa: E731
        xs = self.sl(self.bp(self.XSP), 0, 2)
        self.assertFalse(eo.legal(under(xs, w(("pl", "xs", [("i", ("n", 0), 5)])))))  # `xs.slice(0, 2)[({ xs[0] = 1; 0 })]`
        self.assertTrue(eo.legal(under(xs, w(self.K))))  # another root is a window of its own
        self.assertTrue(eo.legal(under(xs, w(self.gi(0, 5)))))
        self.assertFalse(eo.legal(case(("let", "u", ("brd", ("bsl", self.bp(self.XSP), w(("pl", "xs", [("i", ("n", 0), 5)])), ("n", 2), 1, False), [self.ix(0)])))))  # a bound
        arms = ("bif", ("gt", ("v", "k"), 0), xs, self.sl(self.bp(self.gi(0, 6)), 0, 2, 8))
        self.assertFalse(eo.legal(under(arms, w(self.gi(1, 5)))))  # the arm that is not taken is a place of the view too: `g[1]` overlaps `g[0]`
        row = ("bel", self.bp(self.GP), [self.ix(0)])
        self.assertFalse(eo.legal(under(row, w(("pl", "g", [("i", ("n", 1), 5), ("i", ("n", 0), 6)])))))  # the row of `g` that a view of a row is made of
        mix = lambda a, b: case(("let", "u", ("mix", a, b, ("n", 1))))  # noqa: E731
        rdv = ("brd", xs, [self.ix(0)])
        self.assertFalse(eo.legal(mix(rdv, w(("pl", "xs", [("i", ("n", 0), 5)])))))  # a read of a view held as an argument is not written by another one
        self.assertTrue(eo.legal(mix(rdv, w(self.K))))

    def test_marks_of_the_text(self):
        e = ("brd", ("bif", ("gt", ("v", "k"), 0), self.sl(self.bp(self.XSP), 0, 2, 3), self.sl(self.bp(self.gi(1, 4)), 1, 3, 5)), [self.ix(1)])
        self.assertEqual(eo.strip(eo.pe(e)), "(if k > 0 { xs.slice(0, 2) } else { g[1].slice(1, 3) })[1]")
        self.assertEqual(eo.strip(eo.pe(("brd", self.sl(self.bp(self.XSP), 0, 2, 3), [self.ix(1)]))), "xs.slice(0, 2)[1]")
        self.assertEqual(eo.strip(eo.pe(("brd", self.sl(self.sl(self.bp(self.PSP), 0, 3, 3), 1, 3, 4), [self.ix(0), ("f", "a")]))), "ps.slice(0, 3).slice(1, 3)[0].a")
        self.assertEqual(eo.strip(eo.pe(("brd", ("bsl", self.bp(self.XSP), ("n", 0), ("n", 5), 4, True), [self.ix(0)])), 4, "n"), 'xs.slice(0, 5)[0] //~ PANIC "n" @1')  # the mark is where the chain starts
        self.assertEqual(eo.kind_of({"stmts": [("brd", ("bsl", self.bp(self.XSP), ("n", 0), ("n", 5), 4, True), [self.ix(0)])]}, 4), "view")  # `slice out of range`
        self.assertTrue(eo.is_panic(("bsl", self.bp(self.XSP), ("n", 0), ("n", 5), 4, True)) and not eo.is_panic(("bsl", self.bp(self.XSP), ("n", 0), ("n", 2), 4, False)))

    def test_order_pairs_of_a_projection_and_a_writer(self):  # `sens`: the projection reads the root that the block writes
        a, w = ("brd", self.sl(self.bp(self.XSP), 0, 2), [self.ix(1)]), ("blk", [self.asg(("pl", "xs", [("i", ("n", 3), 5)]), ("n", 1))], ("n", 2))
        self.assertEqual(eo.sens(case(("let", "u", ("add", a, w)))), 1)
        self.assertEqual(eo.sens(case(("let", "u", ("add", a, ("blk", [self.asg(self.K, ("n", 1))], ("n", 2)))))), 0)

    def test_the_generator_makes_every_base_and_stays_legal(self):
        kinds = {n[0] for pos in ("view", "view_v") for sd in range(1, 5) for i in range(28) for n in eo.nodes(eo.make_case(pos, sd, i)["stmts"])}
        self.assertLessEqual({"brd", "bp", "bsl", "bif", "bblk", "bmt", "bel", "btm"}, kinds)
        for pos in ("view", "view_v", "operand_v", "nest_v"):
            self.assertTrue(all(eo.legal(eo.make_case(pos, 3, i)) for i in range(28)), pos)
        for pos in ("operand", "nest", "args_w"):  # the axis is the only place of a read through a view, and a position without it is as it was
            self.assertFalse({"brd"} & {n[0] for sd in range(1, 4) for i in range(28) for n in eo.nodes(eo.make_case(pos, sd, i)["stmts"])}, pos)
        self.assertTrue({"brd"} <= {n[0] for sd in range(1, 4) for i in range(28) for n in eo.nodes(eo.make_case("operand_v", sd, i)["stmts"])})
        for sd in range(1, 4):  # the slice of a view of a literal bound is in the array that it is made of (the cases that the generator makes without a panic never panic by a bound)
            for i in range(28):
                c = eo.make_case("view", sd, i)
                if c["style"] not in ("panic", "pret"):
                    self.assertTrue(all(not eo.is_panic(n) for n in eo.nodes(c["stmts"]) if n[0] == "bsl"))

    def test_picked_cases_are_the_ones_that_the_files_hold(self):
        for pos, (cases, hosts) in eo.PICKED.items():
            self.assertTrue(cases and len(cases) == len(set(cases)) and len(hosts) == len(set(hosts)))
            self.assertTrue(all(eo.host_ok(eo.make_case(pos, sd, i)) for sd, i in hosts))
            text = eo.build(pos, 0, len(cases), False, None, cases)
            self.assertEqual(text.count('test "'), len(cases))
            self.assertIn(f'"{pos} {cases[0][0]}.{cases[0][1]}"', text)
            self.assertIn(f"// evalorder: {pos} picked {len(cases)}", text)


class OnceForms(unittest.TestCase):
    """W8-03 U7b1t: the place that is evaluated once (the source of a `for`, the scrutinee of a `match`, a destructuring `let`, `?`), by forms whose values are worked out by hand from §3.5, §5.4 and §7."""

    I = ("pl", "i", [])  # noqa: E741
    N = ("pl", "n", [])

    def run_(self, *stmts):
        r = eo.Run(True)
        try:
            r.run(list(stmts))
        except eo.Exit:
            pass
        return r.st

    def asg(self, pl, v):
        return ("asg", pl, v)

    def mtch(self, scrut, arms):
        return ("mtch", scrut, arms)

    def test_guard_that_writes_the_index_does_not_change_what_the_arms_test(self):  # `match xs[i] { _ if next(inout i) > 99 => n = 100, 10 => n = 200, m => n = m }`, xs = [10, 20, 30, 40], i = 0
        scrut = ("rd", XS(("v", "i")))
        guard = ("gt", ("nextp", self.I), 99)
        st = self.run_(("var", "i", 0), ("var", "n", 0), self.mtch(scrut, [(("any",), guard, [self.asg(self.N, ("n", 100))]), (("lit", 10), None, [self.asg(self.N, ("n", 200))]), (("bind", "m"), None, [self.asg(self.N, ("v", "m"))])]))
        self.assertEqual((st["n"], st["i"]), (200, 1))  # the 10 of `xs[0]` is the scrutinee for the second arm (a reading again would be 20: `m`)
        st = self.run_(("var", "i", 0), ("var", "n", 0), self.mtch(scrut, [(("any",), guard, [self.asg(self.N, ("n", 100))]), (("lit", 20), None, [self.asg(self.N, ("n", 200))]), (("bind", "m"), None, [self.asg(self.N, ("v", "m"))])]))
        self.assertEqual((st["n"], st["i"]), (10, 1))  # the arm `20` does not match 10; `m` is 10
        st = self.run_(("var", "i", 0), ("var", "n", 0), self.mtch(scrut, [(("any",), ("gt", ("nextp", self.I), 0), [self.asg(self.N, ("n", 100))]), (("bind", "m"), None, [self.asg(self.N, ("v", "m"))])]))
        self.assertEqual((st["n"], st["i"]), (100, 1))  # a guard that is true takes its arm

    def test_copy_bindings_keep_their_value_when_the_body_writes_the_place(self):  # `match ps[i] { P { a: x, b: y } if .. => .., P { a: x, b: y } => { ps[0].a = 99; n = n + x + y } }`: ps[0] = (1, 2)
        scrut = ("rdagg", ("pl", "ps", [("i", ("v", "i"), 1)]))
        guard = ("gt", ("nextp", self.I), 99)
        write = self.asg(("pl", "ps", [("i", ("n", 0), 2), ("f", "a")]), ("n", 99))
        body = [write, self.asg(self.N, ("add", ("add", ("v", "n"), ("v", "x")), ("v", "y")))]
        st = self.run_(("var", "i", 0), ("var", "n", 0), self.mtch(scrut, [(("pst", "x", "y"), guard, [self.asg(self.N, ("n", 1000))]), (("pst", "x", "y"), None, body)]))
        self.assertEqual((st["n"], st["ps"][0], st["i"]), (3, {"a": 99, "b": 2}, 1))  # 1 + 2, not 99 + 2, and not ps[1] = (3, 4)

    def test_destructuring_let_reads_the_place_once(self):  # `let (da, db) = tt[k % 3][next3(inout k)]`: tt[0][1] = (3, 4)
        pl = ("pl", "tt", [("i", KMOD, 1), ("i", ("next3",), 2)])
        st = self.run_(("decl", "tt"), ("dlet", pl, "tup"), ("dobs",))
        self.assertEqual((st["t"], st["k"]), (304, 1))
        late = self.asg(("pl", "tt", [("i", ("n", 0), 3), ("i", ("n", 1), 4)]), ("tup", [("n", 50), ("n", 60)]))
        st = self.run_(("decl", "tt"), ("dlet", pl, "tup"), late, ("dobs",))
        self.assertEqual((st["t"], st["tt"][0][1]), (304, [50, 60]))  # the names hold what the place held
        ws = ("pl", "ws", [("i", KMOD, 1), ("f", "ps"), ("i", ("next3",), 2)])  # ws[0].ps[1] = P { a: 13, b: 14 }
        st = self.run_(("dlet", ws, "st"), ("dobs",))
        self.assertEqual((st["t"], st["k"]), (13 * 100 + 14, 1))

    def test_try_reads_the_place_once(self):  # `rs[k % 3][next3(inout k)]?`: rs[0][1] = Ok(12), rs[1][1] = Err(22)
        ok = ("tryp", ("pl", "rs", [("i", KMOD, 1), ("i", ("next3",), 2)]))
        st = self.run_(("decl", "rs"), ("let", "u", ok), ("asg", ("pl", "t", []), ("v", "u")))
        self.assertEqual((st["t"], st["k"]), (12, 1))
        err = ("tryp", ("pl", "rs", [("i", ("n", 1), 1), ("i", ("next3",), 2)]))  # rs[1][1] with k = 0 -> next3 = 1: Err(22): the function is left after the indices were evaluated
        st = self.run_(("decl", "rs"), ("let", "u", err), ("asg", ("pl", "t", []), ("v", "u")))
        self.assertEqual((st["t"], st["k"]), (0, 1))

    def test_panics_in_the_order_of_the_indices(self):
        boom, nine = ("boom", 3, 7), ("nine",)
        src = lambda first, second: ("each", ("pl", "h", [("i", first, 1), ("i", second, 2)]), [])  # noqa: E731
        self.assertEqual(eo.expect(case(src(nine, boom))), ("panic", 1))  # the range of the first index is checked before the second is evaluated
        self.assertEqual(eo.expect(case(src(("n", 1), boom))), ("panic", 7))
        div = ("div", ("n", 7), ("v", "z"), 9)
        self.assertEqual(eo.expect(case(("var", "z", 0), src(nine, div))), ("panic", 1))
        self.assertEqual(eo.expect(case(("var", "z", 0), src(("n", 1), div))), ("panic", 9))
        self.assertTrue(eo.is_panic(div) and eo.is_panic(("i", ("v", "big"), 1)) and not eo.is_panic(("div", ("n", 7), ("v", "w"), 9)))

    def test_end_of_a_range_is_read_once(self):  # `var m = 3; for j in 0 ..< m { m = m + 1; n = n + 1 }`: three iterations
        st = self.run_(("var", "m", 3), ("var", "n", 0), ("for", ("n", 0), ("v", "m"), [self.asg(("pl", "m", []), ("add", ("v", "m"), ("n", 1))), self.asg(self.N, ("add", ("v", "n"), ("n", 1)))]))
        self.assertEqual((st["n"], st["m"]), (3, 6))

    def test_model_of_the_windows(self):
        src = ("pl", "h", [("i", KMOD, 1)])
        wr = lambda pl: ("asg", pl, ("n", 1))  # noqa: E731
        self.assertTrue(eo.legal(case(("each", src, [wr(("pl", "k", []))]))))  # the body writes the variable that the index reads
        self.assertFalse(eo.legal(case(("each", src, [wr(("pl", "h", [("i", ("n", 0), 2), ("i", ("n", 0), 3)]))]))))  # E0715
        scrut = ("rd", ("pl", "xs", [("i", KMOD, 1)]))
        guard = lambda pl: ("gt", ("nextp", pl), 99)  # noqa: E731
        self.assertTrue(eo.legal(case(("mtch", scrut, [(("any",), guard(("pl", "k", [])), [])]))))  # a guard that writes the variable of the index
        self.assertFalse(eo.legal(case(("mtch", scrut, [(("any",), guard(("pl", "xs", [("i", ("n", 0), 2)])), [])]))))  # a guard that writes the place (E0715)
        self.assertTrue(eo.legal(case(("mtch", scrut, [(("any",), None, [wr(("pl", "xs", [("i", ("n", 0), 2)]))])]))))  # the body of an arm may write it (§7)

    def test_text_of_a_match_is_what_fmt_writes(self):  # one statement stays on the line of its arm, more are in a block, the last arm has its comma
        arms = [(("any",), ("gt", ("nextp", self.I), 99), [self.asg(self.N, ("n", 100))]), (("lit", 20), None, [self.asg(self.N, ("n", 200))]),
                (("bind", "m"), None, [self.asg(("pl", "xs", [("i", ("n", 0), 1)]), ("n", 5)), self.asg(self.N, ("add", ("v", "n"), ("v", "m")))])]
        text = eo.ps(self.mtch(("rd", XS(("v", "i"))), arms), 2)
        self.assertEqual(eo.strip(text), "  match xs[i] {\n    _ if next(inout i) > 99 => { n = 100 },\n    20 => { n = 200 },\n    m => {\n      xs[0] = 5\n      n = n + m\n    },\n  }\n")
        self.assertEqual(eo.strip(eo.ps(("dlet", ("pl", "ws", [("i", ("n", 0), 1), ("f", "ps"), ("i", ("n", 1), 2)]), "st"), 2)), "  let P { a: da, b: db } = ws[0].ps[1]\n")


class ForEnds(unittest.TestCase):  # W8-03 U7b3t: the end of a `for` is a plain local that the body writes; §3.5: `lo`, then `hi`, once, before the first iteration
    N = ("pl", "n", [])
    count = ("asg", N, ("add", ("v", "n"), ("n", 1)))

    def test_the_end_is_read_once_whatever_the_body_writes(self):  # `var e = 3; for j in 0 ..< e { e = e + 1; n = n + 1 }`: three iterations, `e` is 6 after
        st = end(("var", "e", 3), ("var", "n", 0), ("for", ("n", 0), ("v", "e"), [("asg", ("pl", "e", []), ("add", ("v", "e"), ("n", 1))), self.count]))
        self.assertEqual((st["n"], st["e"]), (3, 6))
        st = end(("var", "e", 3), ("var", "n", 0), ("for", ("n", 0), ("v", "e"), [("asg", ("pl", "e", []), ("n", 0)), self.count], False, "q"))  # the body writes it down: still three
        self.assertEqual((st["n"], st["e"]), (3, 0))

    def test_an_inclusive_end_and_a_variable_that_is_named(self):  # `for q in 1 ..= e` with e = 3: q = 1, 2, 3, and the sum of the loop variable is 6
        st = end(("var", "e", 3), ("var", "n", 0), ("for", ("n", 1), ("v", "e"), [("asg", self.N, ("add", ("v", "n"), ("v", "q"))), ("call", ("bump", ("pl", "e", [])))], True, "q"))
        self.assertEqual((st["n"], st["e"]), (6, 6))
        st = end(("var", "e", 0), ("var", "n", 0), ("for", ("n", 0), ("v", "e"), [self.count], True))  # `0 ..= 0` is one iteration, `0 ..< 0` none
        self.assertEqual(st["n"], 1)
        st = end(("var", "e", 0), ("var", "n", 0), ("for", ("n", 0), ("v", "e"), [self.count]))
        self.assertEqual(st["n"], 0)

    def test_the_first_end_is_read_before_the_second_one_writes_it(self):  # `for j in e ..< next(inout e) % 3 + 1` with e = 0: lo = 0, then hi = 1 % 3 + 1 = 2: two iterations (hi first would make lo 1: one)
        nxt = ("add", ("mod", ("nextp", ("pl", "e", [])), 3), ("n", 1))
        st = end(("var", "e", 0), ("var", "n", 0), ("for", ("v", "e"), nxt, [self.count]))
        self.assertEqual((st["n"], st["e"]), (2, 1))

    def test_the_second_end_is_read_after_the_first_one_writes_it(self):  # `for j in next(inout e) % 3 ..< e` with e = 2: lo = 3 % 3 = 0, then hi = 3: three iterations (hi first: 2)
        nxt = ("mod", ("nextp", ("pl", "e", [])), 3)
        st = end(("var", "e", 2), ("var", "n", 0), ("for", nxt, ("v", "e"), [self.count]))
        self.assertEqual((st["n"], st["e"]), (3, 3))

    def test_the_variable_of_an_outer_loop_is_an_end(self):  # `for o in 1 ..< 4 { for j in 0 ..< o { n = n + 1 } }`: 1 + 2 + 3
        st = end(("var", "n", 0), ("for", ("n", 1), ("n", 4), [("for", ("n", 0), ("v", "o"), [self.count])], False, "o"))
        self.assertEqual(st["n"], 6)

    def test_a_parameter_that_is_inout_comes_out_written(self):  # `fn f(inout e) { var n = 0; for j in 0 ..< e { n = n + 1; e = e + 1 }; mix(n, e, 0) }` with k = 2: n = 2, e = 4, mix = (2 * 7 + 4) * 7
        body = [("var", "n", 0), ("for", ("n", 0), ("v", "e"), [self.count, ("asg", ("pl", "e", []), ("add", ("v", "e"), ("n", 1)))])]
        fns = [([("inout", "e")], body, ("mix", ("v", "n"), ("v", "e"), ("n", 0)))]
        r = eo.Run(False, fns)
        r.run([("asg", ("pl", "k", []), ("n", 2)), ("let", "u", ("fcall", 0, [("inout", ("pl", "k", []))]))])
        self.assertEqual((r.st["u"], r.st["k"]), (126, 4))
        self.assertNotIn("e", r.st)  # the parameter is of the function
        body = [("var", "n", 0), ("for", ("n", 0), ("v", "e"), [self.count])]  # a borrowed one: the value goes in and nothing comes out
        r = eo.Run(False, [([("val", "e")], body, ("v", "n"))])
        r.run([("let", "u", ("fcall", 0, [("val", ("add", ("n", 1), ("n", 2)))]))])
        self.assertEqual(r.st["u"], 3)

    def test_a_second_inout_parameter_is_written_by_the_body(self):  # `f(inout k, inout t)`: the accumulator `a` is `t`, the end is `k`
        body = [("for", ("n", 0), ("v", "e"), [("asg", ("pl", "a", []), ("add", ("v", "a"), ("add", ("v", "j"), ("n", 1)))), ("call", ("bump", ("pl", "e", [])))])]
        fns = [([("inout", "e"), ("inout", "a")], body, ("n", 0))]
        r = eo.Run(False, fns)
        r.run([("asg", ("pl", "k", []), ("n", 3)), ("asg", ("pl", "t", []), ("n", 100)), ("call", ("fcall", 0, [("inout", ("pl", "k", [])), ("inout", ("pl", "t", []))]))])
        self.assertEqual((r.st["k"], r.st["t"]), (6, 100 + 1 + 2 + 3))

    def test_the_text_of_a_loop_and_of_a_function_of_the_case(self):
        self.assertEqual(eo.ps(("for", ("n", 0), ("v", "e"), [("asg", self.N, ("n", 1))], True, "q"), 2), "  for q in 0 ..= e {\n    n = 1\n  }\n")
        self.assertEqual(eo.ps(("for", ("n", 0), ("v", "e"), [("asg", self.N, ("n", 1))]), 2), "  for j in 0 ..< e {\n    n = 1\n  }\n")  # the old form: `j`, exclusive
        fd = ([("inout", "e"), ("val", "d")], [("var", "n", 0), ("for", ("v", "e"), ("v", "d"), [self.count])], ("mix", ("v", "n"), ("v", "e"), ("n", 0)))
        self.assertEqual(eo.fn_text("c3_f0", fd), "fn c3_f0(inout e: U32, d: U32) -> U32 {\n  var n: U32 = 0\n  for j in e ..< d {\n    n = n + 1\n  }\n  mix(n, e, 0)\n}\n\n")
        eo.FNAME[0] = "c3"
        self.assertEqual(eo.pe(("fcall", 0, [("inout", ("pl", "k", [])), ("val", ("n", 2))])), "c3_f0(inout k, 2)")

    def test_the_generator_makes_every_kind_of_end_and_every_case_is_legal_and_has_no_panic(self):
        cases = [eo.make_case("forend", seed, i) for seed in (1, 2, 3) for i in range(28)]
        self.assertEqual({c["tag"].split("/")[0] for c in cases}, {"let", "var", "kst", "par", "inp", "outer"})
        self.assertTrue(all(eo.legal(c) and eo.expect(c)[0] == "val" and not any(eo.is_panic(n) for n in eo.nodes(c["stmts"])) for c in cases))
        self.assertTrue(all(("fns" in c) == (c["tag"].split("/")[0] in ("par", "inp")) for c in cases))  # the end is a parameter of a function of the case
        self.assertEqual({c["style"] for c in cases} - {"val", "ret", "loop"}, set())
        for c in cases:
            heads = [n for n in eo.nodes(c["stmts"] + [x for fd in c.get("fns", ()) for x in fd[1]]) if n[0] == "for"]
            self.assertTrue(heads, c["tag"])
            self.assertTrue(all(len(n) in (4, 6) for n in heads), c["tag"])  # `("for", lo, hi, body[, inclusive, name])`: the generator names the variable when it gives the flag

    def test_the_end_that_is_read_again_gives_other_values(self):  # the cases are about a read once: an oracle that read `hi` before each iteration would not give their values (`matters`)
        cases = [eo.make_case("forend", seed, i) for seed in (1, 2, 3) for i in range(28)]
        self.assertTrue(all(eo.expect(c)[0] == "val" for c in cases))
        differ = [c for c in cases if eo.matters(c)]
        self.assertGreater(len(differ), len(cases) // 4)  # a quarter of the cases at least (the ones whose end is written)
        self.assertEqual({c["tag"].split("/")[0] for c in differ}, {"let", "var", "kst", "par", "inp", "outer"})  # the end that is a `let`, a borrowed parameter, the variable of an outer loop is read with a second local that the body writes
        two = ("for", ("n", 0), ("v", "e"), [("asg", ("pl", "e", []), ("add", ("v", "e"), ("n", 1))), self.count])  # the end that the body writes: three iterations, not a loop that never ends
        run = lambda again: eo.expect({"stmts": [("var", "e", 3), ("var", "n", 0), two, ("asg", ("pl", "t", []), ("v", "n"))]}, again)  # noqa: E731
        self.assertNotEqual(run(False), run(True))
        self.assertTrue(eo.matters({"pos": "operand", "stmts": []}))  # the other positions have no such measure

    def test_the_position_is_in_the_sweeps_and_its_cases_are_picked(self):
        self.assertIn("forend", eo.POSITIONS)
        self.assertLessEqual({"forend_w", "forend_v"}, set(eo.ALL_POSITIONS))
        self.assertNotIn("forend", eo.PLACED)
        self.assertIn("forend", eo.PICKED)
        code, lines = quiet_out(eo.main, ["pick", "forend", "--all", "1:6", "--per", "1", "--cap", "5", "--cap-c", "3"])
        self.assertEqual(code, 0)
        interp, hosts = eval("(" + lines[0].split(":", 1)[1].split(",  #")[0] + ")")
        self.assertTrue(0 < len(interp) <= 5 and len(hosts) <= 3 and set(hosts) <= set(interp) | {(sd, i) for sd in range(1, 6) for i in range(28)})
        self.assertTrue(all(eo.matters(eo.make_case("forend", sd, i)) for sd, i in interp + hosts))

    def test_picked_cases_keep_their_seed_and_number_in_the_name(self):
        text = eo.build("forend", 0, 2, False, None, [(1, 0), (2, 3)])
        self.assertIn('test "forend 1.0"', text)
        self.assertIn('test "forend 2.3"', text)


class FailedAndPicked(unittest.TestCase):
    """`sweep --failed` and `pick --failed` (X-31 F10): the cases that failed, and the ones that are picked from them."""

    OUTPUT = [
        "FAIL tests/spec/semantics/eval_order_gen_srcfor_1.onsa",
        "      {'kind': 'test-failed', 'text': 'test eval_order_gen_srcfor_1 \"srcfor 1.22\" failed: assert c() == 5\\n    left: 6\\n    right: 5'}",
        "      {'kind': 'failed', 'text': 'test eval_order_gen_srcfor_1 \"srcfor 1.3\" is marked PANIC at line 5 @12, but it panicked at x.onsa:5:19: boom'}",
        "      {'kind': 'test-failed', 'text': 'test eval_order_gen_srcfor_1 \"srcfor 1.22\" failed: assert d() == 7'}",
        "FAIL tests/host/eval_order_gen_srcmatch_w_2.onsa (3 of 9 host sequence(s) passed)",
        "      {'kind': 'host-failed', 'text': 'host \"c: srcmatch_w 2.4\" (line 102, target host, fn eval_order_gen_srcmatch_w_2.c4):\\n  step 1 (fn, line 107): result: expected 1, got 2'}",
        "FAIL tests/spec/semantics/eval_order_gen_srclet_3.onsa",
        "      {'kind': 'failed', 'text': 'the check diagnostics differ from the markers\\n  expected: (none)\\n  actual:   E0309@tests/spec/semantics/eval_order_gen_srclet_3.onsa:594:7'}",
        "ok   tests/spec/semantics/eval_order_gen_srctry_1.onsa",
    ]

    def test_the_failed_cases_are_read_from_the_output_of_the_runner(self):
        got = eo.failures(self.OUTPUT)
        self.assertEqual(got["failed"], [{"pos": "srcfor", "seed": 1, "i": 22, "run": "interp"}, {"pos": "srcfor", "seed": 1, "i": 3, "run": "interp"},
                                         {"pos": "srcmatch_w", "seed": 2, "i": 4, "run": "c"}])  # a case once, in the order of the output; the host sequence is of C
        self.assertEqual([(r["pos"], r["seed"], r["file"]) for r in got["rejected"]], [("srclet", 3, "eval_order_gen_srclet_3.onsa")])  # a problem that names no case is of its file

    def fake(self, style, *nodes):
        return {"style": style, "stmts": list(nodes)}

    def test_the_picked_cases_are_the_smallest_of_each_form_in_turn(self):
        cases = [(1, 0, self.fake("val", ("boom", 1, 1))), (1, 1, self.fake("val", ("tick", 1))), (1, 2, self.fake("val", ("boom", 1, 2), ("n", 1))), (1, 3, self.fake("val", ("tick", 1), ("boom", 2, 3))),
                 (2, 0, self.fake("panic", ("boom", 1, 4))), (2, 1, self.fake("val", ("boom", 1, 5), ("v", "k"), ("n", 2)))]
        self.assertEqual({eo.signature(c) for _, _, c in cases}, {"val:boom", "val:tick", "val:boom,tick", "panic:boom"})
        self.assertEqual(eo.select(cases, 1, 10), [(1, 0), (1, 1), (2, 0), (1, 3)])  # the forms by their smallest case (size 1, 1, 1, 2), one case of each
        self.assertEqual(eo.select(cases, 2, 10), [(1, 0), (1, 1), (2, 0), (1, 3), (1, 2)])  # then the next smallest of each form (`val:boom` has a second, of size 2), the largest not (per = 2)
        self.assertEqual(eo.select(cases, 3, 10), [(1, 0), (1, 1), (2, 0), (1, 3), (1, 2), (2, 1)])
        self.assertEqual(eo.select(cases, 2, 3), [(1, 0), (1, 1), (2, 0)])  # the cap of the position stops the rounds
        self.assertEqual(eo.select([], 2, 3), [])

    def test_the_families_of_the_forms_take_turns(self):  # the signature of a case of `ONCE` is its tag and whether it panics; the part before `/` is the family
        tagged = lambda tag, *nodes: {"style": "val", "tag": tag, "stmts": list(nodes)}  # noqa: E731
        cases = [(1, 0, tagged("h2/k", ("n", 1), ("n", 2), ("n", 3))), (1, 1, tagged("h2/loc", ("n", 1), ("n", 2))), (1, 2, tagged("g1/k", ("n", 1), ("n", 2), ("n", 3), ("n", 4))),
                 (1, 3, tagged("g1/k", ("n", 1), ("n", 2), ("n", 3), ("n", 4), ("n", 5))), (1, 4, tagged("h2/k", ("boom", 1, 1)))]
        self.assertEqual([eo.signature(c) for _, _, c in cases], ["h2/k", "h2/loc", "g1/k", "g1/k", "h2/k/panic"])
        # the sizes: 3, 2, 4, 5, 1. The groups of `h2` by their smallest: h2/k/panic (1), h2/loc (2), h2/k (3); `g1/k` (4) is of its own family: the first of each family are h2/k/panic and g1/k.
        self.assertEqual(eo.select(cases, 1, 10), [(1, 4), (1, 2), (1, 1), (1, 0)])
        self.assertEqual(eo.select(cases, 2, 10), [(1, 4), (1, 2), (1, 1), (1, 0), (1, 3)])

    def test_pick_failed_prints_the_items_of_picked(self):
        import json
        import tempfile

        failed = [{"pos": "srcfor", "seed": 1, "i": i, "run": run} for i in (2, 5, 9, 11, 14) for run in ("interp", "c") if (i, run) != (14, "c")] + [{"pos": "srctry", "seed": 3, "i": 0, "run": "interp"}]
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "failed.json"
            f.write_text(json.dumps({"failed": failed, "rejected": []}))
            code, lines = quiet_out(eo.main, ["pick", "--failed", str(f), "--per", "1", "--cap", "3", "--cap-c", "2"])
        self.assertEqual(code, 0)
        self.assertEqual(len(lines), 2)
        for line, pos in zip(lines, ("srcfor", "srctry")):
            self.assertTrue(line.strip().startswith(f'"{pos}": ('), line)
        entry = eval("(" + lines[0].split(":", 1)[1].split(",  #")[0] + ")")  # the item is Python: ([(seed, number)..], [..])
        interp, hosts = entry
        self.assertTrue(len(interp) <= 3 and len(hosts) <= 2 and set(interp) <= {(1, i) for i in (2, 5, 9, 11, 14)} and set(hosts) <= {(1, i) for i in (2, 5, 9, 11)})
        self.assertEqual(interp, sorted(interp))
        self.assertEqual(eo.picked_entry("srctry", failed, 1, 3, 2), ([(3, 0)], []))
        self.assertEqual(quiet_out(eo.main, ["pick"])[0], 2)  # neither positions nor --failed

    def test_new_positions_are_in_the_sweeps_and_not_placed_by_default(self):
        for pos in eo.ONCE:
            self.assertIn(pos, eo.POSITIONS)
            self.assertIn(pos + "_w", eo.ALL_POSITIONS)
            self.assertIn(pos + "_v", eo.ALL_POSITIONS)
            self.assertNotIn(pos, eo.PLACED)  # the cases of the positions are the picked ones
            self.assertTrue(all(eo.legal(eo.make_case(pos, 2, i)) for i in range(28)), pos)
        for pos in eo.PICKED:
            self.assertTrue(pos in eo.ALL_POSITIONS)


class Model(unittest.TestCase):
    def test_indexed_assignment_window(self):
        x, y = XS(("n", 0)), XS(("n", 1))
        self.assertFalse(eo.legal(case(("asg", x, ("nextp", y)))))
        self.assertTrue(eo.legal(case(("asg", x, ("rd", y)))))
        self.assertTrue(eo.legal(case(("asg", XS(KMOD), ("next",)))))
        self.assertTrue(eo.legal(case(("asg", ("pl", "k", []), ("next",)))))
        field = WS(KMOD, "m")
        self.assertFalse(eo.legal(case(("asg", field, ("wr", "set_wm", WS(KMOD), ("n", 1))))))
        other = ("pl", "ws", [("i", KMOD, 2), ("f", "ps"), ("i", KMOD, 3), ("f", "a")])
        self.assertTrue(eo.legal(case(("asg", field, ("nextp", other)))))

    def test_windows_of_the_new_forms(self):
        deep = lambda i: ("pl", "r", [("f", "ws"), ("i", i, 1), ("f", "m")])  # noqa: E731
        self.assertFalse(eo.legal(case(("let", "u", ("rd", deep(("vnext", "vnext")))))))  # `r.ws[vnext(inout r)]`: the index writes its base
        self.assertTrue(eo.legal(case(("let", "u", ("rd", XS(("vnext", "vnext")))))))
        self.assertFalse(eo.legal(case(("let", "u", ("peek", XS(("boom", 1, 5)))))))  # `peek(inout log, xs[boom(inout log, 1)])`
        k = ("v", "k")
        self.assertFalse(eo.legal(case(("let", "u", ("apl", "first", ("slit", ("next",), ("n", 1)), k)))))  # `k` is held while the literal writes it
        src, body = ("pl", "g", [("i", ("mod", k, 3), 1)]), ("asg", ("pl", "k", []), ("n", 1))
        self.assertTrue(eo.legal(case(("each", src, [body]))))  # the body writes what the index of the source reads: the index is read once (R-435), it is not a part of the place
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
        self.assertEqual(len(eo.place_files()), len(eo.PLACED) + sum(1 for _, _, nh in eo.PLACED.values() if nh) + len(eo.EXTRA) + len(eo.PICKED) + sum(1 for _, h in eo.PICKED.values() if h))  # a count of 0 for C places no file of C
        self.assertTrue(all(pos in eo.ALL_POSITIONS and n > 0 for pos, _, n in eo.EXTRA))
        self.assertTrue(all(pos in eo.ALL_POSITIONS and n > 0 for pos, (_, n, _) in eo.PLACED.items()))  # C4t: `nest` and the wrapped positions are placed with the others

    def test_placed_positions_of_c4t(self):  # the ones the new axis places: files of the interpreter for all, of C for five
        placed = {pos for pos in eo.PLACED if pos == "nest" or pos.endswith("_w")}
        self.assertEqual(len(placed), 17)  # the axis `view` has its own seeds and the cases that were picked (`OracleView`)
        self.assertEqual(sorted(pos for pos in placed if eo.PLACED[pos][2]), ["args_w", "cond_w", "logic_w", "nest", "nest_w"])
        files = {p.name for p in eo.place_files()}
        self.assertIn("eval_order_gen_nest_w.onsa", files)
        self.assertEqual(sum(1 for p in eo.place_files() if p.parent.name == "host"), 19 + 5 + 2 + 4 + 3)  # the 19 of before, the five of C4t, the two of C4b3t (`PICKED`), the four of U7b1t and the three of U7b3t (`forend`, `forend_w`, `forend_v`)

    def test_pick_ranks_the_seeds(self):  # `pick` lists a position's seeds by the pairs whose order matters
        code, lines = quiet_out(eo.main, ["pick", "nest", "nest_w", "--seeds", "1:4", "--count", "5", "--top", "2"])
        self.assertEqual(code, 0)
        self.assertEqual([l.split(":")[0] for l in lines if l.strip()], ["nest", "nest_w"])
        self.assertTrue(all(l.count("pairs in") == 2 for l in lines if l.strip()))

    def test_cases_are_of_their_names(self):
        for pos in eo.ALL_POSITIONS:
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
