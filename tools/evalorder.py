#!/usr/bin/env python3
"""Cases of the evaluation order of spec §3.5 whose expected values come from an oracle written from §3.5 (W8-03).

A case is a small program: a position of the grid (an operand, an argument, a place that is assigned, a condition ...) filled with forms (a read, a
checked index, a call that writes a scalar, a field, a whole value or a view, a panic, an exit). One tree gives the Onsa text and, run by `Run`, the
state at the end (or the first panic, found by a mark put in the text) in the order of §3.5: left to right, the place of an assignment
(the indices from the left, each checked as it is read) before its right-hand side, all the arguments before the call, a short circuit, only the arm taken.
The expected value is of the oracle, never of an output of the compiler. `check` writes the placed cases again from the seeds of `PLACED`.

The windows of §5.2 (E0702, S-1275, S-1295) are checked by path when a case is built (`legal`, a coarse model);
`sweep` tells what sema still rejects. The cases that C runs (`--host`) are the ones without a panic and the ones with two panics (the status is 1, the message and
the line of the first: `panic_message`, `panic_line`, of `MESSAGE` and of the line of its mark).
The Onsa functions that the cases call are in `tools/evalorder_prelude.onsa`; `fold` there and `fold` here are the same sum.
The positions of `EXT` (`match`, `aggarg`, `deep`, `forsrc`, `late`, `stmt`) have one more root, `r` (a struct whose `k` is an index that a callee of `r` writes, and whose array of arrays is a place of five steps), the forms
of `G.ext` and `tools/evalorder_prelude_ext.onsa`; the other positions are the same as before the root was added (`check`).
The position `stmt` (a read, then a block whose statement is a call, a `let` or an assignment of a call that writes what the read reads) adds `tools/evalorder_prelude_stmt.onsa`.
The position `nest` (W8-03 C4t) is a context of any other position with the values nested to the depth 2 to 4 (a budget of the forms keeps the text small), the forms of every position
mixed (an operand, an argument, an index, an assignment in a block, a literal that is taken apart `(P { a: x, b: y }).a`, `&&`, a condition, `match`, a call with `inout`), and `r`.
The axis `wrap` is the suffix `_w` of a position (`operand_w`, `nest_w`): the same context, and a value or an index that stands at a depth is wrapped in `({ statements; value })` with a chance
of 0.3 (the statements are an assignment, a call that writes a place, a branch, a loop, a value that is dropped, and an exit where the case has one; they use `tools/evalorder_prelude_stmt.onsa`).
The axis `view` is the suffix `_v` of a position (`operand_v`, `nest_v`; W8-03 C4b3t): a read of a place of the numbers is, with a chance of 0.6, a read through a base, `brd`: a window of an array (a slice of a place,
of a slice, of a temporary array; the place itself) or the array that a block, an `if`, a `match` or an element of another base gives, then the steps from an index of the window (`g.slice(0, 2)[c][i].a`,
`(if p { a.slice(0, 2) } else { b.slice(1, 3) })[c]`, `({ s; ({ t; g })[c] })[i]`). The oracle reads the array itself (`Run.base`: the window is not a copy), at the point where the read stands (§3.5, §5.3); the model
`legal` takes the places that a base is made of for the places of the window (an index or a bound that writes one is E0702). The position `view` makes the pair that R-544 is of, a read through a base and a sibling that
writes the root of the base (a block that assigns a cell, a row or the whole array, a call with `inout`, a view of it), in a shape of §3.5 (a sum, a literal, a comparison, the bounds of a `for`, a `while`, the value that is assigned);
`PICKED` holds the cases of `view` and `view_v` that the build before the fix fails, from a sweep, in one file each (the names keep the seed and the number).
The positions of `ONCE` (`srcfor`, `srcmatch`, `srclet`, `srctry`; W8-03 U7b1t, R-435) are a place that §3.5 evaluates once, whose index is a variable that the guard or the body writes: the source of a `for` (`for s in h[k % 3][next3(inout k)]`, the body writes `k`,
a local `i`, `r.k` or a cell; the end of a range that the body writes), the scrutinee of a `match` (an integer or a struct, arms with a guard that writes the variable, a literal, a binding; the body of an arm writes the place, §7: a Copy binding keeps its value), the right-hand
side of a destructuring `let` (a tuple or a struct, a later write of the place does not show) and the operand of `?` (an array of `Result`). The first index reads the variable (`k % 3`), the second has an effect (a call that writes it, a block, a tick, a constant); a case that may panic has a
first index that is out of range (`nine()`, a local that is 9) and a panic after it (`boom`, `7 / zero()`, `7 / z` with a local `z` that is 0, an out-of-range read): the range of the first index is checked before the second is evaluated (S-1274). The oracle reads the place once
(`Run.cell` for the `each`, `dlet`, `tryp` and `mtch` statements). The body of a `for` that writes the variable of the index is not kept out any more (it was a gap of the spec, R-435); the guard of a `match` that writes the place (E0715) still is. `tools/evalorder_prelude_once.onsa` has `new_tt`
and `new_rs`; the form of a case is `case["tag"]` (`h2/loc`, `agg1/cell`), the signature of `pick --failed`.
The position `forend` (W8-03 U7b3t) is the end of a `for` that is a plain local variable (a `let`, a `var`, a borrowed or an `inout` parameter of a function of the case, the state `k`, the variable of an outer `for`; ends `0 ..< e`, `m ..< e`, `e ..< m`, `e ..< e`,
`e ..< next(inout e) % 3 + 1`, `next(inout e) % 3 ..< e`, `..=` too) that the body writes (an assignment, `bump(inout e)`, `next(inout e)`, in the body, an `if`, an inner `for` or `while`, before and after the loop). The oracle takes both ends once, `lo` then `hi`, before the first
iteration (§3.5); `Run(again=True)` is the loop that reads `hi` before each iteration, and `matters` keeps the cases that it gives another value for (`pick --all`). The functions of a case are `case["fns"]` (`fcall`); a case runs at most 3000 loop bodies (`small`).
`sweep --failed FILE` writes the cases that failed (position, seed, number, interpreter or C) and the problems that name no case (`failures`); `pick --failed FILE` takes them by form, the smallest of each in turn (`select`), and prints the items of `PICKED` (X-31 F10); `pick --all A:B` takes the cases of the seeds A to B-1 as if they had failed (the positions that pass on a build, `matters` only).
`sens` counts the pairs of siblings of a case whose order matters, and `pick` ranks the seeds of a position by it (the seeds of `PLACED` for `nest` and the axis are the ones it ranks first and
that an old build of the normalization fails most).
"""
import copy
import json
import random
import re
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import repo  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
ONCE = ("srcfor", "srcmatch", "srclet", "srctry")  # W8-03 U7b1t: the source of a `for`, the scrutinee of a `match`, the right-hand side of a destructuring `let` and the operand of `?` are a place that is evaluated once (§3.5)
FOREND = ("forend",)  # W8-03 U7b3t: the end of a `for` is a plain local variable that the body writes (§3.5: the ends are evaluated once, before the first iteration)
EXT = ("match", "aggarg", "deep", "forsrc", "late", "stmt", "nest", "view") + ONCE  # the positions whose state has the root `r` (and the forms of `G.ext`)
POSITIONS = ("operand", "args", "borrow", "inout", "index", "assign", "alias", "literal", "logic", "cond", "while", "for", "table", "match", "aggarg", "deep", "forsrc", "late", "stmt", "nest", "view") + ONCE + FOREND
WRAPPED = tuple(p + "_w" for p in POSITIONS)  # the axis `wrap` (C4t): the same position with a value (an operand, an argument, an index, a condition, a bound) wrapped in `({ statements; value })`
VIEWED = tuple(p + "_v" for p in POSITIONS)  # the axis `view` (C4b3t): the same position with a read of a place that is made through a view (a slice, a base that is a block, an `if`, a `match`)
ALL_POSITIONS = POSITIONS + WRAPPED + VIEWED
PLACED = {p: (1, 28, 15) for p in POSITIONS if p not in ("nest", "view") + ONCE + FOREND}  # position: (seed, cases of the interpreter, cases of C)
PLACED |= {"operand": (10, 28, 15), "args": (3, 28, 15), "inout": (25, 28, 15), "index": (7, 28, 15), "assign": (38, 28, 15), "alias": (14, 28, 15), "literal": (26, 28, 15),
           "logic": (2, 28, 15), "cond": (4, 28, 15), "while": (18, 28, 15), "for": (20, 28, 15),
           "forsrc": (12, 28, 15), "late": (23, 28, 15), "stmt": (29, 28, 15)}  # the seeds that the old builds and C of 3b19706 fail; `forsrc` has the cases that d447258 fails (an index of the source place that is read after the effect of the next one); `late`, the cases that a write hoisted before the operand changes most; `stmt`, the seed with the most cases of the 40 that the new normalization before its fix fails (8 of 28, 5 of C)
# W8-03 C4t: `nest` and the wrapped positions, the seeds that `evalorder.py pick` ranks first (many pairs of siblings whose order matters), among them the ones that an old build (`aa164f2`, the
# normalization before the new one) fails most; every one passes on the new normalization (`--next`). The cases of C are of five positions only (0 cases: no file): a file of C costs about 0.3 s
# whatever its cases (the C compiler), a case in it about 7 ms; a file of the interpreter about 0.04 s.
PLACED |= {"nest": (39, 28, 20), "nest_w": (20, 28, 20), "operand_w": (17, 28, 0), "args_w": (38, 28, 15), "index_w": (39, 28, 0), "assign_w": (13, 28, 0), "cond_w": (11, 28, 15),
           "logic_w": (9, 28, 15), "literal_w": (24, 28, 0), "match_w": (36, 28, 0), "aggarg_w": (13, 28, 0), "while_w": (3, 28, 0), "for_w": (8, 28, 0), "table_w": (14, 28, 0),
           "borrow_w": (36, 28, 0), "inout_w": (7, 28, 0), "alias_w": (32, 28, 0)}  # fmt: skip
# the seeds of the sweeps (W8-03 C1y) that the new normalization before its fix fails alone, as the cases up to the one that fails (position, seed, cases), in `eval_order_gen_<position>_s<seed>.onsa`
EXTRA = [("index", 18, 10), ("args", 283, 9), ("borrow", 311, 18), ("index", 187, 20), ("index", 371, 20), ("match", 60, 7), ("operand", 305, 25)]
# W8-03 C4b3t: the axis `view`, a file of the interpreter for the positions whose seeds `pick` ranks first (`aggarg_v` 19 is a seed that the build before the fix of R-544 fails); the cases of the position `view` are in `PICKED`
PLACED |= {"nest_v": (43, 28, 0), "operand_v": (10, 28, 0), "args_v": (52, 28, 0), "index_v": (43, 28, 0), "cond_v": (39, 28, 0), "aggarg_v": (19, 28, 0)}
PICKED = {
    "view": ([(12, 2), (17, 16), (27, 10), (27, 15), (36, 0), (39, 9), (42, 33), (44, 17), (45, 21), (53, 22), (53, 35), (54, 4), (65, 16), (68, 28), (72, 31), (76, 16), (82, 16), (88, 21), (88, 33), (89, 24), (90, 33), (92, 43), (104, 39), (111, 23), (114, 26), (116, 15), (116, 42), (127, 42), (128, 32), (140, 25), (146, 26), (153, 31), (155, 7), (156, 4), (157, 35), (160, 17), (162, 41), (164, 31), (165, 6), (172, 4), (172, 25), (181, 26), (185, 26), (189, 2), (190, 15), (192, 33), (195, 3), (196, 3), (198, 29)],
            [(12, 2), (27, 10), (27, 15), (36, 0), (39, 9), (54, 4), (69, 16), (76, 16), (79, 8), (82, 16), (111, 3), (155, 7), (160, 17), (165, 6), (172, 4), (189, 2), (195, 3), (196, 3)]),
    "view_v": ([(2, 20), (7, 1), (7, 5), (7, 24), (10, 39), (11, 19), (11, 35), (16, 26), (18, 44), (26, 15), (27, 27), (27, 35), (37, 0), (38, 22), (46, 1), (47, 29), (47, 31), (63, 2), (70, 22), (72, 7), (74, 40), (76, 17), (83, 38), (85, 0), (93, 41), (94, 3), (98, 1), (100, 15), (103, 27), (105, 7), (106, 4), (106, 5), (106, 44), (111, 1), (112, 31), (114, 2), (115, 14), (123, 4), (133, 43), (156, 31), (160, 10), (162, 20), (164, 21), (170, 10), (173, 19), (178, 7), (183, 21), (188, 7), (197, 9), (199, 42)],
            [(4, 12), (7, 1), (7, 5), (32, 18), (63, 2), (81, 14), (85, 0), (98, 1), (100, 15), (105, 7), (106, 4), (106, 5), (111, 1), (114, 2), (123, 4), (128, 11), (129, 2), (197, 9)]),
    "srcfor": ([(1, 8), (1, 22), (2, 22), (3, 0), (3, 18), (3, 19), (4, 0), (5, 24), (6, 11), (7, 11), (10, 9), (10, 12), (13, 8), (15, 23), (17, 11), (21, 1), (25, 6), (36, 14), (43, 19), (45, 18), (47, 18), (65, 20), (75, 4), (75, 11), (91, 18), (96, 8), (114, 9), (114, 10), (183, 22)], [(1, 8), (3, 0), (6, 11), (7, 5), (10, 12), (13, 8), (21, 1), (25, 6), (61, 0), (75, 4), (75, 11), (83, 3)]),
    "srcmatch": ([(4, 17), (8, 5), (14, 12), (19, 24), (21, 22), (28, 6), (31, 3), (31, 15), (33, 12), (33, 19), (41, 18), (45, 21), (46, 26), (46, 27), (49, 3), (51, 27), (54, 4), (60, 9), (62, 22), (65, 11), (67, 3), (70, 4), (74, 23), (77, 8), (79, 5), (80, 20), (85, 20), (86, 3), (87, 0), (87, 22), (90, 23), (93, 13), (99, 3), (100, 8), (106, 19), (107, 27), (112, 7), (114, 18), (119, 23), (121, 0), (123, 20), (125, 6), (125, 22), (126, 20), (127, 16), (137, 16), (142, 18), (144, 13), (144, 25), (145, 23), (155, 13), (161, 4), (174, 2), (174, 20), (178, 15), (183, 20)], [(1, 1), (3, 2), (8, 5), (24, 9), (40, 1), (54, 4), (60, 9), (65, 11), (67, 3), (70, 4), (79, 5), (166, 8)]),
    "srclet": ([(1, 8), (2, 12), (2, 13), (3, 14), (3, 19), (3, 27), (4, 4), (4, 14), (5, 22), (6, 1), (6, 3), (6, 16), (7, 19), (7, 27), (10, 22), (13, 3), (29, 14), (32, 25), (35, 26), (48, 3), (49, 20), (50, 13), (62, 1), (77, 7), (82, 21), (91, 9), (95, 19), (98, 3), (111, 27), (153, 23), (158, 10), (163, 15)], [(4, 4), (6, 3), (6, 5), (13, 3), (18, 7), (23, 1), (45, 8), (48, 3), (62, 1), (62, 6), (77, 7), (100, 7)]),
    "srctry": ([(1, 0), (1, 3), (1, 5), (1, 8), (2, 1), (2, 19), (3, 21), (7, 4)], [(1, 0), (1, 5), (3, 8), (4, 3), (6, 8), (7, 4), (8, 3), (10, 2), (11, 2), (12, 6), (14, 3), (33, 1)]),
    "srcfor_w": ([(1, 4), (1, 17), (5, 1), (5, 15), (6, 24), (13, 15), (18, 4), (26, 23), (39, 0), (41, 7), (73, 5), (110, 19), (116, 9), (119, 14), (163, 6)], []),
    "srcmatch_w": ([(4, 19), (5, 12), (6, 11), (8, 9), (10, 9), (20, 8), (29, 13), (32, 24), (34, 10), (36, 27), (53, 17), (69, 24), (80, 17), (82, 17), (87, 9), (89, 17), (91, 8), (122, 27), (124, 12), (144, 12), (145, 15), (162, 4), (174, 11), (178, 10), (179, 14), (179, 26), (186, 5), (189, 2)], []),
    "srclet_w": ([(2, 9), (2, 19), (2, 25), (2, 26), (4, 10), (4, 21), (8, 13), (10, 20), (19, 13), (53, 7), (68, 27), (73, 26), (116, 12), (121, 2), (130, 15), (156, 9)], []),
    "srctry_w": ([(1, 10), (1, 17), (2, 24), (9, 22), (67, 0), (88, 8), (151, 22)], []),
    "srcfor_v": ([(1, 12), (2, 8), (3, 3), (5, 1), (6, 3), (7, 6), (11, 25), (13, 19), (27, 18), (37, 8), (63, 16), (87, 8), (125, 15), (131, 24), (171, 14)], []),
    "srcmatch_v": ([(4, 14), (5, 15), (5, 27), (8, 13), (14, 14), (15, 5), (43, 5), (43, 26), (45, 1), (50, 24), (65, 14), (65, 15), (66, 27), (67, 0), (75, 4), (86, 1), (89, 11), (89, 18), (106, 18), (107, 21), (116, 26), (122, 23), (128, 3), (143, 1), (154, 7), (158, 7), (163, 14), (182, 14)], []),
    "srclet_v": ([(1, 21), (2, 8), (2, 10), (4, 5), (5, 10), (8, 16), (9, 4), (9, 16), (23, 21), (29, 19), (29, 26), (38, 19), (39, 23), (93, 17), (99, 14), (185, 26)], []),
    "srctry_v": ([(1, 10), (1, 14), (1, 16), (1, 24), (3, 3), (5, 12), (58, 24)], []),
    # W8-03 U7b3t: `forend` and its axes (`python3 tools/evalorder.py pick forend forend_w forend_v --all 1:80 --per 1 --cap 12 --cap-c 4`): every one passes on the build before U7b2 and on the one after it, so these are the smallest case
    # of each form (the kind of the end, the heads, where the body writes) whose value is not the one of a loop that reads its end again (`matters`)
"forend": ([(1, 9), (2, 0), (2, 16), (9, 9), (11, 6), (13, 23), (22, 17), (34, 1), (36, 11), (69, 26), (71, 26), (76, 6)], [(1, 9), (2, 16), (36, 11), (69, 26)]),
    "forend_w": ([(5, 12), (7, 12), (9, 4), (9, 22), (15, 6), (16, 25), (19, 7), (19, 27), (26, 6), (37, 5), (72, 0), (79, 23)], [(7, 12), (9, 4), (9, 22), (72, 0)]),
    "forend_v": ([(5, 8), (6, 17), (10, 5), (11, 0), (12, 3), (17, 14), (18, 11), (20, 4), (47, 24), (59, 6), (60, 20), (71, 9)], [(5, 8), (6, 17), (10, 5), (71, 9)]),
}  # position: (the cases of the interpreter, the cases of C), each (seed, number): the cases that the build before the fix of R-544 fails (W8-03 C4b3t), written in one file
SPEC = '["§3.5", "§5.2", "§7", "§12.2", "§12.7"]'
FOLD = "fold(log, k, t, xs, g, h, ps, ws, p)"
FOLDS = [FOLD]  # the sum that the case being written ends with (of its roots)


class Panic(Exception):  # args: the uid of the node that panics
    pass


class Exit(Exception):  # args: "ret", "brk", "cnt" or "fail" (the `?` of an `Err`)
    pass


def pt(a, b):
    return {"a": a, "b": b}


def init(ext=False):
    ws = [{"ps": [pt(n + 1, n + 2), pt(n + 3, n + 4), pt(n + 5, n + 6)], "m": n + 7} for n in (10, 20, 30)]
    st = {"log": 0, "k": 0, "t": 0, "xs": [10, 20, 30, 40], "g": [[1, 2, 3], [4, 5, 6], [7, 8, 9]],
            "h": [[[100 + 9 * i + 3 * j + l for l in range(3)] for j in range(3)] for i in range(3)],
            "ps": [pt(1, 2), pt(3, 4), pt(5, 6)], "ws": ws, "p": pt(7, 8)}  # fmt: skip
    if ext:  # `r.es` are enums (the tag, the payload): `A(1)`, `B(2)`, `C`
        st["r"] = {"ws": [{"ps": [pt(n + 1, n + 2), pt(n + 3, n + 4), pt(n + 5, n + 6)], "m": n + 7} for n in (40, 50, 60)], "k": 0, "es": [(0, 1), (1, 2), (2, 0)]}
    return st


def fold(st):
    vals = [st["log"], st["k"], st["t"]] + st["xs"]
    for i in range(3):
        vals += st["g"][i] + [st["ps"][i]["a"], st["ps"][i]["b"]]
    for w in st["ws"]:
        vals += [x for q in w["ps"] for x in (q["a"], q["b"])] + [w["m"]]
    vals += [x for plane in st["h"] for row in plane for x in row] + [st["p"]["a"], st["p"]["b"]]
    if "r" in st:
        vals += [x for w in st["r"]["ws"] for x in [y for q in w["ps"] for y in (q["a"], q["b"])] + [w["m"]]] + [st["r"]["k"]]
        vals += [1000 * (t + 1) + n for t, n in st["r"]["es"]]
    f = 0
    for v in vals:
        f = (f * 131 + v) % 1000003
    return f


# ---- the oracle: the order of §3.5 ----
WRITE = {"set_to": lambda c, k, v: c.__setitem__(k, v), "set_pa": lambda c, k, v: c[k].__setitem__("a", v),
         "set_p": lambda c, k, v: c.__setitem__(k, pt(v, v + 1)), "set_wm": lambda c, k, v: c[k].__setitem__("m", v),
         "set_wp": lambda c, k, v: c[k]["ps"][1].__setitem__("b", v), "set_all": lambda c, k, v: c.__setitem__(k, [v] * 4),
         "put3": lambda c, k, v: (c[k][0].__setitem__(slice(None), [v] * 3), c[k][2].__setitem__(slice(None), [v + 2] * 3)),
         "set_e": lambda c, k, v: c.__setitem__(k, (1, v))}  # fmt: skip
WRITE["put_a"] = WRITE["set_pa"]  # `put_a(inout q: P, v)`: the same write as `set_pa`, a call of a statement (it returns nothing)


LOCALS = {"tt": [[[1, 2], [3, 4], [5, 6]], [[7, 8], [9, 10], [11, 12]], [[13, 14], [15, 16], [17, 18]]],
          "rs": [[(0, 11), (0, 12), (1, 13)], [(0, 21), (1, 22), (0, 23)], [(1, 31), (0, 32), (0, 33)]]}  # `new_tt()` (tuples) and `new_rs()` (`Ok(n)` is (0, n), `Err(n)` is (1, n)) of `tools/evalorder_prelude_once.onsa`
LOCAL_FN = {"tt": "new_tt", "rs": "new_rs"}

OBS2 = {"tup": ("({0}.0 % 1000) * 100 + ({0}.1 % 1000)", lambda v: v[0] % 1000 * 100 + v[1] % 1000),
        "slit": ("({0}.a % 1000) * 100 + ({0}.b % 1000)", lambda v: v["a"] % 1000 * 100 + v["b"] % 1000),
        "arr": ("(({0}[0] % 1000) * 7 + ({0}[1] % 1000)) * 7 + ({0}[2] % 1000)", lambda v: (v[0] % 1000 * 7 + v[1] % 1000) * 7 + v[2] % 1000)}  # fmt: skip


class Run:
    def __init__(s, ext=False, fns=(), again=False):
        s.st = init(ext)
        s.fns = fns  # the functions of the case (`fcall`): (parameters, statements, the value)
        s.steps = 0  # the bodies of the loops that were run
        s.again = again  # not §3.5: the end of a `for` is read again before each iteration (`matters`: a case that this gives another value for is about the end being read once)

    def keys(s, pl):  # the keys of a place: the indices read from the left, each checked as it is read
        _, root, steps = pl
        c, key = s.st[root] if root == "q" else (s.st, root)
        out = [key]
        for step in steps:
            c = c[key]
            key = step[1] if step[0] == "f" else s.ev(step[1])
            if step[0] == "i" and not 0 <= key < len(c):
                raise Panic(step[2])
            out.append(key)
        return out

    def at(s, pl, keys):  # (container, key) of a place whose keys were read, in the containers as they are now
        c, key = s.st[pl[1]] if pl[1] == "q" else (s.st, pl[1])
        for k in keys[1:]:
            c, key = c[key], k
        return c, key

    def cell(s, pl):  # (container, key) of a place: the indices read from the left, each checked as it is read
        return s.at(pl, s.keys(pl))

    def base(s, b):
        """The window (the array, the first index, the end) that a base is: a slice is a window of the array of its base (the place itself, not a copy), `if` and `match` take
        one arm, a block runs its statements first (§3.5, §5.3: a view reads the place it was made of)."""
        k = b[0]
        if k == "bp":
            c, key = s.cell(b[1])
            return c[key], 0, len(c[key])
        if k == "bsl":
            a, lo0, hi0 = s.base(b[1])
            lo = s.ev(b[2])
            hi = s.ev(b[3])
            if not 0 <= lo <= hi <= hi0 - lo0:
                raise Panic(b[4])
            return a, lo0 + lo, lo0 + hi
        if k == "bif":
            return s.base(b[2] if s.cond(b[1]) else b[3])
        if k == "bblk":
            s.run(b[1])
            return s.base(b[2])
        if k == "bel":  # the array that a place of the window holds
            c, key = s.vcell(b[1], b[2])
            return c[key], 0, len(c[key])
        if k == "btm":  # a temporary array
            a = s.ev(b[1])
            return a, 0, len(a)
        if k == "bmt":
            tag, n = s.ev(b[1])
            if tag < 2:
                s.st[b[2][tag]] = n
            return s.base(b[3][tag])
        raise AssertionError(k)

    def vcell(s, b, steps):  # (container, key) of the steps of a base; the first step is an index of the window
        a, lo, hi = s.base(b)
        i = s.ev(steps[0][1])
        if not 0 <= i < hi - lo:
            raise Panic(steps[0][2])
        c, key = a, lo + i
        for step in steps[1:]:
            c = c[key]
            key = step[1] if step[0] == "f" else s.ev(step[1])
            if step[0] == "i" and not 0 <= key < len(c):
                raise Panic(step[2])
        return c, key

    def log(s, d):
        s.st["log"] = (s.st["log"] % 100000000) * 10 + d

    def cond(s, c):
        if c[0] in ("and", "or"):
            a = s.cond(c[1])
            return (a and s.cond(c[2])) if c[0] == "and" else (a or s.cond(c[2]))
        a, b = s.ev(c[1]), c[2] if isinstance(c[2], int) else s.ev(c[2])  # the right side is a number or an expression
        return a > b if c[0] == "gt" else a < b

    def ev(s, e):
        k, st = e[0], s.st
        if k in ("n", "nine", "zero"):
            return e[1] if k == "n" else 9 if k == "nine" else 0
        if k == "v":
            return st[e[1]]
        if k == "rd":
            c, key = s.cell(e[1])
            return c[key]
        if k == "add":
            a = s.ev(e[1])
            return a + s.ev(e[2])
        if k == "mod":
            return s.ev(e[1]) % e[2]
        if k == "div":
            a, b = s.ev(e[1]), s.ev(e[2])
            if b == 0:
                raise Panic(e[3])
            return a // b
        if k in ("tick", "boom", "try"):
            s.log(e[1])
            if k == "boom":
                raise Panic(e[2])
            if k == "try" and e[1] > 5:
                raise Exit("fail")
            return e[1]
        if k in ("next", "next3"):
            st["k"] += 1
            return st["k"] % 3 if k == "next3" else st["k"]
        if k in ("nextp", "vnext"):  # `next(inout <place>)`; `vnext(inout r)`, `vbump(inout r)`: the callee writes `r.k`
            c, key = s.cell(e[1]) if k == "nextp" else (st["r"], "k")
            c[key] += 1
            return c[key]
        if k == "bump":  # `bump(inout <place>)`, a call of a statement that writes the place and returns nothing
            c, key = s.cell(e[1])
            c[key] += 1
            return 0
        if k == "tryp":  # `rs[i][j]?`: the place is read once; an `Err` leaves the function
            c, key = s.cell(e[1])
            tag, v = c[key]
            if tag:
                raise Exit("fail")
            return v
        if k == "tf":  # `w.1` of the tuple that `w` holds
            return st[e[1]][e[2]]
        if k == "peek":  # the place is read where the argument stands, its last digit goes to `log`
            c, key = s.cell(e[1])
            s.log(c[key] % 10)
            return c[key]
        if k == "mke":
            a = s.ev(e[1])
            return (a % 3, s.ev(e[2]))
        if k == "mt":  # `match <enum> { A(m) => .., B(m) => .., C => .. }`: the payload is a Copy binding, the value it has when the arm is chosen
            tag, n = s.ev(e[1])
            if tag < 2:
                st[e[2][tag]] = n
            return s.ev(e[3][tag])
        if k == "apl":  # `first(<literal>, d)`, `rowv([..], d)`: the literal is a value built where the argument stands
            q, d = s.ev(e[2]), s.ev(e[3])
            return q["a"] % 1000 * 10 + d % 1000 if e[1] == "first" else q[0] % 1000 + q[1] % 1000 * 10 + d % 1000
        if k == "mix":
            a, b = s.ev(e[1]), s.ev(e[2])
            return ((a % 1000) * 7 + b % 1000) * 7 + s.ev(e[3]) % 1000
        if k == "mkp":
            d = s.ev(e[1])
            return pt(d, d + 1)
        if k == "slit":
            a = s.ev(e[1])
            return pt(a, s.ev(e[2]))
        if k in ("arr", "tup"):
            return [s.ev(x) for x in e[1]]
        if k == "proj":  # `(P { a: x, b: y }).a`, `(x, y).1`, `[x, y, z][2]`: every element is evaluated, in order, and one is taken
            return s.ev(e[1])[e[2]]
        if k == "rdagg":
            c, key = s.cell(e[1])
            return copy.deepcopy(c[key])
        if k == "spc":  # `sumw(<base>, d)`: the window is an argument (a `Span`), its elements are read in the call, after the other argument
            a, lo, hi = s.base(e[1])
            d = s.ev(e[2])
            return a[lo] % 1000 + a[lo + 1] % 1000 * 3 + d % 1000 * 7
        if k == "brd":  # a read through a base: a window of an array, then the steps from the first index of the window
            c, key = s.vcell(e[1], e[2])
            return c[key]
        if k == "fcall":  # `f(inout x, v)`: the arguments from the left, then the call; a function of the case reads its parameters and its own locals only, so the value of an `inout` one goes in and comes out
            params, stmts, ret = s.fns[e[1]]
            got = [s.cell(a[1]) if a[0] == "inout" else s.ev(a[1]) for a in e[2]]
            scope = {nm: (got[i][0][got[i][1]] if mode == "inout" else got[i]) for i, (mode, nm) in enumerate(params)}
            saved, s.st = s.st, scope
            s.run(stmts)
            v = s.ev(ret)
            s.st = saved
            for i, (mode, nm) in enumerate(params):
                if mode == "inout":
                    got[i][0][got[i][1]] = scope[nm]
            return v
        if k == "wr":  # the place (or the view), then the value, then the call
            tgt = e[2]
            if tgt[0] == "planar":  # `put2(inout [a, b], v)`: the places from the left
                cells = [s.cell(pl) for pl in tgt[1]]
                v = s.ev(e[3])
                for i, (c, key) in enumerate(cells):
                    c[key][:] = [v + i] * len(c[key])
                return v
            c, key = s.cell(tgt[1] if tgt[0] == "view" else tgt)
            if tgt[0] == "view":
                lo, hi = s.ev(tgt[2]), s.ev(tgt[3])
                if not 0 <= lo <= hi <= len(c[key]):
                    raise Panic(tgt[4])
            v = s.ev(e[3])
            if tgt[0] == "view":
                c[key][lo:hi] = [v] * (hi - lo)
            else:
                WRITE[e[1]](c, key, v)
            return v
        if k == "bor":  # the aggregate is read where the argument is
            c, key = s.cell(e[2])
            q, d = copy.deepcopy(c[key]), s.ev(e[3])
            return q["a"] % 1000 * 10 + d % 1000 if e[1] == "first" else q[0] % 1000 + q[1] % 1000 * 10 + d % 1000
        if k == "blk":
            s.run(e[1])
            return s.ev(e[2])
        if k == "if":
            return s.ev(e[2]) if s.cond(e[1]) else s.ev(e[3])
        if k in ("ifc", "ifb"):
            return 1 if (s.cond(e[1]) if k == "ifc" else st[e[1]]) else 0
        if k == "ex":  # `if k > c { <exit> } else { 4 }`
            if st["k"] > e[2]:
                raise Exit(e[1])
            return 4
        raise AssertionError(k)

    def body(s, stmts):  # False when the body ends with a `break`
        s.steps += 1
        try:
            s.run(stmts)
        except Exit as x:
            if x.args[0] == "brk":
                return False
            if x.args[0] != "cnt":
                raise
        return True

    def run(s, stmts):
        st = s.st
        for x in stmts:
            k = x[0]
            if k in ("let", "var"):
                st[x[1]] = s.ev(x[2]) if k == "let" else x[2]
            elif k == "letb":
                st[x[1]] = s.cond(x[2])
            elif k == "asg":  # the place's indices and checks, the value, then the write where the place is now (§3.5)
                keys = s.keys(x[1])
                v = s.ev(x[2])
                c, key = s.at(x[1], keys)
                c[key] = v
            elif k in ("call", "disc"):  # a call alone as a statement, `let _ = <value>`
                s.ev(x[1])
            elif k == "ifx":  # `if k < c { <exit> }`
                if st["k"] < x[2]:
                    raise Exit(x[1])
            elif k == "obs2":  # `t` from a literal of scalars that was bound
                st["t"] = OBS2[x[2]][1](st[x[1]])
            elif k == "alias":  # a local is not the origin of a borrow (§5.4): `q` is the value when it is bound
                c, key = s.cell(x[2])
                st["q"] = ({"v": copy.deepcopy(c[key])}, "v")
            elif k == "obs":  # `t` from a literal that was bound
                v = st[x[1]]
                st["t"] = v[0]["a"] % 1000 * 100 + v[2]["b"] % 1000 if x[2] == "arr" else v[0]["a"] % 1000 * 100 + v[1]
            elif k == "while":
                while s.cond(x[1]) and s.body(x[2]):
                    pass
            elif k == "each":  # `for s in <place>`: the place is read once; the body writes nothing of it (E0715)
                c, key = s.cell(x[1])
                for st["s"] in list(c[key]):
                    if not s.body(x[2]):
                        break
            elif k == "for":  # ("for", lo, hi, body[, inclusive[, the name of the variable]]): the ends are evaluated once, `lo` then `hi`, before the first iteration (§3.5)
                name, more = x[5] if len(x) > 5 else "j", 1 if len(x) > 4 and x[4] else 0
                if s.again:
                    i = lo = s.ev(x[1])
                    while i < s.ev(x[2]) + more and i < lo + 200:  # the cap: an end that the body writes may never be reached
                        st[name] = i
                        if not s.body(x[3]):
                            break
                        i += 1
                    continue
                lo, hi = s.ev(x[1]), s.ev(x[2])
                for st[name] in range(lo, hi + more):
                    if not s.body(x[3]):
                        break
            elif k == "decl":  # `var tt = new_tt()`
                st[x[1]] = copy.deepcopy(LOCALS[x[1]])
            elif k == "dlet":  # `let (da, db) = tt[i][j]`, `let P { a: da, b: db } = ws[i].ps[j]`: the place is read once, the names hold what it held
                c, key = s.cell(x[1])
                v = c[key]
                st["da"], st["db"] = (v["a"], v["b"]) if x[2] == "st" else (v[0], v[1])
            elif k == "dobs":
                st["t"] = st["da"] * 100 + st["db"]
            elif k == "mtch":  # `match <place> { pattern if guard => body, .. }`: the place is read once, the arms are tried in order, a guard that is false goes on to the next arm
                v = s.ev(x[1])
                for pat, guard, body in x[2]:
                    if pat[0] == "lit" and v != pat[1]:
                        continue
                    if pat[0] == "bind":
                        st[pat[1]] = v
                    if pat[0] == "pst":
                        st[pat[1]], st[pat[2]] = v["a"], v["b"]
                    if guard is not None and not s.cond(guard):
                        continue
                    s.run(body)
                    break
                else:
                    raise AssertionError("no arm")
            elif k == "ife":
                s.run(x[2] if s.cond(x[1]) else x[3])
            elif k == "loop":
                for _ in range(x[1]):
                    if not s.body(x[2]):
                        break
            else:
                raise AssertionError(k)


def expect(case, again=False):
    """("val", the value of the end state, of the `return` or of the `?`) or ("panic", the uid of the first panic)."""
    r = Run(case.get("ext"), case.get("fns", ()), again)
    try:
        r.run(case["stmts"])
    except Panic as p:
        return ("panic", p.args[0])
    except Exit:
        pass
    return ("val", fold(r.st))


# ---- the text: the marks `\x01uid\x02` stand where a panic is reported, `strip` takes them out ----
def M(u):
    return f"\x01{u}\x02"


ATOM = {"fcall", "spc", "brd", "n", "v", "rd", "rdagg", "tick", "next", "next3", "nine", "zero", "boom", "wr", "bor", "mix", "mkp", "try", "nextp", "vnext", "peek", "mke", "apl", "tf", "proj"}
BARE = {"add": ATOM | {"div"}, "mod": ATOM | {"mod"}, "cmp": ATOM | {"div", "mod", "add"}}  # what stands without parentheses as an operand
IND = [2]  # the indentation of the statement that is written
FNAME = ["c0"]  # the name of the function of the case that is written: `c3`, its functions of `fns` are `c3_f0`, ...


def EXIT(kind):
    return dict(ret="return " + FOLDS[0], brk="break", cnt="continue")[kind]


def tx(pl):
    _, root, steps = pl
    out = "".join(M(s[2]) for s in steps if s[0] == "i") + root
    return out + "".join("." + s[1] if s[0] == "f" else "[" + pe(s[1]) + "]" for s in steps)


OWN = {"div": 3, "boom": 2, "view": 4}  # the field of a node that is its own mark: the node is the whole of its text (a panic of it is the whole text)


def pa(e, ctx):
    text = pe(e)
    if e[0] in BARE[ctx]:
        return text
    own = M(e[OWN[e[0]]]) if e[0] in OWN else ""  # the span of a panic of the whole text is the parentheses and the text (§18.1): its mark is before the `(`
    assert text.startswith(own)
    return own + "(" + text[len(own) :] + ")"


def pc(c):
    if c[0] in ("and", "or"):
        return "(" + pc(c[1]) + (") && (" if c[0] == "and" else ") || (") + pc(c[2]) + ")"
    return f"{pa(c[1], 'cmp')} {'>' if c[0] == 'gt' else '<'} {c[2] if isinstance(c[2], int) else pa(c[2], 'cmp')}"


def block(inner):  # `{` a line `}`: what `onsa fmt` makes of an arm that is an `if`
    base = IND[0]
    IND[0] += 2
    text = "{\n" + " " * IND[0] + inner() + "\n" + " " * base + "}"
    IND[0] = base
    return text


def arm(e):
    if e[0] == "blk":
        return pe(e)
    text = "{ " + pe(e) + " }"
    return block(lambda: pe(e)) if e[0] in ("if", "ifc", "ifb") or "\n" in text else text


def pe(e):
    k = e[0]
    if k in ("n", "v"):
        return str(e[1])
    if k in ("nine", "zero"):
        return k + "()"
    if k in ("rd", "rdagg"):
        return tx(e[1])
    if k == "add":
        return (pe(e[1]) if e[1][0] == "add" else pa(e[1], "add")) + " + " + pa(e[2], "add")
    if k == "mod":
        return pa(e[1], "mod") + f" % {e[2]}"
    if k == "div":
        return M(e[3]) + pe(e[1]) + " / " + pe(e[2])
    if k == "tick":
        return f"tick(inout log, {e[1]})"
    if k == "boom":
        return M(e[2]) + f"boom(inout log, {e[1]})"
    if k in ("next", "next3"):
        return f"{k}(inout k)"
    if k == "try":
        return f"chk(inout log, {e[1]})?"
    if k in ("mix", "mkp", "mke"):
        return k + "(" + ", ".join(pe(x) for x in e[1:]) + ")"
    if k == "nextp":
        return f"next(inout {tx(e[1])})"
    if k == "vnext":
        return f"{e[1]}(inout r)"
    if k == "bump":
        return f"bump(inout {tx(e[1])})"
    if k == "tf":
        return f"{e[1]}.{e[2]}"
    if k == "fcall":
        return f"{FNAME[0]}_f{e[1]}(" + ", ".join(("inout " + tx(a[1])) if a[0] == "inout" else pe(a[1]) for a in e[2]) + ")"
    if k == "tryp":
        return tx(e[1]) + "?"
    if k == "peek":
        return f"peek(inout log, {tx(e[1])})"
    if k == "apl":
        return f"{e[1]}({pe(e[2])}, {pe(e[3])})"
    if k == "mt":
        pat = [f"E.A({e[2][0]})", f"E.B({e[2][1]})", "E.C"]
        return f"match {pe(e[1])} {{ " + ", ".join(f"{pat[i]} => {pe(a)}" for i, a in enumerate(e[3])) + " }"
    if k == "slit":
        return "P { a: " + pe(e[1]) + ", b: " + pe(e[2]) + " }"
    if k in ("arr", "tup"):
        return ("[" if k == "arr" else "(") + ", ".join(pe(x) for x in e[1]) + ("]" if k == "arr" else ")")
    if k == "proj":
        lit = e[1]
        return "(" + pe(lit) + ")." + e[2] if lit[0] == "slit" else pe(lit) + (f".{e[2]}" if lit[0] == "tup" else f"[{e[2]}]")
    if k == "view":
        return M(e[4]) + tx(e[1]) + f".slice({pe(e[2])}, {pe(e[3])})"
    if k == "brd":
        return "".join(M(x[2]) for x in e[2] if x[0] == "i") + bt(e[1]) + tail(e[2])
    if k == "spc":
        return f"sumw({bt(e[1])}, {pe(e[2])})"
    if k == "wr":
        tgt = pe(e[2]) if e[2][0] == "view" else "[" + ", ".join(map(tx, e[2][1])) + "]" if e[2][0] == "planar" else tx(e[2])
        return f"{e[1]}(inout {tgt}, {pe(e[3])})"
    if k == "bor":
        return f"{e[1]}({tx(e[2])}, {pe(e[3])})"
    if k == "blk":
        base = IND[0]
        inner = "".join(ps(x, base + 2) for x in e[1])  # `ps` leaves `IND` where its last statement was
        IND[0] = base + 2
        inner += " " * (base + 2) + pe(e[2])
        IND[0] = base
        return "{\n" + inner + "\n" + " " * base + "}"
    if k == "if":
        return f"if {pc(e[1])} {arm(e[2])} else {arm(e[3])}"
    if k in ("ifc", "ifb"):
        return f"if {pc(e[1]) if k == 'ifc' else e[1]} {{ 1 }} else {{ 0 }}"
    if k == "ex":
        return f"if k > {e[2]} {{ {EXIT(e[1])} }} else {{ 4 }}"
    raise AssertionError(k)


def tail(steps):  # the steps after a base: `[i]`, `.a`
    return "".join("." + x[1] if x[0] == "f" else "[" + pe(x[1]) + "]" for x in steps)


def blkt(stmts, last):  # a block whose value is text that `last` makes at the indentation of the block
    base = IND[0]
    inner = "".join(ps(x, base + 2) for x in stmts)
    IND[0] = base + 2
    inner += " " * (base + 2) + last()
    IND[0] = base
    return "{\n" + inner + "\n" + " " * base + "}"


def barm(b):  # the arm of an `if` or a `match` that is a base: `{ base }`, or a block that has statements
    if b[0] == "bblk":
        return blkt(b[1], lambda: bt(b[2]))
    text = "{ " + bt(b) + " }"
    return block(lambda: bt(b)) if "\n" in text else text


def bt(b):
    """The text of a base (what stands before the first index): a place, a slice of a base, `(if ..)`, `({ .. })`, `(match ..)`, the element of a base that is an array, a temporary array."""
    k = b[0]
    if k == "bp":
        return tx(b[1])
    if k == "bsl":
        return M(b[4]) + bt(b[1]) + f".slice({pe(b[2])}, {pe(b[3])})"
    if k == "bif":
        return f"(if {pc(b[1])} {barm(b[2])} else {barm(b[3])})"
    if k == "bblk":
        return "(" + barm(b) + ")"
    if k == "bel":
        return "".join(M(x[2]) for x in b[2] if x[0] == "i") + bt(b[1]) + tail(b[2])
    if k == "btm":
        return pe(b[1])
    if k == "bmt":
        pat = [f"E.A({b[2][0]})", f"E.B({b[2][1]})", "E.C"]
        return f"(match {pe(b[1])} {{ " + ", ".join(f"{pat[i]} => {bt(a)}" for i, a in enumerate(b[3])) + " })"
    raise AssertionError(k)


def ps(x, ind):
    IND[0] = ind
    k, sp = x[0], " " * ind
    sub = lambda stmts: "".join(ps(y, ind + 2) for y in stmts)  # noqa: E731
    if k in ("let", "asg", "letb", "alias"):
        lhs = {"let": f"let {x[1]}", "letb": f"let {x[1]}", "alias": f"let {x[1]}", "asg": tx(x[1]) if k == "asg" else ""}[k]
        rhs = {"let": lambda: pe(x[2]), "asg": lambda: pe(x[2]), "letb": lambda: pc(x[2]), "alias": lambda: tx(x[2])}[k]()
        return f"{sp}{lhs} = {rhs}\n"
    if k == "var":
        return f"{sp}var {x[1]}: U32 = {x[2]}\n"
    if k == "obs":
        return f"{sp}t = " + (f"({x[1]}[0].a % 1000) * 100 + ({x[1]}[2].b % 1000)" if x[2] == "arr" else f"({x[1]}.0.a % 1000) * 100 + {x[1]}.1") + "\n"
    if k == "call":
        return f"{sp}{pe(x[1])}\n"
    if k == "disc":
        return f"{sp}let _ = {pe(x[1])}\n"
    if k == "ifx":
        return f"{sp}if k < {x[2]} {{ {EXIT(x[1])} }}\n"
    if k == "obs2":
        return f"{sp}t = {OBS2[x[2]][0].format(x[1])}\n"
    if k == "decl":
        return f"{sp}var {x[1]} = {LOCAL_FN[x[1]]}()\n"
    if k == "dlet":
        return f"{sp}let {'(da, db)' if x[2] == 'tup' else 'P { a: da, b: db }'} = {tx(x[1])}\n"
    if k == "dobs":
        return f"{sp}t = da * 100 + db\n"
    if k == "mtch":
        arms = ""
        for pat, guard, body in x[2]:
            head = {"any": lambda: "_", "lit": lambda: str(pat[1]), "bind": lambda: pat[1], "pst": lambda: f"P {{ a: {pat[1]}, b: {pat[2]} }}"}[pat[0]]()
            head += f" if {pc(guard)}" if guard is not None else ""
            one = "".join(ps(y, 0) for y in body).strip("\n") if len(body) == 1 else "\n"  # one statement that is one line: `{ n = 1 }`, as `onsa fmt` writes it
            if "\n" not in one and len(sp) + 2 + len(head) + len(one) < 80:
                arms += f"{sp}  {head} => {{ {ps(body[0], 0).strip(chr(10))} }},\n"
            else:
                arms += f"{sp}  {head} => {{\n" + "".join(ps(y, ind + 4) for y in body) + f"{sp}  }},\n"
        IND[0] = ind
        return f"{sp}match {pe(x[1])} {{\n{arms}{sp}}}\n"
    if k == "while":
        return f"{sp}while {pc(x[1])} {{\n{sub(x[2])}{sp}}}\n"
    if k == "each":
        return f"{sp}for s in {tx(x[1])} {{\n{sub(x[2])}{sp}}}\n"
    if k == "for":
        return f"{sp}for {x[5] if len(x) > 5 else 'j'} in {pe(x[1])} {'..=' if len(x) > 4 and x[4] else '..<'} {pe(x[2])} {{\n{sub(x[3])}{sp}}}\n"
    if k == "ife":
        return f"{sp}if {pc(x[1])} {{\n{sub(x[2])}{sp}}} else {{\n{sub(x[3])}{sp}}}\n"
    if k == "loop":
        return f"{sp}for _ in 0 ..< {x[1]} {{\n{sub(x[2])}{sp}}}\n"
    raise AssertionError(k)


# ---- building the cases ----
PLACES = {"S": ["xs:I", "g:II", "h:III", "ps:Ia", "ps:Ib", "p:a", "p:b", "ws:Im", "ws:IpIa", "ws:IpIb"], "P": ["ps:I", "p:", "ws:IpI"], "W": ["ws:I"], "R": ["g:I", "h:II"], "R2": ["h:I"]}
PLACES_X = {**PLACES, "S": PLACES["S"] + ["r:wIpIa", "r:wIpIb", "r:wIm", "r:k"], "P": PLACES["P"] + ["r:wIpI"], "W": PLACES["W"] + ["r:wI"], "E": ["r:eI"]}  # with `r`
# the arrays that a view is made of (the axis `view`): the type of the elements (`U` a number, `R` a row of numbers, `P` a `P`, `W` a `W`), the places of the arrays (the notation of `PLACES`), the length of each
VARRAYS = {"U": [("xs:", 4), ("g:I", 3), ("h:II", 3)], "R": [("g:", 3), ("h:I", 3)], "P": [("ps:", 3), ("ws:Ip", 3)], "W": [("ws:", 3)]}
VARRAYS_X = {**VARRAYS, "P": VARRAYS["P"] + [("r:wIp", 3)], "W": VARRAYS["W"] + [("r:w", 3)]}  # with `r`
FIELD = {"a": "a", "b": "b", "m": "m", "p": "ps", "w": "ws", "k": "k", "e": "es"}
CALLEE_TYPE = {"set_to": "S", "set_pa": "P", "set_p": "P", "set_wm": "W", "set_wp": "W", "set_e": "E"}


def nodes(e):
    if isinstance(e, (tuple, list)):
        if isinstance(e, tuple) and e and isinstance(e[0], str):
            yield e
        for x in e:
            yield from nodes(x)


def path(pl):  # a place as a tuple: the root, then `("f", name)` and `("i",)` (every index overlaps every index, §5.2)
    return (pl[1],) + tuple(("f", x[1]) if x[0] == "f" else ("i",) for x in pl[2])


def spath(steps):  # the path of the steps after a base
    return tuple(("f", x[1]) if x[0] == "f" else ("i",) for x in steps)


def bpaths(b):  # the paths of the places that a base is made of, an arm or a tail that may be taken included (the slice of a view is not a step: it is the place)
    k = b[0]
    if k == "bp":
        return {path(b[1])}
    if k in ("bsl", "bblk"):
        return bpaths(b[1] if k == "bsl" else b[2])
    if k == "bif":
        return bpaths(b[2]) | bpaths(b[3])
    if k == "bmt":
        return set().union(*map(bpaths, b[3]))
    if k == "bel":
        return {p + spath(b[2]) for p in bpaths(b[1])}
    return set()


def tpaths(t):  # the paths that the target of a call names: a place, a view of a place, a planar literal of places
    return {path(t)} if t[0] == "pl" else tpaths(t[1]) if t[0] == "view" else set().union(*map(tpaths, t[1]))


def clash(a, b):  # one path of the sets is a prefix of one of the other
    return any(all(x == y for x, y in zip(p, q)) for p in a for q in b)


def writes(e):
    """The paths that evaluating `e` writes (`log` and `k` are roots)."""
    out = set()
    for n in nodes(e):
        if n[0] in ("tick", "boom", "try", "peek"):
            out.add(("log",))
        elif n[0] in ("nextp", "bump"):
            out.add(path(n[1]))
        elif n[0] == "vnext":
            out.add(("r",))
        elif n[0] in ("next", "next3"):
            out.add(("k",))
        elif n[0] == "wr":
            out |= tpaths(n[2])
        elif n[0] == "fcall":
            out |= {path(a[1]) for a in n[2] if a[0] == "inout"}
        elif n[0] == "asg":
            out.add(path(n[1]))
    return out


def reads(e):  # the paths that evaluating `e` reads: a place or a local that is read, a place that an argument holds
    return {path(n[1]) for n in nodes(e) if n[0] in ("rd", "rdagg", "peek", "tryp")} | {p + spath(n[2]) for n in nodes(e) if n[0] == "brd" for p in bpaths(n[1])} | {p + (("i",),) for n in nodes(e) if n[0] == "spc" for p in bpaths(n[1])} | {(n[1],) for n in nodes(e) if n[0] == "v"} | {path(n[2]) for n in nodes(e) if n[0] == "bor"}


def held(e):  # the paths that a plain place held as an argument names: a read, or the tail of an `if` arm or a block
    k = e[0]
    return {p + spath(e[2]) for p in bpaths(e[1])} if k == "brd" else {path(e[1])} if k == "rd" else {(e[1],)} if k == "v" else held(e[2]) | held(e[3]) if k == "if" else held(e[2]) if k == "blk" else set().union(*map(held, e[3])) if k == "mt" else set()


def legal(case):
    """No window of §3.5/§5.2 is broken, by the paths of the places: in a call, an argument that holds a place (an `inout` or borrowed place, or a
    plain place read) is not written by another argument, and an `inout` place is not read as a plain place by another; an index does not write
    its base (S-1275); the right-hand side may read an indexed destination but may not write it (S-1295);
    the places of a planar literal do not overlap."""
    for n in nodes(case["stmts"]):
        if n[0] == "asg" and any(step[0] == "i" for step in n[1][2]) and clash(tpaths(n[1]), writes(n[2])):
            return False
        if n[0] == "peek" and clash({("log",)}, writes(n[1])):  # `inout log` and an index that writes `log`
            return False
        if n[0] in ("mix", "mke", "apl", "wr", "bor", "view"):
            tgt = n[2] if n[0] in ("wr", "bor") else n[1] if n[0] == "view" else None
            args = [tgt] + list(n[3:] if n[0] in ("wr", "bor") else n[2:4]) if tgt else list(n[2:4] if n[0] == "apl" else n[1:])
            hold = [tpaths(tgt) if i == 0 and tgt else held(a) for i, a in enumerate(args)]
            if n[0] == "wr" and clash(tpaths(tgt), hold[1]):
                return False
            if any(clash(hold[i], writes(a)) for i in range(len(args)) for j, a in enumerate(args) if i != j):
                return False
        if n[0] in ("brd", "bel") and any(x[0] == "i" and clash({p + spath(n[2][:j]) for p in bpaths(n[1])}, writes(x[1])) for j, x in enumerate(n[2])):  # an index of a view writes the place it is a view of (E0702, §3.5)
            return False
        if n[0] == "spc" and (clash(bpaths(n[1]), writes(n[2])) or clash(held(n[2]), writes(n[1]))):  # the window is held as an argument, with the other one: neither writes what the other holds
            return False
        if n[0] == "bsl" and clash(bpaths(n[1]), writes(n[2]) | writes(n[3])):  # so does a bound of the slice
            return False
        if n[0] == "each" and clash({path(n[1])}, writes(n[2])):  # E0715: the body does not write the place that is iterated
            return False
        if n[0] == "mtch" and n[1][0] in ("rd", "rdagg") and any(a[1] is not None and clash({path(n[1][1])}, writes(a[1])) for a in n[2]):  # E0715: a guard does not write the place that is matched (an arm body may, §7)
            return False
        if n[0] == "planar" and any(clash({path(a)}, {path(b)} | writes(b)) for i, a in enumerate(n[1]) for j, b in enumerate(n[1]) if i != j):
            return False
        if n[0] == "pl" and any(x[0] == "i" and clash({path(("pl", n[1], n[2][:j]))}, writes(x[1])) for j, x in enumerate(n[2])):
            return False
    return True


def effects(e):
    """(reads, writes) of evaluating `e`: the places and locals it reads, the places it writes (`log` for a call that logs) and `("panic",)` for a form that may panic."""
    w = writes(e) | ({("panic",)} if any(is_panic(n) for n in nodes(e)) else set())
    return reads(e), w


def sens(case):
    """How much of a case depends on the order of §3.5: the pairs of siblings (two operands, two arguments, two statements, a statement and the value
    of a block, two steps of a place, the scrutinee and an arm), at any depth, such that one of the two writes what the other reads or writes (the
    log and the first panic included). A normalization that takes the wrong earlier child, or none, changes the value of such a pair."""
    kids = lambda x: [y for y in (x if isinstance(x, list) else x[1:]) if isinstance(y, (tuple, list))]  # noqa: E731

    def pairs(x):  # one arm of an `if` or a `match` is taken: the arms are not siblings
        if isinstance(x, tuple) and x[0] == "mt":
            return [(x[1], arm) for arm in x[3]]
        if isinstance(x, tuple) and x[0] == "mtch":  # the place is read before the guards and the bodies; one arm is taken
            return [(x[1], arm) for arm in x[2]]
        ks = kids(x)
        if isinstance(x, tuple) and x[0] in ("if", "ife"):
            return [(ks[0], k) for k in ks[1:]]
        return [(ks[i], ks[j]) for i in range(len(ks)) for j in range(i + 1, len(ks))]

    def walk(x):
        yield x
        for y in [x[1]] + list(x[3]) if isinstance(x, tuple) and x[0] == "mt" else kids(x):
            yield from walk(y)

    n = 0
    for x in walk(case["stmts"]):
        for a, b in pairs(x):
            (ra, wa), (rb, wb) = effects(a), effects(b)
            n += bool(clash(wa, rb) or clash(ra, wb) or clash(wa, wb))
    return n


class G:
    """The random choice of the forms of one case; `panic` lets the forms panic, `exits` is the exits that may stand in a value.
    `nest` (the position `nest`): the values nest to the depth the context is given, with a budget of the forms that are made, and a literal that is taken apart
    (`proj`); `wrap` (the axis `_w`): the chance that a value or an index is wrapped in `({ statements; value })`; `view` (the axis `_v`): the chance that a read of a place
    is a read through a view (`vrd`), and the chance of the wrap is 0.2 too."""

    def __init__(s, rnd, panic, exits, ext=False, nest=False, wrap=0.0, view=0.0):
        s.r, s.panic, s.exits, s.u, s.dc, s.ext = rnd, panic, exits, 0, rnd.randint(0, 8), ext
        s.pl = PLACES_X if ext else PLACES
        s.nest, s.wrap, s.budget, s.view = nest, wrap, 10, view
        s.fns, s.tag_parts = [], []  # the functions of the case (`forend`: a function whose parameter is the end of a `for`)
        s.tag = ""  # the form of a case of `ONCE` (the shape of the place and the variable that its index reads): the signature of `pick --failed`

    def uid(s):
        s.u += 1
        return s.u

    def digit(s):  # the digit that a call puts in `log`: distinct, so the order of the calls is seen
        s.dc += 1
        return s.dc % 9 + 1

    def pick(s, table):
        return s.r.choices([k for k, _ in table], [w for _, w in table])[0]

    def boom(s):
        return ("boom", s.digit(), s.uid())

    def div(s):
        return ("div", ("n", 7), ("zero",), s.uid())

    def idx(s, d, hot=False):  # `hot`: the index reads `k`, so a later argument that writes `k` is seen
        if hot:
            return ("mod", ("v", "k"), 3)
        return s.W(s.idx0(d), d)

    def idx0(s, d):
        c = s.pick([("lit", 4), ("kmod", 4), ("next3", 3), ("modv", (5 if s.nest else 2) if d else 0), ("bad", 3 if s.panic else 0)] + ([("vk", 6), ("vnx", 2)] if s.ext else []))
        if c in ("vk", "vnx"):  # the index is read from `r.k`, or written by a callee of `r`
            return ("mod", ("rd", ("pl", "r", [("f", "k")])) if c == "vk" else ("vnext", s.r.choice(["vnext", "vbump"])), 3)
        if c == "lit":
            return ("n", s.r.randint(0, 2))
        if c == "kmod":
            return ("mod", ("v", "k"), 3)
        if c == "next3":
            return ("next3",)
        return ("mod", s.val(d - 1), 3) if c == "modv" else s.r.choice([("nine",), s.boom(), s.div()])

    def mkpl(s, spec, d, hot=False):
        root, path = spec.split(":")
        return ("pl", root, [("i", s.idx(d, hot), s.uid()) if c == "I" else ("f", FIELD[c]) for c in path])

    def place(s, ty, d, under=None, hot=False):
        return s.mkpl(s.r.choice([t for t in s.pl[ty] if under in (None, t.split(":")[0])]), d, hot)

    def rd(s, d, under=None):  # a read of a place of the numbers: through a view with the chance `view`
        if s.view and s.r.random() < s.view:
            if e := s.vrd(d, under, s.r.random() < 0.5):
                return e
        return ("rd", s.place("S", d, under))

    # ---- the axis `view`: a read through a base that is a slice, a block, an `if`, a `match`, a temporary array (the chain of §5.3, W8-03 C4b3t)
    def bound(s, v, d):  # the bound of a slice: a number, or the number and a value that is not seen (`3 + (<value>) % 1`): the value may have an effect
        return ("add", ("n", v), ("mod", s.val(d - 1), 1)) if d > 0 and s.r.random() < 0.25 else ("n", v)

    def widx(s, d, n):  # an index of a window of the length n: the forms of an index, kept in the window (a panic of the window itself is not made)
        e = s.idx0(d)
        e = s.boom() if e == ("nine",) else e
        e = ("n", s.r.randint(0, n - 1)) if e[0] == "n" else e
        return s.W(e if n == 3 or e[0] in ("boom", "div") or e[0] == "n" else ("mod", e, n), d)

    def eidx(s, d, n):
        """An index with an effect, in the range of n: a call that writes `k` (or `r.k`), a block that writes `k` (`({ k = 2; k }) % 3`)."""
        c = s.pick([("next3", 3), ("vnext", 3 if s.ext else 0), ("blk", 3), ("bump", 2)])
        e = ("next3",) if c == "next3" else ("vnext", s.r.choice(["vnext", "vbump"])) if c == "vnext" else ("blk", [("asg", ("pl", "k", []), ("n", s.r.randint(0, 3)))], ("v", "k")) if c == "blk" else ("blk", [("call", ("bump", ("pl", "k", [])))], ("v", "k"))
        return e if c == "next3" and n == 3 else ("mod", e, n)

    def vsrc(s, t, d, under=None, n=None, sl=False):
        """(a base that is an array of the type t, the length of its window): a slice of a place (the window of the length n if it is given), a slice of a slice, a place, `if`, a block, `match`, a temporary array, the row of a base.
        `sl`: the arms of an `if` or a `match` are slices (a `Span`), the arrays that the arms name differ in type."""
        r = s.r
        specs = [(sp, ln) for sp, ln in (VARRAYS_X if s.ext else VARRAYS)[t] if under in (None, sp.split(":")[0]) and (n is None or n <= ln)]
        forms = [("sl", 10 if specs else 0), ("slsl", 2 if specs and d > 0 else 0), ("pl", 3 if not sl and [1 for _, ln in specs if n in (None, ln)] else 0), ("if", 4 if d > 0 and not under else 0),
                 ("blk", 3 if d > 0 else 0), ("tm", 2 if t == "U" and d > 0 else 0), ("mt", 3 if s.ext and d > 0 and not under else 0), ("el", 2 if t in ("U", "P") and d > 0 and not under and not sl else 0),
                 ("bk", 3 if t == "U" and d > 0 and not under and not sl else 0)]
        c = s.pick(forms)
        if c in ("sl", "slsl", "pl"):
            sp, ln = r.choice([x for x in specs if c != "pl" or n in (None, x[1])])
            pl = ("bp", s.mkpl(sp, d))
            if c == "pl":
                return pl, ln
            m = n or r.choice([2, 2, ln])
            lo = r.randint(0, ln - m)
            if c == "slsl":  # a slice of a slice: the outer one of the length m, taken from an inner one that is longer
                ilo = r.randint(0, ln - m)
                hi0 = r.randint(ilo + m, ln)
                lo = r.randint(0, hi0 - ilo - m)
                inner = ("bsl", pl, s.bound(ilo, d - 1), s.bound(hi0, d - 1), s.uid(), False)
                return ("bsl", inner, s.bound(lo, d - 1), s.bound(lo + m, d - 1), s.uid(), False), m
            bad = s.panic and r.random() < 0.15
            return ("bsl", pl, s.bound(lo, d), s.bound(ln + 1 if bad else lo + m, d), s.uid(), bad), m
        if c == "if":
            m = n or r.choice([2, 2, 3])
            arms = []
            for _ in range(2):
                arms.append(s.vsrc(t, d - 1, None, m, True)[0])
            return ("bif", s.cond(d), arms[0], arms[1]), m
        if c == "blk":
            a, m = s.vsrc(t, d - 1, under, n, sl)
            return ("bblk", s.vstmts(d), a), m
        if c == "tm":
            m = n or 2
            lo = r.randint(0, 3 - m)
            return ("bsl", ("btm", ("arr", [s.val(d - 1) for _ in range(3)])), ("n", lo), ("n", lo + m), s.uid(), False), m
        if c == "mt":  # `(match <enum> { A(m) => .., B(m) => .., C => .. })`: the payload is in the bound of the slice that the arm makes
            m = n or 2
            names = (f"m{s.uid()}", f"m{s.uid()}")
            scrut = ("rdagg", s.place("E", d)) if r.random() < 0.5 else ("mke", s.val(d - 1), s.val(d - 1))
            arms = []
            for i in range(3):
                a, _m = s.vsrc(t, 0, None, m, True)
                if a[0] == "bsl" and i < 2:  # use the payload: `slice(m % 1, 2 + m % 1)`
                    use = lambda x: ("add", x, ("mod", ("v", names[i]), 1))  # noqa: E731
                    a = ("bsl", a[1], use(a[2]), use(a[3]), a[4], a[5])
                arms.append(a)
            return ("bmt", scrut, names, arms), m
        if c == "bk":  # a chain whose bases are blocks: `({ s; ({ t; g })[c] })[i]`
            row = ("bblk", s.vstmts(d), ("bp", s.mkpl(r.choice(["g:", "h:I"]), d)))
            return ("bblk", s.vstmts(d), ("bel", row, [("i", s.widx(d, 3), s.uid())])), 3
        if c == "el":  # the row of a window of rows, the `ps` of a window of `W`s
            a, m = s.vsrc("R" if t == "U" else "W", d - 1, None, None)
            return ("bel", a, [("i", s.widx(d, m), s.uid())] + ([("f", "ps")] if t == "P" else [])), 3
        raise AssertionError(c)

    def sib(s, d, root):
        """A sibling of a read through a view that writes the place the view is of (`root`): a block with assignments of a cell, of a row or of the whole array, or a call with `inout` (a cell, a whole
        array, a view of it)."""
        r = s.r
        lit = lambda: ("n", r.randint(0, 2))  # noqa: E731
        i0 = lambda: ("i", lit(), s.uid())  # noqa: E731
        a3 = lambda: ("arr", [s.val(d - 1) for _ in range(3)])  # noqa: E731
        wide = {"xs": [("xs", [], ("arr", [s.val(d - 1) for _ in range(4)])), ("xs", [i0()], None)], "g": [("g", [i0()], a3()), ("g", [], ("arr", [a3(), a3(), a3()]))],
                "h": [("h", [i0(), i0()], a3()), ("h", [i0()], ("arr", [a3(), a3(), a3()]))], "ps": [("ps", [i0()], ("mkp", s.val(d - 1)))]}.get(root, [])
        c = r.random()
        if c < 0.35 and wide:  # a block that writes more than a cell
            root_, steps, v = r.choice(wide)
            st = [("asg", ("pl", root_, steps), v or s.val(d - 1))] + ([("asg", s.place("S", d, root), s.val(d - 1))] if r.random() < 0.3 else [])
            return ("blk", st, ("n", r.randint(2, 5)))
        if c < 0.45 and root in ("xs", "g", "h"):  # a call that writes the whole array, or a view of it
            callee = r.choice(["set_all", "fill_s"] + (["put3"] if root in ("g", "h") else []))
            if callee == "set_all":
                return ("wr", callee, ("pl", "xs", []), s.val(d - 1)) if root == "xs" else s.wr(d, root)
            if callee == "put3":
                return ("wr", callee, ("pl", "g", []) if root == "g" else s.place("R2", d), s.val(d - 1))
            row = {"xs": ("pl", "xs", []), "g": ("pl", "g", [i0()]), "h": ("pl", "h", [i0(), i0()])}[root]
            return ("wr", callee, ("view", row, ("n", r.randint(0, 1)), ("n", 3), s.uid()), s.val(d - 1))
        if c < 0.75:
            st = [("asg", s.place("S", d, root), s.val(d - 1)) for _ in range(r.randint(1, 2))]
            return ("blk", st, ("n", r.randint(2, 5)))
        return s.wr(d, root)

    def vstmts(s, d):  # the statements of a block that stands before a base
        st = [s.wstmt(d - 1) if s.wrap and s.r.random() < 0.3 else ("asg", s.place("S", d - 1), s.val(d - 1)) for _ in range(s.r.randint(1, 2))]
        ex = [x for x in s.exits if x != "try"]
        if ex and s.r.random() < 0.3:
            st.insert(s.r.choice([0, len(st)]), ("ifx", s.r.choice(ex), s.r.randint(1, 2)))
        return st

    def vrd(s, d, under=None, hot=False):
        """A read through a base: `(if c { a.slice(0, 2) } else { b.slice(1, 3) })[i].ps[j].a`; None if there is no such array under the root."""
        r = s.r
        t = r.choice([t for t in "UURRPPW" if [1 for sp, _ in (VARRAYS_X if s.ext else VARRAYS)[t] if under in (None, sp.split(":")[0])]] or [None])
        if t is None:
            return None
        base, m = s.vsrc(t, d, under)
        if t == "U" and r.random() < 0.15:  # the window is passed as an argument: `sumw(<base>, <value>)`
            return ("spc", base, s.val(d - 1))
        ix = lambda: s.eidx(d, 3) if hot else s.idx(d)  # noqa: E731
        tails = {"U": [[]], "R": [[("i", ix(), s.uid())]], "P": [[("f", "a")], [("f", "b")]],
                 "W": [[("f", "m")], [("f", "ps"), ("i", ix(), s.uid()), ("f", "a")], [("f", "ps"), ("i", ix(), s.uid()), ("f", "b")]]}[t]
        tail = r.choice(tails)
        first = s.eidx(d, m) if hot and not [x for x in tail if x[0] == "i"] else s.widx(d, m)
        return ("brd", base, [("i", first, s.uid())] + tail)

    def wr(s, d, under=None):
        callee = s.pick([("set_to", 4), ("set_pa", 3), ("set_p", 2), ("set_wm", 2), ("set_wp", 2), ("set_all", 1), ("fill_s", 3), ("put2", 2), ("put3", 1)] + ([("set_e", 3)] if s.ext else []))
        ty = CALLEE_TYPE.get(callee)
        if under and (ty is None or not [t for t in s.pl[ty] if t.split(":")[0] == under]):
            callee, ty = "set_to", "S"
        hot = s.r.random() < 0.3
        if callee in ("set_all", "put3"):
            tgt = ("pl", "xs" if callee == "set_all" else "g", []) if callee == "set_all" or s.r.random() < 0.4 else s.place("R2", d, None, hot)
        elif callee == "put2":
            tgt = ("planar", s.r.sample([("pl", "xs", []), s.place("R", d, None, hot)], 2))
        elif callee == "fill_s":
            row = s.r.random() < 0.6
            tgt = ("view", s.place("R", d, None, hot) if row else ("pl", "xs", []), s.idx(d, hot), ("n", 3 if row else 4), s.uid())
        else:
            tgt = s.place(ty, d, under, hot)
        return ("wr", callee, tgt, ("next",) if hot else s.val(d - 1))

    def mt(s, d):  # `match <enum value or place> { A(m) => m + .., B(m) => m + .., C => .. }`
        names = (f"m{s.uid()}", f"m{s.uid()}")
        scrut = ("rdagg", s.place("E", d)) if s.r.random() < 0.5 else ("mke", s.val(d - 1), s.val(d - 1))
        return ("mt", scrut, names, [("add", ("v", names[0]), s.val(d - 1)), ("add", ("v", names[1]), s.val(d - 1)), s.val(d - 1)])

    def apl(s, d):  # an aggregate that is not a place, as the argument that is not the last
        lit = s.r.choice([("slit", s.val(d - 1), s.val(d - 1)), ("mkp", s.val(d - 1))])
        return ("apl", "first", lit, s.val(d - 1)) if lit[0] == "slit" or s.r.random() < 0.5 else ("apl", "rowv", ("arr", [s.val(d - 1) for _ in range(3)]), s.val(d - 1))

    def blk(s, d):
        return ("blk", [("asg", s.place("S", d - 1), s.val(d - 1)) for _ in range(s.r.randint(1, 2))], s.val(d - 1))

    def cond(s, d, op=None):
        c = ("gt", s.val(d - 1), s.r.randint(0, 30))
        return (op or s.r.choice(["and", "or"]), c, ("gt", s.val(d - 1, True), s.r.randint(0, 30))) if op or s.r.random() < 0.3 else c

    def W(s, e, d):
        """The axis `wrap`: `({ statements; e })`, the statements write places before `e` is evaluated."""
        if not s.wrap or d <= 0 or s.r.random() >= s.wrap:
            return e
        st = [s.wstmt(d - 1) for _ in range(s.r.choice([1, 1, 2]))]
        ex = [x for x in s.exits if x != "try"]
        if ex and s.r.random() < 0.3:
            st.insert(s.r.choice([0, len(st)]), ("ifx", s.r.choice(ex), s.r.randint(1, 2)))
        return ("blk", st, e)

    def wstmt(s, d):  # a statement of a wrapped value: an assignment, a call that writes a place, a branch, a loop, a value that is dropped
        r, d = s.r, max(d, 0)
        asg = lambda: ("asg", s.place("S", d), s.val(d))  # noqa: E731
        c = s.pick([("asg", 6), ("bump", 2), ("put", 1), ("ife", 2), ("loop", 1), ("disc", 2)])
        if c == "asg":
            return asg()
        if c == "bump":
            return ("call", ("bump", s.place("S", d)))
        if c == "put":
            return ("call", ("wr", "put_a", s.place("P", d), ("n", r.randint(50, 99))))
        if c == "ife":
            return ("ife", s.cond(d), [asg()], [asg()])
        return ("loop", 2, [asg()]) if c == "loop" else ("disc", s.val(d))

    def val(s, d, comp=False):
        return s.W(s.val0(d, comp), d)

    def val0(s, d, comp=False):
        if s.nest and s.budget <= 0:
            d = 0
        leaf = [("n", 3), ("rk", 2), ("rd", 5), ("tick", 3), ("next", 3), ("dv", 1), ("pan", 4 if s.panic else 0), ("ex", 3 if s.exits else 0)] + ([("peek", 3), ("nextp", 2), ("vnext", 2)] if s.ext else [])
        cmpd = [("add", 3), ("mix", 2), ("wr", 6), ("bor", 3), ("blk", 3), ("if", 3), ("lg", 2)] + ([("mt", 4), ("apl", 3)] if s.ext else [])
        if s.nest:
            cmpd = [(k, 2 * w) for k, w in cmpd] + [("proj", 6)]
        c, r = s.pick(cmpd if comp and d > 0 else (leaf + cmpd if d > 0 else leaf)), s.r
        if s.nest and c in {k for k, _ in cmpd}:
            s.budget -= 1
        v = lambda: s.val(d - 1)  # noqa: E731
        if c == "n":
            return ("n", r.randint(2, 5))
        if c == "rk":
            return ("v", "k")
        if c == "rd":
            return s.rd(d)
        if c in ("peek", "nextp"):
            return (c, s.place("S", d))
        if c == "vnext":
            return (c, r.choice(["vnext", "vbump"]))
        if c in ("mt", "apl"):
            return s.mt(d) if c == "mt" else s.apl(d)
        if c in ("tick", "next"):
            return (c, s.digit()) if c == "tick" else (c,)
        if c == "dv":
            return ("div", ("n", 12), ("nine",), s.uid())
        if c == "pan":
            return r.choice([s.boom(), s.div(), ("rd", ("pl", "xs", [("i", ("nine",), s.uid())]))])
        if c == "ex":
            kind = r.choice(s.exits)
            return ("try", s.digit() if r.random() < 0.5 else 7) if kind == "try" else ("ex", kind, r.randint(1, 4))
        if c == "proj":
            what = r.choice(["slit", "tup", "arr"])
            return ("proj", ("slit", v(), v()), r.choice("ab")) if what == "slit" else ("proj", ("tup", [v(), v()]), r.randint(0, 1)) if what == "tup" else ("proj", ("arr", [v(), v(), v()]), r.randint(0, 2))
        if c == "add":
            return ("add", v(), v())
        if c == "mix":
            return ("mix", v(), v(), v())
        if c == "wr":
            return s.wr(d)
        if c == "bor":
            row, hot = r.random() < 0.4, r.random() < 0.3
            return ("bor", "rowv" if row else "first", s.place("R" if row else "P", d, None, hot), ("next",) if hot else v())
        if c == "blk":
            return s.blk(d)
        return ("if", s.cond(d), s.arm(d), s.arm(d)) if c == "if" else ("ifc", s.cond(d, r.choice(["and", "or"])))

    def arm(s, d):
        return s.blk(d) if s.r.random() < 0.35 and d > 0 else s.val(d - 1)


def SET(e):
    return ("asg", ("pl", "t", []), e)


def out(g, e):  # `t = e`, or through a `let`
    return [("let", "u", e), SET(("v", "u"))] if g.r.random() < 0.6 else [SET(e)]


def c_operand(g, d):
    e = ("add", g.val(d), g.val(d))
    return out(g, ("add", e, g.val(d)) if g.r.random() < 0.4 else e)


def c_args(g, d):
    return out(g, ("mix", g.val(d), g.val(d), g.val(d)))


def c_borrow(g, d):
    row, hot = g.r.random() < 0.4, g.r.random() < 0.3
    e = ("bor", "rowv" if row else "first", g.place("R" if row else "P", d, None, hot), ("next",) if hot else g.val(d))
    return out(g, ("add", g.val(d), e) if g.r.random() < 0.3 else e)


def c_inout(g, d):
    return out(g, g.wr(d) if g.r.random() < 0.7 else ("add", g.val(d), g.wr(d)))


def c_index(g, d):
    a, b = g.rd(d), g.val(d)
    return out(g, ("add", a, b) if g.r.random() < 0.5 else ("add", b, a))


def c_assign(g, d):  # the right-hand side may write what the place is of (V-29)
    agg = g.r.random() < 0.3
    pl = g.place("P" if agg else "S", d)
    v = g.wr(d, pl[1]) if g.r.random() < 0.4 else g.val(d)
    return [("asg", pl, ("mkp", v) if agg else v)]


def c_alias(g, d):  # `let q = <place>` is the value of the place when `q` is bound, whatever is written before `q` is read
    ty = g.r.choice("SPR")
    read = {"S": [], "P": [("f", "a")], "R": [("i", ("n", 1), g.uid())]}[ty]
    return [("alias", "q", g.place(ty, d)), ("let", "u", g.val(d)), SET(("add", ("rd", ("pl", "q", read)), ("v", "u")))]


def c_literal(g, d):
    r, v = g.r.random(), g.val
    agg = lambda: ("mkp", v(d)) if g.r.random() < 0.5 else ("rdagg", g.place("P", d))  # noqa: E731
    mk3 = ("arr", [agg(), agg(), agg()])
    if r < 0.25:
        return [("let", "v", mk3), ("obs", "v", "arr")]
    if r < 0.5:
        return [("let", "v", ("tup", [agg(), v(d)])), ("obs", "v", "tup")]
    if r < 0.7:
        return [("asg", ("pl", "ps", []), mk3)]
    return [("asg", ("pl", "xs", []), ("arr", [v(d) for _ in range(4)]))] if r < 0.85 else [("asg", ("pl", "p", []), ("slit", v(d), v(d)))]


def c_logic(g, d):
    c = g.cond(d + 1, g.r.choice(["and", "or"]))
    return out(g, ("ifc", c)) if g.r.random() < 0.5 else [("letb", "b", c), SET(("ifb", "b"))]


def c_cond(g, d):
    if g.r.random() < 0.5:
        return out(g, ("if", g.cond(d + 1), g.arm(d + 1), g.arm(d + 1)))
    return [("ife", g.cond(d + 1), [("asg", g.place("S", d), g.val(d))], [("asg", g.place("S", d), g.val(d))])]


def c_while(g, d):  # `n` grows, so the loop ends whatever the condition reads
    body = [("asg", ("pl", "n", []), ("add", ("v", "n"), ("n", 1)))] + ([("asg", g.place("S", d), g.val(d))] if g.r.random() < 0.5 else [])
    return [("var", "n", 0), ("while", ("lt", ("add", g.val(d, True), ("v", "n")), 6), body), SET(("v", "n"))]


def c_for(g, d):
    lo, hi = ("mod", g.val(d), 3), ("add", ("mod", g.val(d), 3), ("n", 1))
    return [("var", "n", 0), ("for", lo, hi, [("asg", ("pl", "n", []), ("add", ("add", ("v", "n"), ("v", "j")), ("n", 1)))]), SET(("v", "n"))]


def c_table(g, d):  # reads of a root around a call that writes a field of it (R-538)
    root = g.r.choice(["ps", "p", "ws"])
    parts = [g.rd(d, root), g.wr(d, root), g.rd(d, root)]
    g.r.shuffle(parts)
    return out(g, ("add", ("add", parts[0], parts[1]), parts[2]))


def c_match(g, d):  # the value of a `match` on an enum: a value that is built, or a place that the arm writes after the payload is bound
    e = g.mt(d)
    return out(g, ("add", g.val(d), e) if g.r.random() < 0.3 else e)


def c_aggarg(g, d):
    e = g.apl(d)
    return out(g, ("add", e, g.val(d)) if g.r.random() < 0.3 else e)


def c_deep(g, d):  # a place of up to five steps under `r` whose index reads `r.k` or is written by a callee of `r`, the right-hand side may write `r` (V-29)
    agg = g.r.random() < 0.3
    pl = g.place("P" if agg else "S", d, "r")
    v = g.r.choice([("vnext", g.r.choice(["vnext", "vbump"])), ("nextp", ("pl", "r", [("f", "k")])), g.wr(d, "r"), g.val(d), g.val(d)])
    return [("asg", pl, ("mkp", v) if agg else v)]


def c_forsrc(g, d):  # `for s in <place>`: the index of the place is read once, the statements around the loop write what it iterates
    src = g.place("R", d) if g.r.random() < 0.6 else ("pl", "xs", [])
    if g.r.random() < 0.12:  # the first index reads a variable that the second one writes: `h[k % 3][next3(inout k)]` is the row of the old `k` (§3.5)
        first, second = g.r.choice([(("v", "k"), ("next3",)), (("rd", ("pl", "r", [("f", "k")])), ("mod", ("vnext", g.r.choice(["vnext", "vbump"])), 3))])
        src = ("pl", "h", [("i", ("mod", first, 3), g.uid()), ("i", second, g.uid())])
    body = [("asg", ("pl", "n", []), ("add", ("v", "n"), ("v", "s")))] + ([("asg", g.place("S", d), g.val(d))] if g.r.random() < 0.6 else [])
    around = lambda: [("asg", g.place("S", d), g.val(d))] if g.r.random() < 0.5 else []  # noqa: E731
    return [("var", "n", 0)] + around() + [("each", src, body)] + around() + [SET(("v", "n"))]


def c_late(g, d):  # a block writes a variable that an operand before it reads, and the operand has an effect: a checked index, a call
    x = g.r.choice([("pl", "k", []), ("pl", "r", [("f", "k")]), ("pl", "ps", [("i", ("n", 0), g.uid()), ("f", "a")]), ("pl", "g", [("i", ("n", 0), g.uid()), ("i", ("n", 1), g.uid())])])
    a = g.r.choice([("rd", ("pl", "xs", [("i", ("rd", x), g.uid())])), ("peek", x)])
    a = ("add", ("tick", g.digit()), a) if g.r.random() < 0.4 else a
    w = ("blk", [("asg", x, ("n", g.r.choice([0, 1, 2, 3, 9])))], ("n", g.r.randint(2, 5)))
    b = ("if", ("gt", ("v", "k"), g.r.randint(0, 1)), w, ("n", 4)) if g.r.random() < 0.3 else w
    t = ("tick", g.digit())
    return out(g, g.r.choice([("add", a, b), ("add", b, a), ("mix", a, t, b), ("mix", b, t, a)]))


def c_stmt(g, d):  # a pure read, then a block (an `if` arm, a `match` arm) whose statement is a call, a `let` or an assignment of a call that writes what the read reads
    r, u, pre = g.r, g.uid, []
    ix = lambda: [("i", ("n", 1), u())]  # noqa: E731
    sp = ("pl", "ps", ix())
    T, S = r.choice([(("pl", "k", []), None), (("pl", "xs", ix()), None), (("pl", "p", [("f", "a")]), ("pl", "p", [])), (("pl", "ps", sp[2] + [("f", "a")]), sp), (("pl", "r", [("f", "k")]), None)])
    ex = [x for x in g.exits if x != "try"]

    def blk(arm=None):  # `{ [an exit] <the writer> [a tuple made apart that panics] <the value> }`
        m = f"w{u()}"
        c = r.choice(["bump", "let", "asg"] + (["put"] if S else []) + (["vn"] if T[1] == "r" else []))
        e = ("vnext", r.choice(["vnext", "vbump"])) if c == "vn" else ("nextp", T)
        st, tail = {"bump": ([("call", ("bump", T))], ("n", r.randint(2, 5))), "put": ([("call", ("wr", "put_a", S, ("n", r.randint(50, 99))))], ("n", r.randint(2, 5))),
                    "asg": ([("asg", ("pl", m, []), e)], ("v", m)), "let": ([("let", m, e)], ("v", m)), "vn": ([("let", m, e)], ("v", m))}[c]
        pre.extend([("var", m, 0)] if c == "asg" else [])
        if g.panic and r.random() < 0.5:  # an aggregate that is made apart: `let w = (mkp(7 / zero()), 1)`
            q = f"w{u()}"
            st, tail = st + [("let", q, ("tup", [("mkp", r.choice([g.div(), g.boom()])), ("n", 1)]))], ("add", tail, ("tf", q, 1))
        if ex and r.random() < 0.6:
            st.insert(r.choice([0, len(st)]), ("ifx", r.choice(ex), r.randint(1, 2)))
        return ("blk", st, ("add", tail, ("v", arm)) if arm else tail)

    def A():  # the pure read of what the writer writes: the place, or an index that reads it
        if g.panic and r.random() < 0.5:
            return ("rd", ("pl", "xs", [("i", ("nine",), u())]))
        return ("rd", T) if r.random() < 0.5 else ("rd", ("pl", "xs", [("i", ("mod", ("rd", T), 3), u())]))

    def B():
        b = blk()
        return ("if", r.choice([("lt", ("v", "k"), 2), ("gt", ("v", "k"), 0)]), b, ("n", r.randint(2, 5))) if r.random() < 0.3 else b

    shape = r.choice(["add", "add", "tup", "slit", "arr", "cond", "for", "mix", "agg", "match"])
    if shape == "agg":  # a whole struct is read before the call writes it
        tp = r.choice([("pl", "p", []), ("pl", "ps", ix())])
        w = r.choice([("wr", "put_a", tp, ("n", 100)), ("bump", ("pl", tp[1], tp[2] + [("f", "a")]))])
        return [("let", "v", ("tup", [("rdagg", tp), ("blk", [("call", w)], ("n", r.randint(2, 5)))])), ("obs", "v", "tup")]
    if shape == "match":
        names = (f"m{u()}", f"m{u()}")
        b = ("mt", ("mke", ("n", r.randint(0, 2)), ("n", r.randint(1, 4))), names, [blk(names[0]), blk(names[1]), ("n", 1)])
        return pre + out(g, ("add", A(), b))
    a, b = A(), B()
    if shape in ("tup", "slit", "arr"):
        return pre + [("let", "v", {"tup": ("tup", [a, b]), "slit": ("slit", a, b), "arr": ("arr", [a, b, A()])}[shape]), ("obs2", "v", shape)]
    if shape == "for":
        return pre + [("var", "n", 0), ("for", ("mod", a, 3), ("add", ("mod", b, 3), ("n", 1)), [("asg", ("pl", "n", []), ("add", ("add", ("v", "n"), ("v", "j")), ("n", 1)))]), SET(("v", "n"))]
    return pre + out(g, {"add": ("add", a, b), "cond": ("ifc", ("gt", a, b)), "mix": ("mix", a, b, ("n", 1))}[shape])


def c_view(g, d):
    """A read through a view, and after it a sibling that writes the place the view is of (a block with an assignment, a call with `inout`): `[grid.slice(0, 2)[c][(<index>) % 2].a, ({ grid[0] = ..; 3 })]` (W8-03 C4b3t, R-544).
    The shapes: the two operands of a sum (either way), a literal that is read after (an array, a tuple, a struct), a comparison, the bounds of a `for`, a `while`, the value that is assigned."""
    a = g.vrd(d, None, g.r.random() < 0.7)
    if a is None:
        a = ("rd", g.place("S", d))
    roots = sorted(p[0] for p in bpaths(a[1])) if a[0] in ("brd", "spc") else [path(a[1])[0]]
    root = g.r.choice(roots or ["xs", "g"])  # a base that is a temporary array has no root
    b = g.sib(d, root)
    r = g.r.random()
    if r < 0.2:
        return out(g, ("add", a, b))
    if r < 0.3:
        return out(g, ("add", b, a))
    if r < 0.5:
        e = {"arr": ("arr", [a, b, g.val(d)]), "tup": ("tup", [a, b]), "slit": ("slit", a, b)}
        k = g.r.choice(list(e))
        return [("let", "v", e[k]), ("obs2", "v", k)]
    if r < 0.6:
        return out(g, ("ifc", ("gt", a, b)))
    if r < 0.7:
        return [("var", "n", 0), ("for", ("mod", a, 3), ("add", ("mod", b, 3), ("n", 1)), [("asg", ("pl", "n", []), ("add", ("add", ("v", "n"), ("v", "j")), ("n", 1)))]), SET(("v", "n"))]
    if r < 0.8:
        return [("var", "n", 0), ("while", ("lt", ("add", ("add", a, b), ("v", "n")), 6 + g.r.randint(0, 30)), [("asg", ("pl", "n", []), ("add", ("v", "n"), ("n", 1)))]), SET(("v", "n"))]
    return [("asg", g.place("S", d), ("add", a, b))]


# ---- W8-03 U7b1t: a place that is evaluated once (§3.5): the source of a `for`, the scrutinee of a `match`, the right-hand side of a destructuring `let`, the operand of `?` ----
def ixvar(g, avoid=()):
    """The variable (or the cell) that the first index of a source reads, and what writes it: `read`, `place`, `wval` (a value whose evaluation writes it), `setup` (the declaration of a local).
    `avoid`: the roots that the source is of (a cell of them would be written by the body of the `for` or by a guard, E0715)."""
    r = g.r
    c = g.pick([("k", 5), ("rk", 3 if g.ext else 0), ("loc", 4), ("cell", 4)])
    if c == "k":
        return dict(kind="k", read=("v", "k"), place=("pl", "k", []), wval=("next",), setup=[])
    if c == "rk":
        pl = ("pl", "r", [("f", "k")])
        return dict(kind="rk", read=("rd", pl), place=pl, wval=("vnext", r.choice(["vnext", "vbump"])), setup=[])
    if c == "loc":
        pl = ("pl", "i", [])
        return dict(kind="loc", read=("v", "i"), place=pl, wval=("nextp", pl), setup=[("var", "i", r.randint(0, 2))])
    cells = [x for x in [("pl", "ps", [("i", ("n", 0), g.uid()), ("f", "a")]), ("pl", "p", [("f", "a")]), ("pl", "xs", [("i", ("n", 1), g.uid())]), ("pl", "t", [])] if x[1] not in avoid]
    pl = r.choice(cells)
    return dict(kind="cell", read=("rd", pl), place=pl, wval=("nextp", pl), setup=[])


def writer(g, iv):  # a statement that writes what an index of the source reads
    r = g.r
    c = r.choice(["asg", "bump", "disc"])
    if c == "asg":
        return [("asg", iv["place"], ("n", r.randint(0, 2)))]
    return [("call", ("bump", iv["place"]))] if c == "bump" else [("disc", iv["wval"])]


def second(g, d, iv):  # the index after the first one: it writes what the first one reads (`next3(inout k)`), logs, is a block that writes it, or is pure
    r = g.r
    c = g.pick([("w", 6), ("tick", 2), ("blk", 3), ("pure", 2)])
    e = {"w": lambda: ("mod", iv["wval"], 3), "tick": lambda: ("mod", ("tick", g.digit()), 3), "blk": lambda: ("mod", ("blk", writer(g, iv), ("n", r.randint(0, 5))), 3), "pure": lambda: ("n", r.randint(0, 2))}[c]()
    return g.W(e, d)


def panics(g, setup, two):
    """(an index of the first step that is out of range, an index of the second that panics): a call or a division by a local that is 0 (`7 / z`), or a read of a place that is out of range."""
    r = g.r
    first = r.choice([("nine",), ("v", "big")])
    if first == ("v", "big"):
        setup.append(("var", "big", 9))
    c = r.choice(["boom", "div", "z", "oob"])
    if c == "z" and two:
        setup.append(("var", "z", 0))
    return first, {"boom": lambda: g.boom(), "div": lambda: g.div(), "z": lambda: ("div", ("n", 7), ("v", "z"), g.uid()), "oob": lambda: ("rd", ("pl", "xs", [("i", ("nine",), g.uid())]))}[c]()


def src_index(g, d, root, iv, two, setup):
    """The steps of a source `root[first]` or `root[first][second]`: the first index reads the variable of `iv` (`k % 3`), the second has an effect; a case that may panic has an index that is out of range first and
    a panic after it (the range of the first index is checked before the second is evaluated, S-1274)."""
    first = ("mod", iv["read"], 3)
    sec = second(g, d, iv) if two else None
    if g.panic and g.r.random() < 0.7:
        first, other = panics(g, setup, two)
        sec = other if two else None
        if iv["setup"]:  # the local that is not read by the index is read here (E0309)
            setup.append(("disc", iv["read"]))
    return [("i", first, g.uid())] + ([("i", sec, g.uid())] if two else [])


def c_srcfor(g, d):  # `for s in h[k % 3][next3(inout k)] { .. }`: the places are read once, the body writes what the indices read (also the end of a range)
    r = g.r
    shape = g.pick([("g1", 4), ("h2", 5), ("range", 3)])
    npl = ("pl", "n", [])
    step = ("asg", npl, ("add", ("v", "n"), ("v", "s" if shape != "range" else "j")))
    if shape == "range":  # a local that is the end is written by the body (`m = m + 1`, `bump(inout m)`): the end is evaluated once, before the first iteration (§3.5)
        mpl = ("pl", "m", []) if r.random() < 0.6 else ("pl", "k", [])
        end = ("v", "m") if mpl[1] == "m" else ("mod", ("v", "k"), 3)
        hi = ("add", end, ("n", r.randint(0, 2)))
        w = r.choice([("asg", mpl, ("add", ("v", mpl[1]), ("n", 1))), ("call", ("bump", mpl)), ("asg", mpl, ("n", r.randint(0, 5)))])
        body = [("asg", npl, ("add", ("v", "n"), ("add", ("v", "j"), ("n", 1)))), w]
        r.shuffle(body)
        pre = [("var", "m", r.randint(1, 4))] if mpl[1] == "m" else []
        g.tag = "range/" + mpl[1]
        return pre + [("var", "n", 0), ("for", ("n", r.randint(0, 1)), hi, body), SET(("v", "n"))]
    root = "g" if shape == "g1" else "h"
    iv = ixvar(g, (root,))
    pre = list(iv["setup"])
    g.tag = f"{shape}/{iv['kind']}"
    steps = src_index(g, d, root, iv, shape == "h2", pre)
    body = [step] + writer(g, iv) + ([("asg", g.place("S", d), g.val(d))] if r.random() < 0.3 else [])
    if r.random() < 0.5:
        body = [body[1], body[0]] + body[2:]
    return pre + [("var", "n", 0), ("each", ("pl", root, steps), body), SET(("v", "n"))]


def arm_body(g, iv, root_write, bound):  # the statements of an arm: it may write the place that is matched (§7), then `n` takes the bound names
    r = g.r
    acc = ("v", "n")
    for b in bound:
        acc = ("add", acc, ("v", b))
    st = [("asg", ("pl", "n", []), acc if bound else ("add", acc, ("n", r.randint(1, 9))))]
    if root_write and r.random() < 0.5:
        st.insert(0, root_write())
    if r.random() < 0.25:
        st.insert(r.randint(0, len(st)), writer(g, iv)[0])
    return st


def c_srcmatch(g, d):  # `match xs[k % 3] { _ if next(inout k) > 99 => .., 10 => .., v => .. }`: the place is read once, so a guard that writes `k` does not change the element that a later arm tests and binds
    r, u = g.r, g.uid
    shape = g.pick([("int1", 3), ("int2", 4), ("agg1", 3), ("agg2", 3)])
    root = {"int1": "xs", "int2": "g", "agg1": "ps", "agg2": "ws"}[shape]
    iv = ixvar(g, (root,))
    pre = list(iv["setup"])
    g.tag = f"{shape}/{iv['kind']}"
    steps = src_index(g, d, root, iv, shape in ("int2", "agg2"), pre)
    pl = ("pl", root, steps if shape != "agg2" else [steps[0], ("f", "ps"), steps[1]])
    if shape in ("int1", "int2"):
        scrut = ("rd", pl)
        lit = ("pl", root, [("i", ("n", r.randint(0, 2)), u())] + ([("i", ("n", r.randint(0, 2)), u())] if shape == "int2" else []))
        root_write = lambda: ("asg", lit, ("n", r.randint(0, 50)))  # noqa: E731
        values = [10, 20, 30, 40] if shape == "int1" else list(range(1, 10))
    else:
        scrut = ("rdagg", pl)
        cell = ("pl", root, [("i", ("n", r.randint(0, 2)), u())] + ([("f", "ps"), ("i", ("n", r.randint(0, 2)), u())] if shape == "agg2" else []) + [("f", r.choice("ab"))])
        root_write = lambda: ("asg", cell, ("n", r.randint(50, 99)))  # noqa: E731
        values = []
    gw = lambda: ("gt", iv["wval"], 99 if r.random() < 0.8 else 0)  # noqa: E731
    names = [f"m{u()}" for _ in range(4)]
    arms = []
    if shape in ("int1", "int2"):
        arms = [(("any",), gw(), arm_body(g, iv, root_write, [])),
                (("lit", r.choice(values)), None, arm_body(g, iv, root_write, [])),
                (("bind", names[0]), ("and", ("gt", ("v", names[0]), r.randint(0, 30)), gw()), arm_body(g, iv, root_write, [names[0]])),
                ]
        r.shuffle(arms)
        arms.append((("bind", names[1]), None, arm_body(g, iv, root_write, [names[1]])))
    else:
        for i in range(r.randint(1, 2)):
            x, y = names[2 * i], names[2 * i + 1]
            arms.append((("pst", x, y), ("and", ("gt", ("v", x), r.randint(0, 30)), gw()) if r.random() < 0.5 else gw(), arm_body(g, iv, root_write, [x, y])))
        x, y = names[2], names[3]
        arms.append((("pst", x, y), None, arm_body(g, iv, root_write, [x, y])))
    return pre + [("var", "n", 0), ("mtch", scrut, arms), SET(("v", "n"))]


def c_srclet(g, d):  # `let (a, b) = tt[k % 3][next3(inout k)]`, `let P { a: x, b: y } = ws[i].ps[j]`: the place is read once, the names hold what it held, later writes do not show
    r, u = g.r, g.uid
    tup = r.random() < 0.5
    root = "tt" if tup else "ws"
    iv = ixvar(g, (root,))
    pre = ([("decl", "tt")] if tup else []) + list(iv["setup"])
    g.tag = f"{'tup' if tup else 'st'}/{iv['kind']}"
    steps = src_index(g, d, root, iv, True, pre)
    pl = ("pl", root, steps if tup else [steps[0], ("f", "ps"), steps[1]])
    late = []
    if r.random() < 0.6:
        a, b = ("i", ("n", r.randint(0, 2)), u()), ("i", ("n", r.randint(0, 2)), u())
        late.append(("asg", ("pl", "tt", [a, b]), ("tup", [("n", r.randint(50, 59)), ("n", r.randint(60, 69))])) if tup else ("asg", ("pl", "ws", [a, ("f", "ps"), b, ("f", r.choice("ab"))]), ("n", r.randint(50, 99))))
    if r.random() < 0.3:
        late += writer(g, iv)
    return pre + [("dlet", pl, "tup" if tup else "st")] + late + [("dobs",)]


def c_srctry(g, d):  # `let u = rs[k % 3][next3(inout k)]?`: the place is read once; an `Err` leaves the function after the indices were evaluated
    iv = ixvar(g, ("rs",))
    pre = [("decl", "rs")] + list(iv["setup"])
    g.tag = f"try/{iv['kind']}"
    steps = src_index(g, d, "rs", iv, True, pre)
    return pre + [("let", "u", ("tryp", ("pl", "rs", steps))), SET(("v", "u"))] + ([("call", ("bump", ("pl", "k", [])))] if g.r.random() < 0.5 else [])

# ---- W8-03 U7b3t: the end of a `for` is a plain local variable. A `let`, a `var`, a borrowed or an `inout` parameter of a function of the case (`fns`), the state `k` (a `var`, or an `inout` parameter when the case
# is a function with its state in the parameters), the variable of an outer `for`. The body writes it (an assignment, `bump(inout e)`, `next(inout e)`; there is no compound assignment, E0020), in the body, in an `if`, in an inner `for` or `while`, before or
# after the loop; the ends are both the local, or the local and another one, or one of them is an expression that writes it. §3.5: `lo`, then `hi`, once before the first iteration.
FE_WRITE = [("asg", 3), ("inc", 3), ("setj", 2), ("bump", 3), ("next", 2), ("jasg", 2)]


def fe_write(g, v, inside, grow=True):
    """A statement that writes the local `v`; `inside`: in the body of the `for`, where `j` is read; `grow`: the write may add the loop variable (`e = e + j`), which is not kept out of a local that an enclosing loop reads
    again (its value would grow as the square each time, and overflow)."""
    r, pl = g.r, ("pl", v, [])
    c = g.pick([(k, 0 if (k in ("jasg", "setj") and not inside) or (k == "jasg" and not grow) else w) for k, w in FE_WRITE])
    return {"asg": lambda: ("asg", pl, ("n", r.randint(0, 6))), "inc": lambda: ("asg", pl, ("add", ("v", v), ("n", r.randint(1, 2)))), "setj": lambda: ("asg", pl, ("add", ("v", "j"), ("n", r.randint(0, 2)))),
            "bump": lambda: ("call", ("bump", pl)), "next": lambda: ("disc", ("nextp", pl)), "jasg": lambda: ("asg", pl, ("add", ("v", v), ("v", "j")))}[c]()


def fe_unit(g, E, acc, writable):
    """One loop over the local `E` (`e`, `k` or the variable `o` of an outer loop): (the declaration of a second local `m`, or [], the statements of the loop with the writes before and after it, whether `m` is there).
    `acc` is the accumulator that the body adds to (`n`, or `a`, an `inout` parameter), `writable` the locals that the body may write (`E` if it is a `var` or an `inout` parameter, not a `let`, a borrowed parameter or a loop variable)."""
    r = g.r
    free = E in writable  # the end itself can be written
    shape = g.pick([("0E", 4), ("aE", 1), ("ME", 2), ("EM", 2), ("EE", 3), ("Efx", 3), ("fxE", 3), ("0M", 0 if free else 3), ("MM", 0 if free else 2)])
    if not free:  # a local that is not written is an end, with another local that the body writes
        shape = r.choice([shape, "ME", "EM", "0M", "MM"]) if shape in ("0E", "aE", "EE") else shape
    m = shape in ("ME", "EM", "0M", "MM") or r.random() < 0.3
    mvar = m and r.random() < (0.7 if free else 0.95)
    pre = [("var", "m", r.randint(1, 4)) if mvar else ("let", "m", ("n", r.randint(1, 4)))] if m else []
    writable = writable + (["m"] if mvar else [])
    incl = r.random() < 0.4
    ev, pl = ("v", E), ("pl", E, [])
    if shape == "0E":
        lo, hi = ("n", 0), ev
    elif shape == "aE":
        lo, hi = ("n", r.randint(1, 2)), ev
    elif shape == "ME":
        lo, hi = ("v", "m"), ev
    elif shape == "EM":
        lo, hi = ev, ("v", "m")
    elif shape == "0M":
        lo, hi = ("n", 0), ("v", "m")
    elif shape == "MM":
        lo, hi = ("v", "m"), ("v", "m")
    elif shape == "EE":
        lo, hi = ev, ev
    elif shape == "Efx":  # `lo` is the local, `hi` writes it: `lo` is read before
        lo, hi = ev, ("add", ("mod", ("nextp", pl), 3), ("n", 1)) if E in writable else ("add", ev, ("n", 1))
    else:  # `lo` writes the local, `hi` reads it after
        lo, hi = ("mod", ("nextp", pl) if E in writable else ev, 3), ev
    tags = [shape + ("=" if incl else "")]

    def add(x):
        return ("asg", ("pl", acc, []), ("add", ("v", acc), x))

    def inner_acc(q):  # a term that reads the variable of the loop and the end (which the body may have written)
        forms = [lambda: add(("add", ("v", q), ("n", 1))), lambda: add(("add", ("v", q), ev)), lambda: add(("mix", ("v", q), ev, ("n", 1)))]
        return r.choice(forms[1:] if E == "o" else forms)()  # the variable of an outer loop is read nowhere else (E0309)

    places = ["direct", "inner_for", "inner_end", "inner_while"] + (["cond", "arms", "before", "after"] if writable else [])
    wheres = r.sample(places, r.choice([1, 1, 2]))
    again = E == "o" or "inner_end" in wheres  # a local that is an end is read again when the loop that holds it is entered again
    wr = lambda inside: fe_write(g, E if free and r.random() < 0.7 else r.choice(writable), inside, not again)  # noqa: E731
    body, before, after = [inner_acc("j")], [], []
    for w in wheres:
        if w == "direct" and writable:
            body.insert(r.randint(0, len(body)), wr(True))
        elif w == "cond":
            body.append(("ife", ("lt", ("v", "j"), r.randint(1, 2)), [wr(True)], [add(("n", 1))]))
        elif w == "arms":
            body.append(("ife", ("gt", ("v", "j"), r.randint(0, 1)), [wr(True)], [wr(True)]))
        elif w == "inner_for":
            body.append(("for", ("n", 0), ("n", 2), [inner_acc("q")] + ([wr(True)] if writable else []), False, "q"))
        elif w == "inner_end":  # an inner loop whose end is the same local: it is evaluated again each time the inner loop is entered
            body.append(("for", ("n", 0), ev, [inner_acc("q")] + ([fe_write(g, E, True, False) if E in writable else wr(True)] if writable else []), False, "q"))
        elif w == "inner_while":
            body += [("var", "w", 0), ("while", ("lt", ("v", "w"), 2), [("asg", ("pl", "w", []), ("add", ("v", "w"), ("n", 1))), inner_acc("w")] + ([wr(True)] if writable else []))]
        elif w == "before":
            before.append(wr(False))
        elif w == "after":
            after.append(wr(False))
    g.tag_parts = tags + ["+".join(sorted(wheres)) if writable else "nowrite"]
    return pre, before + [("for", lo, hi, body, incl, "j")] + after, m


def c_forend(g, d):
    r = g.r
    ek = g.pick([("let", 3), ("var", 5), ("kst", 3), ("par", 3), ("inp", 4), ("outer", 3)])
    init = lambda: ("n", r.randint(1, 4)) if r.random() < 0.5 else ("add", ("mod", g.val(d), 4), ("n", 1))  # noqa: E731 a number 1 to 4, or a value of the state
    mval = lambda m: ("v", "m") if m else ("n", 0)  # noqa: E731
    if ek in ("par", "inp"):  # the end is a parameter of a function of the case, which is called with a value or with `inout k`
        inp = ek == "inp"
        second = inp and r.random() < 0.5  # a second `inout` parameter, that the body adds to
        acc = "a" if second else "n"
        pre, loop, m = fe_unit(g, "e", acc, ["e"] if inp else [])
        params = [("inout" if inp else "val", "e")] + ([("inout", "a")] if second else [])
        g.fns.append((params, ([] if second else [("var", "n", 0)]) + pre + loop, ("mix", ("v", acc), ("v", "e"), mval(m))))
        args = ([("inout", ("pl", "k", []))] + ([("inout", ("pl", "t", []))] if second else [])) if inp else [("val", init())]
        g.tag = "/".join([ek] + g.tag_parts) + ("/a" if second else "")
        call = ("fcall", 0, args)
        return ([("asg", ("pl", "k", []), ("n", r.randint(1, 3)))] if inp else []) + ([("let", "u", call), SET(("v", "u"))] if second else out(g, call))
    if ek == "outer":  # the end of the loop is the variable of an outer loop, which the body cannot write
        pre, loop, m = fe_unit(g, "o", "n", [])
        g.tag = "/".join([ek] + g.tag_parts)
        return [("var", "n", 0)] + pre + [("for", ("n", r.randint(0, 1)), ("n", r.randint(2, 3)), loop, r.random() < 0.3, "o")] + out(g, ("mix", ("v", "n"), ("n", 0), mval(m)))
    E = "k" if ek == "kst" else "e"
    fromk = ek == "let" and r.random() < 0.5  # `let e = k % 3 + 1`: the local is a copy, what the body writes to `k` does not change it
    pre, loop, m = fe_unit(g, E, "n", ["e"] if ek == "var" else ["k"] if ek == "kst" or fromk else [])
    setup = {"let": [("asg", ("pl", "k", []), ("n", r.randint(0, 5))), ("let", "e", ("add", ("mod", ("v", "k"), 3), ("n", 1)))] if fromk else [("let", "e", init())],
             "var": [("var", "e", r.randint(1, 4))], "kst": [("asg", ("pl", "k", []), init())]}[ek]
    g.tag = "/".join([ek] + g.tag_parts)
    return [("var", "n", 0)] + pre + setup + loop + out(g, ("mix", ("v", "n"), ("v", E), mval(m)))


CONTEXTS = {"operand": c_operand, "args": c_args, "borrow": c_borrow, "inout": c_inout, "index": c_index, "assign": c_assign, "alias": c_alias,
            "literal": c_literal, "logic": c_logic, "cond": c_cond, "while": c_while, "for": c_for, "table": c_table,
            "match": c_match, "aggarg": c_aggarg, "deep": c_deep, "forsrc": c_forsrc, "late": c_late, "stmt": c_stmt, "view": c_view,
            "srcfor": c_srcfor, "srcmatch": c_srcmatch, "srclet": c_srclet, "srctry": c_srctry, "forend": c_forend}  # fmt: skip


def split(pos):  # ("operand", True) for `operand_w`
    return (pos[:-2], True) if pos.endswith("_w") else (pos, False)


def axes(pos):  # ("operand", wrapped, viewed): the axes `wrap` (`_w`) and `view` (`_v`) of a position
    return (pos[:-2], False, True) if pos.endswith("_v") else split(pos) + (False,)


NEST_OF = ["operand", "args", "borrow", "inout", "index", "assign", "alias", "literal", "logic", "cond", "while", "for", "table", "match", "aggarg", "deep"]  # the contexts the position `nest` is made of


def make_case(pos, seed, i):
    """The case i of a position: the same for any count (the random numbers are of the name)."""
    rnd = random.Random(f"{pos}/{seed}/{i}")
    base, wrapped, viewed = axes(pos)
    while True:
        style = rnd.choices(["val", "ret", "loop", "try", "panic", "pret"], [50, 8, 10, 8, 18, 6])[0]
        if base == "srctry":  # `?` is in a function that returns a `Result`
            style = rnd.choices(["try", "panic"], [3, 2])[0]
        if base == "forend":  # no panic: the cases are about the number of iterations and the values of the body
            style = rnd.choices(["val", "ret", "loop"], [60, 15, 25])[0]
        exits = {"val": [], "panic": [], "ret": ["ret"], "pret": ["ret"], "loop": ["brk", "cnt"], "try": ["try"]}[style]
        g = G(rnd, style in ("panic", "pret"), exits, base in EXT, base == "nest", 0.3 if wrapped else 0.2 if viewed else 0.0, 0.6 if viewed else 0.0)
        if base == "nest":  # a context of any other position, with values that nest to the depth 2 to 4
            stmts = CONTEXTS[rnd.choice(NEST_OF)](g, rnd.choice([2, 3, 3, 4]))
        else:
            stmts = CONTEXTS[base](g, rnd.choice([1, 2, 2] if wrapped or viewed else [1, 1, 2]))
        stmts = [("loop", 3, stmts)] if style == "loop" else stmts
        r = rnd.random() if style == "val" else 1  # a value case is in a test, a function or a function whose state is `inout` parameters (`res`)
        kind = "res" if exits == ["try"] or r < 0.3 or base == "srctry" else "fn" if exits or r < 0.6 else "test"
        if base == "stmt" and random.Random(f"{pos}/{seed}/{i}/kind").random() < 0.75:  # the state of a function that is passed as parameters is what the new normalization takes (C1y)
            kind = "res"
        case = {"pos": pos, "i": i, "stmts": stmts, "style": style, "kind": kind, "ext": base in EXT}
        if g.tag:
            case["tag"] = g.tag
        if g.fns:
            case["fns"] = g.fns
        if legal(case) and (base != "forend" or small(case)):
            return case


# ---- the files ----
DECLS = ["var log: U32 = 0", "var k: U32 = 0", "var t: U32 = 0", "var xs: [U32; 4] = new_xs()", "var g: [[U32; 3]; 3] = new_g()",
         "var h: [[[U32; 3]; 3]; 3] = new_h()",
         "var ps: [P; 3] = new_ps()", "var ws: [W; 3] = new_ws()", "var p: P = P { a: 7, b: 8 }"]  # fmt: skip
MARK = re.compile(r"\x01(\d+)\x02")


def is_panic(n):
    return n[0] == "bsl" and n[5] or n[0] == "boom" or (n[0] == "div" and n[2] in (("zero",), ("v", "z"))) or (n[0] == "i" and n[1] in (("nine",), ("v", "big"))) or n[0] == "view"


def fn_text(name, fd):  # a function of the case: `fn c3_f0(inout e: U32, a: U32) -> U32 { .. }`, its statements and the value it ends with
    params, stmts, ret = fd
    sig = ", ".join(("inout " if mode == "inout" else "") + f"{nm}: U32" for mode, nm in params)
    body = "".join(ps(x, 2) for x in stmts)
    return f"fn {name}({sig}) -> U32 {{\n{body}  {pe(ret)}\n}}\n\n"


def case_text(case, name, host):
    """The text of a case, with its marks. A panic that the test itself names (`//~ PANIC`) is on a line of its own body."""
    kind, fn, (what, v) = case["kind"], f"c{case['i']}", expect(case)
    FNAME[0] = fn
    aux = "".join(fn_text(f"{fn}_f{n}", fd) for n, fd in enumerate(case.get("fns", ())))
    ds, fold = (DECLS + ["var r: V = new_v()"], f"fold_v({FOLD}, r)") if case["ext"] else (DECLS, FOLD)
    FOLDS[0] = "Ok(0)" if kind == "res" else fold  # the `return` of a function with its state in the parameters
    body = "".join(ps(x, 2) for x in case["stmts"])
    decls = "".join(f"  {d}\n" for d in ds)
    call = f"  let _ = {fn}_r(" + ", ".join("inout " + d.split()[1].rstrip(":") for d in ds) + ")\n"
    helper = f"fn {fn}_r({', '.join('inout ' + d[4:].split(' =')[0] for d in ds)}) -> Result[U32, U32] {{\n{body}  Ok(0)\n}}\n\n" if kind == "res" else ""
    if host:
        return aux + helper + f"@export\npub fn {fn}() -> U32 {{\n{decls}{call if kind == 'res' else body}  {fold}\n}}\n"
    mark, last = f' //~ PANIC "{name}"', f"  assert {fold} == {v if what == 'val' else 0}\n"
    if kind == "test":
        return aux + f'test "{name}" {{\n{decls}{body}{last}}}\n'
    if kind == "fn":
        use = f"let _ = {fn}()" + mark if what == "panic" else f"assert {fn}() == {v}"
        return aux + f'fn {fn}() -> U32 {{\n{decls}{body}  {fold}\n}}\n\ntest "{name}" {{\n  {use}\n}}\n'
    return aux + helper + f'test "{name}" {{\n{decls}{call.rstrip(chr(10))}{mark if what == "panic" else ""}\n{last}}}\n'


def strip(text, uid=None, name="", at=False):
    """The text without the marks; the line of the mark `uid` gets `//~ PANIC` with the column of the mark (`at`: `AT`, found by `lines_at`)."""
    lines = []
    for line in text.split("\n"):
        while m := MARK.search(line):
            if int(m.group(1)) == uid:
                line = line[: m.start()] + line[m.end() :] + (AT if at else f' //~ PANIC "{name}" @{m.start() + 1}')
            else:
                line = line[: m.start()] + line[m.end() :]
        lines.append(line)
    return "\n".join(lines)


AT, LINE, BOOM = "\x03", "\x04", "\x05"  # the first panic of a case of C, the field of its steps that gets the line, the same of a `boom`


def lines_at(text):
    """The text with the line (from 1) of each `AT` put in each `LINE` in order, and the line of `panic("boom")` of the prelude in each `BOOM`."""
    lines = text.split("\n")
    at = [k + 1 for k, line in enumerate(lines) if AT in line]
    boom = [k + 1 for k, line in enumerate(lines) if 'panic("boom")' in line]
    assert text.count(LINE) == len(at) and len(boom) == 1
    for k in at:
        text = text.replace(LINE, str(k), 1)
    return text.replace(BOOM, str(boom[0])).replace(AT, "")


MESSAGE = {"div": "division by zero", "index": "index out of range", "boom": "boom", "view": "slice out of range"}  # the compiler's messages (`panic_message`)


def kind_of(case, uid):
    for n in nodes(case["stmts"]):
        if (n[0] == "boom" and n[2] == uid) or (n[0] == "div" and n[3] == uid) or (n[0] == "i" and n[2] == uid) or (n[0] in ("view", "bsl") and n[4] == uid):
            return {"i": "index", "bsl": "view"}.get(n[0], n[0])


def header(pos, seed, count, host, steps="", stem="", only=None):
    pre = "// # " if host else "// "
    what = f"{pos} {seed} {count}" if only is None else f"{pos} picked {count}"
    note = f"{pre}`tools/evalorder.py gen` の種 {seed} から書き出した、期待は §3.5 から道具の oracle\n{pre}evalorder: {what}{' host' if host else ''}\n" if only is None else (
        f"{pre}`tools/evalorder.py gen all` が `PICKED` の事例（種と番号）から書き出した、期待は §3.5 から道具の oracle\n{pre}evalorder: {what}{' host' if host else ''}\n")
    if not host:
        return f'// onsa.toml\n// [test]\n// mode = "test"\n// spec = {SPEC}\n\n' + note
    return (f'// onsa.toml\n// [package]\n// name = "{stem}"\n// edition = "2026"\n//\n// [export]\n// prefix = "eg_{pos}_"\n//\n// [targets.host]\n'
            '// kind = "source"\n// lang = "c"\n// platform = "host"\n// panic = "poison"\n// provides = []\n//\n'
            f"// [test]\n// spec = {SPEC}\n//\n" + note + "//\n" + steps)  # fmt: skip


def host_ok(c):  # the cases that C runs: no panic, or two panics (the first is reported)
    return (c["style"] not in ("panic", "pret") and expect(c)[0] == "val") or (expect(c)[0] == "panic" and sum(map(is_panic, nodes(c["stmts"]))) >= 2)


def build(pos, seed, count, host=False, stem=None, only=None):
    """`only`: the cases (seed, number) that are written, in one file (their functions are numbered from 0 in the file, the names keep the seed and the number)."""
    stem = stem or f"eval_order_gen_{pos}"
    if only is not None:
        cases = [dict(make_case(pos, sd, i), i=k, orig=(sd, i)) for k, (sd, i) in enumerate(only)]
        assert all(not host or host_ok(c) for c in cases)
    else:
        cases = (make_case(pos, seed, i) for i in range(count * 8 if host else count))
        if host:
            cases = [c for c in cases if host_ok(c)][:count]
    body, steps = [], ""
    for c in cases:
        name, (what, v) = f"{pos} {c['orig'][0]}.{c['orig'][1]}" if only is not None else f"{pos} {seed}.{c['i']}", expect(c)
        mark = what == "panic" and c["kind"] == "test" and not host
        kind = kind_of(c, v) if what == "panic" else None
        at = host and what == "panic" and kind != "boom"
        body.append(strip(case_text(c, name, host), v if mark or at else None, name, at))
        assert not mark or "//~ PANIC" in body[-1], name
        r = f"status = 0, result = {v}" if what == "val" else f'status = 1, panic_message = "{MESSAGE[kind]}", panic_line = {BOOM if kind == "boom" else LINE}'
        steps += f'// [[test.host]]\n// name = "c: {name}"\n// target = "host"\n// fn = "{stem}.c{c["i"]}"\n// steps = [\n//   {{ call = "fn", args = {{}}, {r} }},\n// ]\n//\n'
    base, wrapped, viewed = axes(pos)
    prelude = (ROOT / "tools/evalorder_prelude.onsa").read_text() + (f"\n{(ROOT / 'tools/evalorder_prelude_ext.onsa').read_text()}" if base in EXT else "")
    prelude += (f"\n{(ROOT / 'tools/evalorder_prelude_stmt.onsa').read_text()}" if base in ("stmt", "nest", "view") + ONCE + FOREND or wrapped or viewed else "")
    prelude += f"\n{(ROOT / 'tools/evalorder_prelude_view.onsa').read_text()}" if base == "view" or viewed else ""
    prelude += f"\n{(ROOT / 'tools/evalorder_prelude_once.onsa').read_text()}" if base in ONCE else ""
    text = header(pos, seed, count, host, steps, stem, only) + "\n" + prelude + "\n" + "\n".join(body)
    return lines_at(text) if host else text


def place_files():
    out = {}
    for pos, (seed, n, nh) in PLACED.items():
        out[ROOT / f"tests/spec/semantics/eval_order_gen_{pos}.onsa"] = (pos, seed, n, False)
        if nh:
            out[ROOT / f"tests/host/eval_order_gen_{pos}.onsa"] = (pos, seed, nh, True)
    for pos, (cases, hosts) in PICKED.items():
        out[ROOT / f"tests/spec/semantics/eval_order_gen_{pos}_picked.onsa"] = (pos, 0, len(cases), False, None, cases)
        if hosts:
            out[ROOT / f"tests/host/eval_order_gen_{pos}_picked.onsa"] = (pos, 0, len(hosts), True, f"eval_order_gen_{pos}_picked", hosts)
    for pos, seed, n in EXTRA:
        out[ROOT / f"tests/spec/semantics/eval_order_gen_{pos}_s{seed}.onsa"] = (pos, seed, n, False)
    return out


def cmd_gen(a):
    if a.pos == "all":
        for path, spec in place_files().items():
            path.write_text(build(*spec))
    else:
        text = build(a.pos, a.seed, a.count, a.host)
        Path(a.out).write_text(text) if a.out else sys.stdout.write(text)
    return 0


def cmd_check(a):
    bad = [p for p, spec in place_files().items() if not p.exists() or p.read_text() != build(*spec)]
    for p in bad:
        print(f"differs: {p.relative_to(ROOT)} (`evalorder.py gen all` writes it again)")
    print(f"{len(place_files()) - len(bad)} of {len(place_files())} files are as the seeds write them")
    return 1 if bad else 0


def cmd_sweep(a):
    work = Path(a.work)
    sem, host = work / "tree/tests/spec/semantics", work / "tree/tests/host"
    sem.mkdir(parents=True, exist_ok=True)
    host.mkdir(parents=True, exist_ok=True)
    lo, hi = map(int, a.seeds.split(":"))
    paths = []
    for seed in range(lo, hi):
        for pos in a.pos or ALL_POSITIONS:
            (sem / f"eval_order_gen_{pos}_{seed}.onsa").write_text(build(pos, seed, a.count))
            paths.append(f"spec/semantics/eval_order_gen_{pos}_{seed}.onsa")
            if a.hosts:
                (host / f"eval_order_gen_{pos}_{seed}.onsa").write_text(build(pos, seed, a.count // 3, True, f"eval_order_gen_{pos}_{seed}"))
                paths.append(f"host/eval_order_gen_{pos}_{seed}.onsa")
    cmd = [sys.executable, "-B", str(ROOT / "tools/run_cases.py"), "--tree", str(work / "tree"), "--bin", a.bin, "--work", str(work / "run")]
    r = subprocess.run(cmd + (["--hosts"] if a.hosts else []) + paths, capture_output=True, text=True, timeout=1800)
    lines = (r.stdout + r.stderr).split("\n")
    shown = [x[:220] for x in lines if x and not x.startswith("ok ")]
    print("\n".join(shown[: a.show]))
    print(f"{sum(x.startswith('ok ') for x in lines)} of {len(paths)} files ok; the files are in {sem}")
    if a.failed:
        found = failures(lines)
        Path(a.failed).write_text(json.dumps({"bin": a.bin, "seeds": a.seeds, "count": a.count, "hosts": a.hosts, "files": len(paths), "failed": found["failed"], "rejected": found["rejected"]}, indent=1) + "\n")
        print(f"{len(found['failed'])} cases failed, {len(found['rejected'])} problems of a file: {a.failed}")
    return r.returncode


NAME = re.compile(r'"(?:c: )?(\w+) (\d+)\.(\d+)"')
STEM = re.compile(r"eval_order_gen_(\w+?)_(\d+)\.onsa")


def failures(lines):
    """The (position, seed, number, run) of the cases that the problems of the runner name (`run` is `interp` for a `test`, `c` for a host sequence), and the problems that name no case (a file the check rejects: a diagnostic, a mark):
    {"failed": [{pos, seed, i, run}], "rejected": [{pos, seed, file, text}]}, in the order of the output without a case twice."""
    failed, rejected = [], []
    for line in lines:
        if not line.strip().startswith("{'kind'"):
            continue
        m = NAME.search(line)
        if m and (re.search(r"\btest \w+ \"", line) or re.search(r'\bhost "c: ', line)):
            e = {"pos": m.group(1), "seed": int(m.group(2)), "i": int(m.group(3)), "run": "c" if 'host "c: ' in line else "interp"}
            if e not in failed:
                failed.append(e)
            continue
        f = STEM.search(line)
        rejected.append({"pos": f.group(1) if f else None, "seed": int(f.group(2)) if f else None, "file": f.group(0) if f else None, "text": line.strip()[:200]})
    return {"failed": failed, "rejected": rejected}


NOISE = {"n", "v", "var", "asg", "pl", "i", "f", "mod", "add", "let", "loop", "call", "disc", "decl", "dobs", "ifx", "obs", "obs2"}  # the nodes that every case has: the signature of the form is of the others


def signature(case):
    """The form of a case: for the cases of `ONCE` the tag of the generator (the shape of the place and the variable that its index reads, `h2/loc`, `agg1/cell`) and whether the case panics;
    for the others its style and the kinds of the nodes that are not in `NOISE` (what the case has that others have not: a panic, a guard, a block, an effect)."""
    if "tag" in case:
        return case["tag"] + ("/panic" if any(is_panic(n) for n in nodes(case["stmts"])) else "")
    kinds = sorted({n[0] for n in nodes(case["stmts"])} - NOISE)
    return case["style"] + ":" + ",".join(kinds)


def small(case):
    """Whether the loops of a case run few iterations (at most 3000 bodies: a local that is an end and that the body writes may grow as the loop that reads it is entered again)."""
    r = Run(case.get("ext"), case.get("fns", ()))
    try:
        r.run(case["stmts"])
    except (Panic, Exit):
        pass
    return r.steps <= 3000


def matters(case):
    """Whether a case is about what its position is about: for the positions of `FOREND`, that the value of the case is not the one that a `for` that read its end again before each iteration would give; the others, always."""
    return case["pos"].split("_")[0] not in FOREND or expect(case) != expect(case, True)


def size(case):  # the number of the nodes of a case: the smaller one is the easier to read
    return sum(1 for _ in nodes(case["stmts"]))


def select(cases, per, cap):
    """`cases`: [(seed, number, case)]. The cases are grouped by their signature (`signature`); the groups of a family (the part of the signature before the first `/`: `h2`, `agg1`) go in the order of their
    smallest case, and the families take turns (the smallest group of each family, then the second of each); in each round every group gives its next smallest case, up to `per` cases of a group and
    `cap` cases in all. Returns [(seed, number)] in the order they were taken."""
    groups = {}
    for seed, i, c in sorted(cases, key=lambda x: (size(x[2]), x[0], x[1])):
        groups.setdefault(signature(c), []).append((seed, i, size(c)))
    seen, turn = {}, {}
    for name, g in groups.items():  # `groups` is in the order of the smallest case of each group
        fam = name.split("/")[0]
        turn[name] = seen[fam] = seen.get(fam, -1) + 1
    order = [groups[name] for name in sorted(groups, key=lambda n: (turn[n], groups[n][0][2], groups[n][0][:2]))]
    picked = []
    for rank in range(per):
        for g in order:
            if rank < len(g) and len(picked) < cap:
                picked.append(g[rank][:2])
    return picked


def picked_entry(pos, failed, per, cap, cap_c):
    """The `PICKED` item of a position from the failed cases of a sweep (`failures`): (the cases of the interpreter, the cases of C), each (seed, number), in the order of the numbers."""
    pick = lambda run, n: sorted(select([(f["seed"], f["i"], make_case(pos, f["seed"], f["i"])) for f in failed if f["pos"] == pos and f["run"] == run], per, n))  # noqa: E731
    return pick("interp", cap), pick("c", cap_c)


def all_cases(poss, seeds, count):
    """The cases of the seeds `A:B` of the positions as the list of `sweep --failed` has them (every case of the interpreter, and of C the ones C runs, that `matters`): for a position whose cases all pass, `pick --all`."""
    lo, hi = map(int, seeds.split(":"))
    out = []
    for pos in poss:
        for seed in range(lo, hi):
            for i in range(count):
                c = make_case(pos, seed, i)
                if matters(c):
                    out.append({"pos": pos, "seed": seed, "i": i, "run": "interp"})
                    if host_ok(c):
                        out.append({"pos": pos, "seed": seed, "i": i, "run": "c"})
    return out


def cmd_pick(a):
    if a.failed or a.all:
        data = {"failed": all_cases(a.pos, a.all, a.count)} if a.all else json.loads(Path(a.failed).read_text())
        poss = a.pos or sorted({f["pos"] for f in data["failed"]})
        for pos in poss:
            interp, host = picked_entry(pos, data["failed"], a.per, a.cap, a.cap_c)
            total = sum(1 for f in data["failed"] if f["pos"] == pos)
            print(f"    \"{pos}\": ({interp}, {host}),  # {total} cases {'of the seeds' if a.all else 'failed'}, {len(interp)} + {len(host)} picked")
        return 0
    if not a.pos:
        print("evalorder.py pick: give the positions, or --failed FILE, or --all A:B", file=sys.stderr)
        return 2
    lo, hi = map(int, a.seeds.split(":"))
    for pos in a.pos:
        rows = []
        for seed in range(lo, hi):
            v = [sens(make_case(pos, seed, i)) for i in range(a.count)]
            rows.append((sum(v), sum(1 for x in v if x), seed))
        rows.sort(reverse=True)
        print(f"{pos}: " + ", ".join(f"seed {seed} ({tot} pairs in {n} of {a.count} cases)" for tot, n, seed in rows[: a.top]))
    return 0


def _pick_args(p):
    p.add_argument("pos", nargs="*", choices=ALL_POSITIONS)
    p.add_argument("--seeds", default="1:40", help="A:B, the seeds A to B-1")
    p.add_argument("--count", type=int, default=28)
    p.add_argument("--top", type=int, default=5)
    p.add_argument("--failed", help="the JSON file of `sweep --failed`: the `PICKED` items of the cases that failed, by the form (the positions given, or all of the file)")
    p.add_argument("--all", help="A:B, in place of --failed: the cases of the positions given (--count of each seed) in the seeds A to B-1 are taken as they were failed ones (the cases of a position that passes on the build)")
    p.add_argument("--per", type=int, default=2, help="with --failed or --all: the cases of one form that are taken")
    p.add_argument("--cap", type=int, default=12, help="with --failed or --all: the cases of the interpreter that are taken for a position")
    p.add_argument("--cap-c", type=int, default=6, help="with --failed or --all: the cases of C that are taken for a position")


def _gen_args(p):
    p.add_argument("pos", choices=ALL_POSITIONS + ("all",))
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--count", type=int, default=28)
    p.add_argument("--host", action="store_true", help="the cases for C (`[[test.host]]`)")
    p.add_argument("--out", help="a file (default: the standard output)")


def _sweep_args(p):
    p.add_argument("--bin", required=True, help="the `onsa_cases` of a fixed build")
    p.add_argument("--work", required=True, help="where the files are written")
    p.add_argument("--seeds", default="2:4", help="A:B, the seeds A to B-1")
    p.add_argument("--count", type=int, default=28)
    p.add_argument("--pos", nargs="*", choices=ALL_POSITIONS)
    p.add_argument("--hosts", action="store_true", help="the cases of C too (a third of the count)")
    p.add_argument("--show", type=int, default=40, help="the lines of the runner that are shown")
    p.add_argument("--failed", help="a JSON file for the cases that failed (position, seed, number, interpreter or C) and the problems of a file; `pick --failed` reads it")


C = repo.Command  # (add_arguments, run, roles, purpose, when, example)
COMMANDS = {
    "gen": C(_gen_args, cmd_gen, ("parent", "t", "i", "b"),
             "位置の事例を、種と件数から書き出す（期待値は §3.5 の oracle）。`all` は置く全てのファイル（`PLACED` の位置ごとに解釈器の 1 つと、C の件数が 0 でなければ C の 1 つ、`EXTRA` の種、`PICKED` の事例）を書き直す",
             "評価順の事例を足す・種を替えるとき", "evalorder.py gen all"),
    "check": C(lambda p: None, cmd_check, ("parent", "t", "i", "b"),
               "置いた `eval_order_gen_*.onsa` を種から書き直し、違いがあれば出して終了 1。Python だけ（gate の静的な項にできる）",
               "事例か道具を直した後、gate の前", "evalorder.py check"),
    "pick": C(_pick_args, cmd_pick, ("parent", "t", "b"),
              "置く事例を選ぶ（コンパイラは使わない）。引数 `--failed` が無いときは、位置ごとに、順の取り違えで値が変わる兄弟の組（`sens`）が多い種を並べる。"
              "`--all A:B` は、種 A〜B-1 の全ての事例を落ちたものとして扱う（全てが通る位置。`forend` の位置は、端を一度だけ読む oracle と各反復の前に読み直す oracle で値が違う事例だけ）。"
              "`--failed FILE`（`sweep --failed` が書いた JSON）があるときは、落ちた事例を形の署名（`signature`: 文体と、どの事例にもある節点を除いた節点の種類）でまとめ、"
              "署名ごとに小さい事例から `--per` 件、位置ごとに解釈器は `--cap` 件・C は `--cap-c` 件まで、署名を順に回して選び、`PICKED` の項（`\"位置\": ([(種, 番)…], [(種, 番)…]),`）を出す",
              "`PLACED` の種を替えるとき、置く事例を決まった種で抜き出すとき。`--failed` は、固定のバイナリで落ちた事例を `PICKED` に置くとき（`sweep --failed` の後）",
              "evalorder.py pick nest nest_w --seeds 1:40  /  evalorder.py pick --failed P/failed.json --per 2 --cap 12 --cap-c 6  /  evalorder.py pick forend --all 1:80 --per 1 --cap 12 --cap-c 4"),
    "sweep": C(_sweep_args, cmd_sweep, ("parent", "t", "b"),
               "多くの種で書き出して固定の `onsa_cases` に当て（`run_cases.py` 経由）、落ちるもの・検査が拒むものを出す（壊す側の全数の掃引）。"
               "`--failed FILE` は、落ちた事例（位置・種・番・解釈器か C か）と、事例を名指さない問題（検査が拒んだファイル）を JSON に書く",
               "決まった種の外の形を、正規化の直しの前後で確かめるとき。落ちた事例を `PICKED` に置くときは `--failed` を付け、`pick --failed` に渡す",
               "evalorder.py sweep --bin R/target/base/3b19706/onsa_cases --work P/sweep --seeds 2:10 --hosts --failed P/failed.json"),
}  # fmt: skip


def main(argv=None):
    args = repo.parse_command("evalorder.py", __doc__.split("\n")[0], COMMANDS, argv)
    return args.run_(args)


if __name__ == "__main__":
    sys.exit(main())
