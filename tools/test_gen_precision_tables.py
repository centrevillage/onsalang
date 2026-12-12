#!/usr/bin/env python3
"""Self-tests of tools/gen_precision_tables.py (tools/selftest.py runs every self-test).

Alone: python3 -B tools/test_gen_precision_tables.py

They check the rounding to binary32 and binary64, the form of the tables, the exact values and the fingerprint
(STAMP), without mpmath.
"""
import contextlib
import io
import random
import struct
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_precision_tables as g  # noqa: E402

F32, F64 = g.F32, g.F64


def f64_bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def f32_bits(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


class Rounding(unittest.TestCase):
    """`round_dyadic`: to nearest, ties to even, with subnormals, overflow and underflow."""

    def test_binary64_against_the_division_of_python(self):
        # int / int in CPython is correctly rounded (to a double), with subnormals.
        r = random.Random(7)
        for _ in range(20000):
            man = r.getrandbits(r.randrange(1, 120))
            exp = r.randrange(-1200, 900)
            sign = r.getrandbits(1)
            num, den = (man << exp, 1) if exp >= 0 else (man, 1 << -exp)
            try:
                want = f64_bits(-(num / den) if sign else num / den)
            except OverflowError:
                want = F64.inf | (F64.sign if sign else 0)
            if man == 0:
                want = F64.sign if sign else 0
            self.assertEqual(g.round_dyadic(sign, man, exp, F64), want, (sign, man, exp))

    def test_binary32_of_doubles(self):
        # A double holds the value exactly; packing it as a float rounds once.
        r = random.Random(8)
        for _ in range(20000):
            man = r.getrandbits(r.randrange(1, 54))
            exp = r.randrange(-200, 100)
            x = float(Fraction(man) * Fraction(2) ** exp)
            if abs(x) >= 2.0 ** 128 or not man:
                continue
            try:
                want = f32_bits(x)
            except OverflowError:  # past MAX + ulp/2 (struct does not round to infinity)
                want = F32.inf
            self.assertEqual(g.round_dyadic(0, man, exp, F32), want, (man, exp))

    def test_binary32_edges(self):
        tiny = F32.qmin  # 2**-149
        self.assertEqual(g.round_dyadic(0, 1, tiny - 1, F32), 0)  # half the smallest subnormal: to even 0
        self.assertEqual(g.round_dyadic(1, 1, tiny - 1, F32), F32.sign)  # the sign of a zero is kept
        self.assertEqual(g.round_dyadic(0, 3, tiny - 1, F32), 2)  # 1.5 subnormals: to even 2
        self.assertEqual(g.round_dyadic(0, 3, tiny - 2, F32), 1)  # 0.75: up
        self.assertEqual(g.round_dyadic(0, 1, -1000, F32), 0)
        self.assertEqual(g.round_dyadic(0, (1 << 24) + 1, -24, F32), f32_bits(1.0))  # 1 + 2**-24: to even 1
        self.assertEqual(g.round_dyadic(0, (1 << 24) + 3, -24, F32), f32_bits(1.0) + 2)
        self.assertEqual(g.round_dyadic(0, (1 << 24) - 1, F32.qmin - 1, F32), 1 << 23)  # carry into normal
        mx = F32.max
        self.assertEqual(g.round_dyadic(0, (1 << 25) - 1, 103, F32), F32.inf)  # MAX + ulp/2: to even, infinity
        self.assertEqual(g.round_dyadic(0, (1 << 26) - 3, 102, F32), mx)  # just below MAX + ulp/2
        self.assertEqual(g.round_dyadic(1, 1, 10 ** 6, F32), F32.sign | F32.inf)

    def test_decode_round_trip(self):
        r = random.Random(9)
        for f in (F32, F64):
            for _ in range(3000):
                b = r.getrandbits(f.width)
                d = g.decode(b, f)
                if d == "nan":
                    self.assertTrue(b & f.inf == f.inf and b & ((1 << (f.p - 1)) - 1))
                elif d[0] == "inf":
                    self.assertEqual(b, f.inf | (f.sign if d[1] else 0))
                else:
                    self.assertEqual(g.round_dyadic(*d, f), b)


class Tables(unittest.TestCase):
    def test_pack_and_unpack(self):
        recs = [(1, 2), (3, 0xFFFF_FFFF)]
        data = g.pack(recs, F32, 1)
        self.assertEqual(len(data), 24 + 2 * 2 * 4)
        self.assertEqual(g.unpack(data), (32, 1, recs))
        recs = [(1, 2, 3)]
        self.assertEqual(g.unpack(g.pack(recs, F64, 2)), (64, 2, recs))
        for bad in (b"NOTATABL" + data[8:], data[:-1]):
            with self.assertRaises(ValueError):
                g.unpack(bad)

    def test_overflow_band(self):
        p, e = F32.p, F32.emax + 1 - F32.p
        self.assertTrue(g.overflow_band((1 << p) + 1, e, F32))  # 2**128 + ulp: MAX is within 2 ULP
        self.assertFalse(g.overflow_band((1 << p) + 2, e, F32))
        self.assertFalse(g.overflow_band(1, 1000, F32))

    def test_left_out(self):
        one = f32_bits(1.0)
        self.assertEqual(g.why_not("exp", (F32.inf,), F32), "inf")
        self.assertEqual(g.why_not("exp", (F32.inf | 1,), F32), "nan")
        self.assertEqual(g.why_not("sin", (F32.sign,), F32), "-0")
        self.assertEqual(g.why_not("log", (0,), F32), "domain")
        self.assertEqual(g.why_not("log2", (f32_bits(-2.0),), F32), "domain")
        self.assertEqual(g.why_not("pow", (0, f32_bits(3.0)), F32), "base")
        self.assertIsNone(g.why_not("pow", (f32_bits(-2.0), f32_bits(3.0)), F32))  # an ordinary result (S-1343)
        self.assertIsNone(g.why_not("pow", (f32_bits(-2.0), f32_bits(2.0 ** 30)), F32))
        self.assertIsNone(g.why_not("pow", (f32_bits(-2.0), 0), F32))
        self.assertEqual(g.why_not("pow", (f32_bits(-2.0), f32_bits(0.5)), F32), "domain")
        self.assertEqual(g.why_not("pow", (f64_bits(-2.0), f64_bits(3.0 + 2.0 ** -51)), F64), "domain")
        self.assertEqual(g.why_not("pow", (F32.sign, f32_bits(3.0)), F32), "-0")
        self.assertEqual(g.why_not("pow", (one, F32.sign), F32), "-0")
        self.assertIsNone(g.why_not("pow", (one, f32_bits(-3.5)), F32))


class Exact(unittest.TestCase):
    """`exact_value`: the dyadic values, which Ziv's iteration could not settle."""

    def ex(self, name, *xs, f=F32):
        bits = f32_bits if f is F32 else f64_bits
        v = g.exact_value(name, tuple(bits(x) for x in xs), f)
        return None if v is None else (-1 if v[0] else 1) * Fraction(v[1]) * Fraction(2) ** v[2]

    def test_values(self):
        self.assertEqual(self.ex("exp", 0.0), 1)
        self.assertEqual(self.ex("cos", 0.0), 1)
        self.assertEqual(self.ex("sin", 0.0), 0)
        self.assertEqual(self.ex("log", 1.0), 0)
        self.assertEqual(self.ex("log2", 0.125), -3)
        self.assertEqual(self.ex("exp2", -150.0), Fraction(1, 2 ** 150))
        self.assertEqual(self.ex("pow", 4097.0, 2.0), 4097 ** 2)
        self.assertEqual(self.ex("pow", 9.0, 1.5), 27)
        self.assertEqual(self.ex("pow", 0.25, -0.5), 2)
        self.assertEqual(self.ex("pow", 5.0, 0.0), 1)
        self.assertEqual(self.ex("pow", 2.0, -149.0), Fraction(1, 2 ** 149))

    def test_negative_bases(self):
        for f in (F32, F64):
            self.assertEqual(self.ex("pow", -2.0, 3.0, f=f), -8)
            self.assertEqual(self.ex("pow", -2.0, -2.0, f=f), Fraction(1, 4))
            self.assertEqual(self.ex("pow", -2.0, -3.0, f=f), Fraction(-1, 8))
            self.assertEqual(self.ex("pow", -0.5, 3.0, f=f), Fraction(-1, 8))
            self.assertEqual(self.ex("pow", -2.5, 3.0, f=f), Fraction(-125, 8))
            self.assertEqual(self.ex("pow", -2.5, 2.0, f=f), Fraction(25, 4))
            self.assertEqual(self.ex("pow", -3.0, 0.0, f=f), 1)
            for k in (0, 1, 2, 7, 10, 2 ** 23 - 1, 2 ** 23, 2 ** 24 - 1, 2 ** 24, 2.0 ** 100):
                for y in (k, -k):
                    self.assertEqual(self.ex("pow", -1.0, float(y), f=f), -1 if int(y) % 2 else 1, y)
            self.assertIsNone(self.ex("pow", -3.0, -1.0, f=f))  # -1/3: not dyadic
            self.assertIsNone(self.ex("pow", -4.0, 0.5, f=f))  # not real (`why_not` leaves it out)
        # (-2)**127 is finite in binary32 and negative; (-2)**129 overflows to -infinity, (-2)**-151 to -0.
        bits = lambda *xs: g.round_dyadic(*g.exact_value("pow", tuple(f32_bits(x) for x in xs), F32), F32)  # noqa: E731
        self.assertEqual(bits(-2.0, 127.0), f32_bits(-(2.0 ** 127)))
        self.assertEqual(bits(-2.0, 129.0), F32.sign | F32.inf)
        self.assertEqual(bits(-2.0, -151.0), F32.sign)
        self.assertEqual(bits(-2.0, -150.0), 0)
        self.assertEqual(bits(-257.0, 3.0), f32_bits(-16974592.0))  # a midpoint: ties to even

    def test_irrational_or_not_dyadic(self):
        for args in (("exp", 1.0), ("sin", 1.0), ("log", 2.0), ("log2", 3.0), ("exp2", 0.5), ("pow", 2.0, 0.5),
                     ("pow", 3.0, -1.0), ("pow", 3.0, 100.0), ("pow", 1.5, 0.5)):
            self.assertIsNone(self.ex(*args), args)
        # 4097**2 is a midpoint of binary32: ties to even.
        self.assertEqual(g.round_dyadic(0, 4097 ** 2, 0, F32), f32_bits(16785408.0))

    def test_rounds_exact_ties(self):
        self.assertEqual(g.round_dyadic(*g.exact_value("exp2", (f32_bits(-150.0),), F32), F32), 0)


class Stamp(unittest.TestCase):
    """The fingerprint: `verify` against the generator and the tables, written only by a run of every table."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.gen = b"the generator\n"
        self.tables = {n: n.encode() * 3 for n in g.table_files()}
        for n, d in self.tables.items():
            (self.dir / n).write_bytes(d)
        (self.dir / g.STAMP).write_text(g.stamp_text(self.gen, self.tables))

    def errors(self, gen=None):
        return g.verify(self.dir, self.gen if gen is None else gen)

    def test_passes_when_all_match(self):
        self.assertEqual(len(self.tables), 18)
        self.assertEqual(self.errors(), [])
        lines = (self.dir / g.STAMP).read_text().splitlines()
        self.assertEqual(lines[0], "generator " + g.sha256(self.gen))
        self.assertEqual(len(lines), 19)

    def test_fails_on_each_difference(self):
        self.assertIn("not the hash", self.errors(self.gen + b" ")[0])
        (self.dir / "exp.f32.bin").write_bytes(b"changed")
        self.assertEqual(self.errors(), ["exp.f32.bin: differs from STAMP"])
        (self.dir / "exp.f32.bin").unlink()
        self.assertEqual(self.errors(), ["exp.f32.bin: missing"])
        (self.dir / "exp.f32.bin").write_bytes(self.tables["exp.f32.bin"])
        (self.dir / "sqrt.f32.bin").write_bytes(b"x")
        self.assertEqual(self.errors(), ["sqrt.f32.bin: not a table of FUNCTIONS"])
        (self.dir / "sqrt.f32.bin").unlink()
        (self.dir / g.STAMP).write_text(g.stamp_text(self.gen, {**self.tables, "sqrt.f32.bin": b"x"}))
        self.assertEqual(self.errors(), ["sqrt.f32.bin: in STAMP, not a table of FUNCTIONS"])
        del self.tables["exp.f32.bin"]
        (self.dir / g.STAMP).write_text(g.stamp_text(self.gen, self.tables))
        self.assertEqual(self.errors(), ["exp.f32.bin: not in STAMP"])
        (self.dir / g.STAMP).write_text("generator 00\n")
        self.assertEqual(len(self.errors()), 2 + 18)  # the line, the generator and every table
        (self.dir / g.STAMP).unlink()
        self.assertEqual(self.errors(), [f"{self.dir / g.STAMP}: missing"])

    def run_main(self, argv):
        """`main` with OUT and GENERATOR in the temporary directory and tables made without mpmath."""
        (self.dir / "gen.py").write_bytes(self.gen)
        fake = lambda job: (*job, f"{job[0]}.{job[1]}.bin".encode() * 3, {}, 0, 0.0)  # noqa: E731
        with mock.patch.object(g, "OUT", self.dir), mock.patch.object(g, "GENERATOR", self.dir / "gen.py"), \
                mock.patch.object(g, "one", fake), contextlib.redirect_stdout(io.StringIO()) as out:
            return g.main(argv), out.getvalue()

    def test_only_a_run_of_every_table_writes_it(self):
        (self.dir / g.STAMP).unlink()
        self.assertEqual(self.run_main(["--only", "exp"])[0], 0)
        self.assertEqual(self.run_main(["--out", str(self.dir)])[0], 0)
        self.assertFalse((self.dir / g.STAMP).exists())
        self.assertEqual(self.run_main(["--verify"])[0], 1)
        self.assertEqual(self.run_main([])[0], 0)
        self.assertEqual(self.run_main(["--verify"]), (0, "STAMP: the generator and the 18 tables match\n"))
        self.gen += b" "  # the generator changed: --only does not mend the fingerprint
        self.assertEqual(self.run_main(["--only", "exp"])[0], 0)
        code, out = self.run_main(["--verify"])
        self.assertEqual(code, 1)
        self.assertIn("gen.py: not the hash in STAMP", out)


if __name__ == "__main__":
    unittest.main()
