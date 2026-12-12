#!/usr/bin/env python3
"""The tables of correctly rounded values of the transcendental functions of `std.math` (D-12, spec §13.4).

    python3 -B tools/gen_precision_tables.py                 write every table under tests/precision/ and STAMP
    python3 -B tools/gen_precision_tables.py --check         regenerate in memory, compare with the files (exit 1)
    python3 -B tools/gen_precision_tables.py --only exp,pow  only these functions (both types; STAMP is not written)
    python3 -B tools/gen_precision_tables.py --jobs 4        tables in parallel processes (the bytes do not change)
    python3 -B tools/gen_precision_tables.py --verify        check STAMP against this file and the tables (no mpmath)

For each function (`FUNCTIONS`) and each type (binary32, binary64) it picks `COUNT` inputs: the boundaries of the
function (near 0 and 1, the edges of overflow and underflow, near multiples of pi/4, subnormals, large values) and
then random ones from a fixed seed, and stores each input with its value rounded to nearest, ties to even, by
Ziv's iteration on mpmath (two working precisions whose error intervals round to one value; exact values are
computed exactly). No value passes through a double. The form of the files is tests/precision/FORMAT.md.

Left out (`EXCLUDED`): the inputs whose result C99 Annex F gives (S-1343; the item `SPECIAL` of
crates/onsa_tests/tests/precision.rs checks those bit for bit), which are the NaN and infinite inputs, the input -0,
the poles and the values that are not real numbers (log of x <= 0, pow of the base 0 and of a negative base with
an exponent that is not an integer); and the results that overflow within 2 ULP of the largest finite value
(`overflow_band`). A negative base with an integer exponent is an ordinary result of pow, in its tables.

The fingerprint tests/precision/STAMP holds the hashes of this file and of each table. Only a run that writes
every table (no --only, no --out) writes it, and --verify (the gate's item `precision-tables`) checks it with the
standard library alone: after a change of this file, regenerate every table.
"""
import argparse
import hashlib
import multiprocessing
import random
import struct
import sys
import time
import zlib
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "tests" / "precision"
STAMP = "STAMP"  # the fingerprint in OUT (FORMAT.md)
GENERATOR = Path(__file__).resolve()
COUNT = 4096
MAGIC = b"ONSAPREC"
VERSION = 1
SEED = 0x0A5A_2026  # the seed of every table, mixed with the table's name (`seed`)
# The working precisions of Ziv's iteration, past the target's (`correctly_rounded`).
PRECISIONS = (48, 96, 200, 500, 1200, 3000, 8000)
SLACK = 1 << 12  # the error interval: +-16 units in the last place of the working precision (M has 8 more bits)


class Fmt:
    def __init__(self, name, width, p, emin, emax, ebits):
        self.name, self.width, self.p, self.emin, self.emax, self.ebits = name, width, p, emin, emax, ebits
        self.inf = ((1 << ebits) - 1) << (p - 1)
        self.sign = 1 << (width - 1)
        self.max = self.inf - 1
        self.qmin = emin - p + 1  # the exponent of the smallest subnormal


F32 = Fmt("f32", 32, 24, -126, 127, 8)
F64 = Fmt("f64", 64, 53, -1022, 1023, 11)
FORMATS = (F32, F64)


# ---------------------------------------------------------------- rounding and bits (no mpmath)

def round_dyadic(sign, man, exp, f):
    """The bits of (-1)**sign * man * 2**exp (man >= 0 an integer) rounded to nearest, ties to even, in `f`,
    with subnormals, overflow to infinity and underflow to a signed zero."""
    sbit = f.sign if sign else 0
    if man == 0:
        return sbit
    top = exp + man.bit_length() - 1  # 2**top <= value < 2**(top + 1)
    if top < f.qmin - 1:  # below half the smallest subnormal
        return sbit
    if top > f.emax + 1:
        return sbit | f.inf
    q = max(top, f.emin) - (f.p - 1)  # the exponent of the last place
    if exp >= q:
        n = man << (exp - q)
    else:
        s = q - exp
        n, rem, half = man >> s, man & ((1 << s) - 1), 1 << (s - 1)
        if rem > half or (rem == half and n & 1):
            n += 1
    if n == 0:
        return sbit
    if n >> f.p:  # the carry made 2**p
        n >>= 1
        q += 1
    if n < 1 << (f.p - 1):  # subnormal (q is qmin)
        return sbit | n
    biased = q + f.p - 1 + f.emax
    if biased >= (1 << f.ebits) - 1:
        return sbit | f.inf
    return sbit | (biased << (f.p - 1)) | (n - (1 << (f.p - 1)))


def decode(bits, f):
    """'nan', ('inf', sign) or (sign, man, exp) with the value (-1)**sign * man * 2**exp."""
    sign = 1 if bits & f.sign else 0
    mag = bits & (f.sign - 1)
    biased, frac = mag >> (f.p - 1), mag & ((1 << (f.p - 1)) - 1)
    if biased == (1 << f.ebits) - 1:
        return "nan" if frac else ("inf", sign)
    if biased == 0:
        return (sign, frac, f.qmin)
    return (sign, frac | (1 << (f.p - 1)), biased - f.emax - (f.p - 1))


def is_finite(bits, f):
    return bits & f.inf != f.inf


def bits_of(sign, e, mant, f):
    """The finite float with sign, unbiased exponent e (>= emin) and the p-1 bits of fraction `mant`."""
    return (f.sign if sign else 0) | ((e + f.emax) << (f.p - 1)) | mant


def ge_dyadic(m1, e1, m2, e2):
    """Whether m1 * 2**e1 >= m2 * 2**e2 (m1, m2 > 0), without building huge powers."""
    t1, t2 = e1 + m1.bit_length(), e2 + m2.bit_length()
    if t1 != t2:
        return t1 > t2
    e = min(e1, e2)
    return m1 << (e1 - e) >= m2 << (e2 - e)


def overflow_band(man, exp, f):
    """Whether a value of magnitude man * 2**exp that rounds to infinity is below 2**(emax+1) + 2 ulp(MAX):
    a finite result (MAX) would be within 2 ULP of it on the lattice extended past MAX, so the table leaves
    the point out and keeps only overflows where infinity is the one result within 2 ULP."""
    return not ge_dyadic(man, exp, (1 << f.p) + 2, f.emax + 1 - f.p)


def pack(records, f, arity):
    head = MAGIC + struct.pack("<IIII", VERSION, f.width, arity, len(records))
    word = "<I" if f.width == 32 else "<Q"
    return head + b"".join(struct.pack(word, w) for rec in records for w in rec)


def unpack(data):
    """(width, arity, records) of a table; raises ValueError on a malformed one."""
    if data[:8] != MAGIC:
        raise ValueError("not a table (magic)")
    version, width, arity, count = struct.unpack("<IIII", data[8:24])
    if version != VERSION or width not in (32, 64) or arity not in (1, 2):
        raise ValueError(f"version {version}, width {width}, arity {arity}")
    size = width // 8
    body = data[24:]
    if len(body) != count * (arity + 1) * size:
        raise ValueError(f"{len(body)} bytes for {count} records")
    word = "<I" if width == 32 else "<Q"
    ws = [struct.unpack_from(word, body, i * size)[0] for i in range(len(body) // size)]
    return width, arity, [tuple(ws[i:i + arity + 1]) for i in range(0, len(ws), arity + 1)]


def iroot(m, k):
    """The integer k-th root of m if m is a perfect k-th power, else None."""
    if m < 2:
        return m
    if k > m.bit_length():
        return None
    lo, hi = 1, 1 << (m.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** k < m:
            lo = mid + 1
        else:
            hi = mid
    return lo if lo ** k == m else None


def odd_part(man, exp):
    while man and not man & 1:
        man >>= 1
        exp += 1
    return man, exp


def exact_value(name, args, f):
    """(sign, man, exp) of the exact value when it is a dyadic rational (it can then be a float or a midpoint,
    where Ziv's iteration would not end); None when the value is irrational or a rational that is not dyadic,
    which no float and no midpoint equals."""
    d = [decode(a, f) for a in args]
    s, m, e = d[0]
    if m == 0:  # +0 (the only zero that is kept)
        return {"exp": (0, 1, 0), "exp2": (0, 1, 0), "cos": (0, 1, 0)}.get(name, (0, 0, 0))
    m, e = odd_part(m, e)
    if name == "exp2":
        if e >= 0:  # an integer n: 2**n
            return (0, 1, (-1 if s else 1) * (m << e))
        return None  # 2**(non-integer rational) is irrational
    if name in ("log2",) and m == 1 and not s:
        k = e
        return (1 if k < 0 else 0, abs(k), 0) if k else (0, 0, 0)
    if name == "log" and (s, m, e) == (0, 1, 0):
        return (0, 0, 0)
    if name != "pow":
        return None  # exp, log, sin, cos, tan, tanh of a nonzero float (other than log(1)) are transcendental
    ys, ym, ye = d[1]
    if ym == 0:
        return (0, 1, 0)  # x**0 = 1 (only +0 is kept)
    ym, ye = odd_part(ym, ye)
    n = -ym if ys else ym
    if ye < 0:  # y = n / 2**b with n odd: x**(1/2**b) must be rational
        if s:
            return None  # a negative base and an exponent that is not an integer: no real value (`why_not`)
        k = 1 << -ye
        if k > 4096:
            r = 1 if m == 1 else None
        else:
            r = iroot(m, k)
        if r is None or e % k:
            return None
        m, e = r, e // k
    else:
        n <<= ye
    sign = 1 if s and n & 1 else 0  # (-|x|)**n is negative when n is odd
    if m == 1:
        return (sign, 1, e * n)
    if n < 0 or n * (m.bit_length() - 1) > f.p + 2:
        return None  # 1/m**|n| is not dyadic; an odd part longer than p+1 bits is no float and no midpoint
    return (sign, m ** n, e * n)


# ---------------------------------------------------------------- mpmath

def mpmath():
    import mpmath as mp  # only the generation needs it (the self-test does not)
    return mp


def to_mpf(bits, f):
    mp = mpmath()
    s, m, e = decode(bits, f)
    v = mp.ldexp(mp.mpf(m), e)
    return -v if s else v


def functions():
    mp = mpmath()
    return {
        "exp": mp.exp, "exp2": lambda x: mp.power(2, x), "log": mp.log, "log2": lambda x: mp.log(x) / mp.ln2,
        "sin": mp.sin, "cos": mp.cos, "tan": mp.tan, "tanh": mp.tanh, "pow": mp.power,
    }


def correctly_rounded(name, args, f):
    """(bits, magnitude) of the value of `name` at `args` rounded in `f`; the magnitude (man, exp) is that of a
    working value (for `overflow_band`), or None when Ziv's iteration does not end (the point is left out)."""
    ex = exact_value(name, args, f)
    if ex is not None:
        return round_dyadic(*ex, f), (ex[1], ex[2])
    fn = functions()[name]
    mp = mpmath()
    prev = None
    for extra in PRECISIONS:
        w = f.p + extra
        with mp.workprec(w):
            xs = [to_mpf(a, f) for a in args]
            v = fn(*xs)
        sign, man, exp, bc = v._mpf_
        man = int(man)
        if man == 0:  # a zero claimed by an inexact computation: try more precision
            prev = None
            continue
        k = w + 8 - bc
        big, exp = man << k, exp - k
        lo, hi = round_dyadic(sign, big - SLACK, exp, f), round_dyadic(sign, big + SLACK, exp, f)
        if lo != hi:
            prev = None
            continue
        if prev == lo:
            return lo, (big - SLACK, exp)
        prev = lo
    return None, None


# ---------------------------------------------------------------- the inputs

def seed(name, f):
    return SEED ^ zlib.crc32(f"{name}.{f.name}".encode())


def nearest(expr, f, prec=400):
    """The float nearest the value of `expr()` computed at `prec` bits (for picking inputs only)."""
    mp = mpmath()
    with mp.workprec(prec):
        v = expr()
    sign, man, exp, _ = v._mpf_
    return round_dyadic(sign, int(man), exp, f)


def around(bits, r, f):
    """`bits` and its neighbours within r steps of the same sign (finite)."""
    out = []
    for i in range(-r, r + 1):
        b = bits + i
        if b >= 0 and (b & f.sign) == (bits & f.sign) and is_finite(b, f):
            out.append(b)
    return out


def neg(bits, f):
    return bits ^ f.sign


class Rand:
    def __init__(self, name, f):
        self.r, self.f = random.Random(seed(name, f)), f

    def bits(self, k):
        return self.r.getrandbits(k) if k > 0 else 0

    def below(self, n):
        return self.r.randrange(n)

    def logu(self, tlo, thi, signed=False):
        """A float whose leading bit is at 2**t, t uniform in [tlo, thi] (subnormals below emin)."""
        f = self.f
        t = tlo + self.below(thi - tlo + 1)
        k = min(f.p - 1, t - f.qmin)
        b = round_dyadic(0, (1 << k) | self.bits(k), t - k, f)
        return neg(b, f) if signed and self.bits(1) else b

    def uniform(self, a, b):
        """A float near a + (b - a) * u, u uniform in [0, 1) (a, b: numbers or thunks of mpmath values)."""
        mp = mpmath()
        u = self.bits(64)

        def value():
            lo, hi = (mp.mpf(v() if callable(v) else v) for v in (a, b))
            return lo + (hi - lo) * u / mp.mpf(2) ** 64

        return nearest(value, self.f)

    def pick(self, ways):
        total = sum(w for w, _ in ways)
        k = self.below(total)
        for w, g in ways:
            if k < w:
                return g()
            k -= w


def num(x, f):
    """The float nearest a decimal or integer literal."""
    mp = mpmath()
    return nearest(lambda: mp.mpf(x), f)


def common_small(f):
    """Zero, subnormals, the smallest normals and powers of two from tiny to 1, with both signs."""
    pts = [0, 1, 2, 3, (1 << (f.p - 1)) - 1, 1 << (f.p - 2), 1 << (f.p - 1), (1 << (f.p - 1)) + 1]
    pts += [round_dyadic(0, 1, k, f) for k in range(f.qmin, 1, max(1, (1 - f.qmin) // 64))]
    return pts + [neg(b, f) for b in pts if b]


def trig_points(f, rnd):
    mp = mpmath()
    limit = 38 if f is F32 else 300
    top = nearest(lambda: mp.mpf(10) ** limit, f)
    pts = common_small(f)
    for k in range(-120, 121):
        pts += around(nearest(lambda: k * mp.pi / 4, f), 1 if abs(k) <= 40 else 0, f)
    # The floats nearest a multiple of pi/2 at each scale: the convergents of the continued fraction of
    # 2**(t-p+1) * 2/pi below 2**p (best approximations), for t from 0 to the largest exponent kept.
    tmax = decode(top, f)[2] + f.p - 1
    step = 1 if f is F32 else 4
    for t in range(0, tmax + 1, step):
        with mp.workprec(t + 4 * f.p + 128):
            a = mp.ldexp(2 / mp.pi, t - f.p + 1)
            a = a - mp.floor(a)
            h0, h1, q0, q1 = 0, 1, 1, 0
            qs = []
            for _ in range(80):
                if a == 0:
                    break
                a = 1 / a
                c = int(mp.floor(a))
                a -= c
                q0, q1 = q1, c * q1 + q0
                if q1 >= 1 << f.p:
                    break
                qs.append(q1)
        for q in qs[-2:]:
            b = round_dyadic(0, q, t - f.p + 1, f)
            if b <= top:
                pts += [b, neg(b, f)]
    pts += [top, neg(top, f)]
    for t in range(0, tmax + 1, max(1, tmax // 40)):
        pts.append(round_dyadic(0, 1, t, f))
    rest = [
        (4, lambda: rnd.uniform(lambda: -2 * mp.pi, lambda: 2 * mp.pi)),
        (3, lambda: rnd.logu(f.qmin, tmax, signed=True)),
        (1, lambda: rnd.uniform(-1e4, 1e4)),
        (1, lambda: rnd.logu(-30, 6, signed=True)),
    ]
    return pts, rest


def exp_points(f, rnd, base2):
    mp = mpmath()
    ln = (lambda v: v) if base2 else (lambda v: v * mp.ln2)  # a log2 to the argument
    big = mp.mpf(2) ** (f.emax + 1)
    edges = [
        lambda: ln(mp.log(big - mp.mpf(2) ** (f.emax - f.p), 2)),  # where the value reaches MAX + ulp/2
        lambda: ln(mp.mpf(f.emax + 1)), lambda: ln(mp.mpf(f.emax)),
        lambda: ln(mp.mpf(f.emin)), lambda: ln(mp.mpf(f.qmin)), lambda: ln(mp.mpf(f.qmin - 1)),
        lambda: ln(mp.mpf(f.qmin) - mp.mpf(0.5)),
    ]
    pts = common_small(f)
    for e in edges:
        pts += around(nearest(e, f), 4, f)
    lo, hi = f.qmin - 2, f.emax + 2
    for k in range(2 * lo, 2 * hi + 1, 1 if f is F32 else 8):
        b = nearest(lambda: ln(mp.mpf(k) / 2), f)
        pts += around(b, 1, f) if base2 and k % 2 == 0 else [b]
    for t in range(1, f.p + 3):  # near 1: x = +-2**-t
        pts += [round_dyadic(0, 1, -t, f), round_dyadic(1, 1, -t, f)]
    for x in ("100", "1000", "1e10", "1e30"):
        b = num(x, f)
        pts += [b, neg(b, f)]
    pts += [f.max, neg(f.max, f)]
    rest = [
        (6, lambda: rnd.uniform(lambda: ln(mp.mpf(lo - 1)), lambda: ln(mp.mpf(hi)))),
        # Below 2**-(p+1) the result rounds to 1: common_small has those.
        (3, lambda: rnd.logu(-(f.p + 4), 8, signed=True)),
        (1, lambda: rnd.uniform(-1, 1)),
    ]
    return pts, rest


def log_points(f, rnd):
    mp = mpmath()
    one = round_dyadic(0, 1, 0, f)
    pts = around(one, 40, f)
    pts += [1, 2, (1 << (f.p - 1)) - 1, 1 << (f.p - 1), f.max, f.max - 1]
    for t in range(f.qmin, f.emax + 1, 1 if f is F32 else 4):
        pts += around(round_dyadic(0, 1, t, f), 1, f)
    for x in (lambda: mp.e, lambda: mp.sqrt(2), lambda: mp.sqrt(2) / 2, lambda: mp.mpf(10), lambda: mp.mpf("0.1")):
        pts += around(nearest(x, f), 2, f)
    rest = [
        (5, lambda: rnd.logu(f.qmin, f.emax)),
        (3, lambda: rnd.uniform(0.5, 2)),
        (2, lambda: rnd.uniform(1 - mp.mpf(2) ** -8, 1 + mp.mpf(2) ** -8)),
    ]
    return pts, rest


def tanh_points(f, rnd):
    mp = mpmath()
    pts = common_small(f)
    one = lambda: mp.atanh(1 - mp.mpf(2) ** -(f.p + 1))  # noqa: E731 where tanh rounds to 1
    for e in (one, lambda: mp.atanh(1 - mp.mpf(2) ** -f.p), lambda: mp.atanh(mp.mpf(0.5)),
              lambda: mp.mpf("0.55"), lambda: mp.mpf(2) ** (-(f.p // 2))):
        b = nearest(e, f)
        pts += around(b, 4, f) + around(neg(b, f), 4, f)
    for x in ("1", "2", "10", "20", "40", "100", "1e10", "1e30"):
        b = num(x, f)
        pts += [b, neg(b, f)]
    pts += [f.max, neg(f.max, f)]
    rest = [
        (4, lambda: rnd.uniform(lambda: -one() - 2, lambda: one() + 2)),
        (2, lambda: rnd.logu(-(f.p + 4), 6, signed=True)),
        # The range where musl's tanh and tanhf are the least accurate (W9-01/b).
        (1, lambda: rnd.uniform(mp.mpf("0.1"), mp.mpf("0.26"))),
        (1, lambda: rnd.uniform(-mp.mpf("0.26"), -mp.mpf("0.1"))),
        (1, lambda: rnd.logu(f.qmin, -(f.p + 4), signed=True)),
        (1, lambda: rnd.logu(6, f.emax, signed=True)),
    ]
    return pts, rest


def pow_points(f, rnd):
    mp = mpmath()
    n = lambda x: num(x, f)  # noqa: E731
    pts = []
    two, half = n(2), n("0.5")
    for k in range(f.qmin - 3, f.emax + 3, 1 if f is F32 else 8):
        pts += [(two, n(k)), (half, n(k))]
    for x in ("3", "5", "7", "10", "1.5", "0.1", "0.75"):
        for y in range(-4, 11):
            pts.append((n(x), n(y)))
    # Squares of odd integers of p/2+1 bits: x**2 is an exact midpoint between two floats.
    m = iroot_ceil(1 << f.p) | 1
    for i in range(6):
        pts += [(n(m + 2 * i), n(2)), (round_dyadic(0, (m + 2 * i) ** 2, 0, f), n("0.5"))]
    for i in range(1, 30):
        pts += [(n(i * i), n("0.5")), (n(i * i), n("1.5")), (n(i * i * i), n("-1") if i > 1 else n(1))]
    for y in ("1", "-1", "2", "0.5", "-0.5", "3", "0.25"):
        for _ in range(4):
            pts.append((rnd.logu(f.qmin, f.emax), n(y)))
    for _ in range(8):
        pts += [(n(1), rnd.logu(-20, 20, signed=True)), (rnd.logu(f.qmin, f.emax), 0)]
    one = round_dyadic(0, 1, 0, f)
    for i in (1, 2, 3, 7):
        for j in (f.p - 1, f.p, f.p + 1, f.p + 5):
            for x in (one + i, one - i):
                pts += [(x, round_dyadic(0, 1, j, f)), (x, round_dyadic(1, 1, j, f))]
    for t in (f.emax + 1, f.emin, f.qmin, f.qmin - 1):  # 2**y and 10**y near overflow and underflow
        for b, scale in ((two, lambda: 1), (n(10), lambda: mp.log(10, 2))):
            y = nearest(lambda: mp.mpf(t) / scale(), f)
            pts += [(b, yy) for yy in around(y, 2, f)]

    pts += negative_base_points(f, rnd, one)

    def toward(integer=False):  # y so that x**y lands near 2**t, t across the whole range and past it
        x = rnd.logu(f.qmin, f.emax)
        t = rnd.below(f.emax - f.qmin + 40) + f.qmin - 20
        if integer:  # x < 0: an integer y of either parity
            up = rnd.bits(1)
            return neg(x, f), nearest(lambda: mp.floor(mp.mpf(t) / mp.log(to_mpf(x, f), 2)) + up if x != one
                                      else mp.mpf(t), f, 200)
        return x, nearest(lambda: mp.mpf(t) / mp.log(to_mpf(x, f), 2) if x != one else mp.mpf(t), f, 200)

    rest = [
        (5, toward),
        (3, lambda: (rnd.uniform(0, 4), rnd.uniform(-20, 20))),
        (1, lambda: (rnd.logu(f.qmin, f.emax), rnd.logu(f.qmin, 0, signed=True))),
        (2, lambda: (rnd.uniform(1 - mp.mpf(2) ** -10, 1 + mp.mpf(2) ** -10), rnd.uniform(-2 ** 20, 2 ** 20))),
        # A negative base and an integer exponent (S-1343), about a quarter of the random points.
        (2, lambda: toward(integer=True)),
        (1, lambda: (neg(rnd.uniform(0, 4), f), integral(rnd.below(41) - 20, f))),
        (1, lambda: (neg(rnd.uniform(1 - mp.mpf(2) ** -10, 1 + mp.mpf(2) ** -10), f),
                     integral(rnd.below((1 << 21) + 1) - (1 << 20), f))),
    ]
    return pts, rest


def integral(k, f):
    """The float nearest the integer k."""
    return round_dyadic(1 if k < 0 else 0, abs(k), 0, f)


def negative_base_points(f, rnd, one):
    """The boundaries of pow of a negative base and an integer exponent (S-1343: the target of 2 ULP holds)."""
    mp = mpmath()
    n = lambda x: num(x, f)  # noqa: E731
    p = f.p
    big = [(1 << p) - 3, (1 << p) - 1, 1 << p, (1 << (p - 1)) + 1, 1 << (p + 1)]  # odd up to 2**p, then even
    pts = [(n(-1), integral(k, f)) for k in list(range(-10, 11)) + big + [-k for k in big]]
    pts += [(n(-1), f.max), (n(-1), neg(f.max, f))]
    for x in ("-2", "-3", "-7", "-10", "-1.5", "-0.1", "-0.75"):
        pts += [(n(x), n(y)) for y in range(-4, 11)]
    # Exact midpoints: x**2 and x**3 of an odd x with p+1 bits in the result (ties to even, by sign).
    m2, m3 = iroot_ceil(1 << p) | 1, iroot_ceil3(1 << p) | 1
    for i in range(6):
        pts += [(n(-(m2 + 2 * i)), n(2)), (n(-(m3 + 2 * i)), n(3))]
    for i in (1, 2, 3, 7):  # near -1, large odd and even exponents
        for x in (one + i, one - i):
            for k in ((1 << (p - 1)) - 1, 1 << (p - 1), (1 << p) - 1, 1 << p, 1 << (p + 5)):
                pts += [(neg(x, f), integral(k, f)), (neg(x, f), integral(-k, f))]
    for x in ("-2", "-10", "-1.5", "-0.75"):  # the edges of overflow, of the subnormals and of underflow
        for t in (f.emax + 1, f.emin, f.qmin):
            with mp.workprec(200):
                c = int(mp.floor(mp.mpf(t) / mp.log(abs(to_mpf(n(x), f)), 2)))
            pts += [(n(x), integral(k, f)) for k in range(c - 2, c + 3)]
    for y in (1, -1, 2, -2, 3, -3):
        pts += [(neg(rnd.logu(f.qmin, f.emax), f), integral(y, f)) for _ in range(4)]
    return pts


def iroot_ceil3(m):
    """The least r with r**3 >= m."""
    r = 1 << ((m.bit_length() + 2) // 3)
    while (r - 1) ** 3 >= m:
        r -= 1
    return r


def iroot_ceil(m):
    """The least r with r*r >= m."""
    r = 1 << ((m.bit_length() + 1) // 2)
    while (r - 1) * (r - 1) >= m:
        r -= 1
    return r


POINTS = {
    "exp": lambda f, r: exp_points(f, r, False), "exp2": lambda f, r: exp_points(f, r, True),
    "log": log_points, "log2": log_points, "sin": trig_points, "cos": trig_points, "tan": trig_points,
    "tanh": tanh_points, "pow": pow_points,
}
FUNCTIONS = tuple(POINTS)
ARITY = {name: 2 if name == "pow" else 1 for name in FUNCTIONS}
# Why an input is left out (the keys of the tallies `table` returns).
EXCLUDED = {
    "nan": "a NaN input",
    "inf": "an infinite input",
    "-0": "the input -0",
    "domain": "the value is not a real number or is a pole (log, log2 of x <= 0; pow of x < 0, y not an integer)",
    "base": "the base 0 of pow",
    "band": "the result overflows within 2 ULP of MAX (`overflow_band`)",
    "ziv": "Ziv's iteration did not end",
}


def why_not(name, args, f):
    for a in args:
        d = decode(a, f)
        if d == "nan":
            return "nan"
        if d[0] == "inf":
            return "inf"
        if a == f.sign:
            return "-0"
    x = args[0]
    if name in ("log", "log2") and (x & f.sign or x == 0):
        return "domain"
    if name == "pow" and x == 0:
        return "base"
    if name == "pow" and x & f.sign and not is_integer(args[1], f):
        return "domain"
    return None


def is_integer(bits, f):
    """Whether the finite float `bits` is an integer."""
    _, m, e = decode(bits, f)
    return m == 0 or odd_part(m, e)[1] >= 0


def table(name, f):
    """(records, excluded tallies, number of boundary points kept) of one table."""
    rnd = Rand(name, f)
    edges, rest = POINTS[name](f, rnd)
    arity = ARITY[name]
    seen, records, out = set(), [], {}
    kept_edges = 0

    def take(args):
        args = tuple(args) if arity > 1 else (args,)
        if args in seen:
            return
        seen.add(args)
        why = why_not(name, args, f)
        if why is None:
            y, mag = correctly_rounded(name, args, f)
            if y is None:
                why = "ziv"
            elif not is_finite(y, f) and overflow_band(*mag, f):
                why = "band"
            else:
                records.append(args + (y,))
                return
        out[why] = out.get(why, 0) + 1

    for a in edges[:COUNT // 2]:
        take(a)
    kept_edges = len(records)
    misses = 0
    while len(records) < COUNT:
        before = len(records)
        take(rnd.pick(rest))
        misses = 0 if len(records) > before else misses + 1
        if misses > 100000:
            raise RuntimeError(f"{name}.{f.name}: the random inputs stopped giving new points")
    return records, out, kept_edges


def table_files():
    return [f"{name}.{f.name}.bin" for name in FUNCTIONS for f in FORMATS]


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def stamp_text(generator, tables):
    """The fingerprint (FORMAT.md) of the bytes of the generator and of the tables (file name: bytes)."""
    return "".join(f"{n} {sha256(d)}\n" for n, d in [("generator", generator)] + sorted(tables.items()))


def verify(out, generator):
    """The errors of `out`/STAMP against the bytes of the generator, `table_files` and the tables in `out`."""
    path = out / STAMP
    if not path.is_file():
        return [f"{path}: missing"]
    lines = path.read_text(encoding="ascii", errors="replace").splitlines()
    errors, stamped = [], {}
    for i, line in enumerate(lines, 1):
        parts = line.split(" ")
        if len(parts) != 2 or len(parts[1]) != 64 or parts[0] in stamped or (parts[0] == "generator") != (i == 1):
            errors.append(f"{path}:{i}: not a line of the fingerprint: {line!r}")
        else:
            stamped[parts[0]] = parts[1]
    if stamped.pop("generator", None) != sha256(generator):
        errors.append(f"{GENERATOR.name}: not the hash in {STAMP} (of the generator that made the tables)")
    want, have = set(table_files()), {p.name for p in out.glob("*.bin")}
    errors += [f"{n}: not in {STAMP}" for n in sorted(want - set(stamped))]
    errors += [f"{n}: in {STAMP}, not a table of FUNCTIONS" for n in sorted(set(stamped) - want)]
    errors += [f"{n}: missing" for n in sorted(want - have)]
    errors += [f"{n}: not a table of FUNCTIONS" for n in sorted(have - want)]
    errors += [f"{n}: differs from {STAMP}" for n in sorted(want & have & set(stamped))
               if sha256((out / n).read_bytes()) != stamped[n]]
    return errors


def one(job):
    name, fname = job
    f = F32 if fname == "f32" else F64
    t0 = time.monotonic()
    records, out, edges = table(name, f)
    return name, fname, pack(records, f, ARITY[name]), out, edges, time.monotonic() - t0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="compare the generated bytes with the files; write nothing")
    ap.add_argument("--only", default="", help="comma-separated functions (default: all of %s)" % ",".join(FUNCTIONS))
    ap.add_argument("--jobs", type=int, default=1, help="processes (the bytes are the same for any number)")
    ap.add_argument("--verify", action="store_true", help=f"check {STAMP} against this file and the tables (no mpmath)")
    ap.add_argument("--out", type=Path, help="the directory of the tables (default tests/precision; no STAMP)")
    args = ap.parse_args(argv)
    dest = args.out or OUT
    if args.verify:
        if args.check or args.only:
            ap.error("--verify takes no --check or --only")
        errors = verify(dest, GENERATOR.read_bytes())
        for e in errors:
            print(e)
        if errors:
            print(f"{len(errors)} errors: regenerate every table with mpmath: python3 -B tools/gen_precision_tables.py")
            return 1
        print(f"{STAMP}: the generator and the {len(table_files())} tables match")
        return 0
    names = [n for n in args.only.split(",") if n] or list(FUNCTIONS)
    unknown = [n for n in names if n not in POINTS]
    if unknown:
        ap.error(f"unknown functions: {', '.join(unknown)}")
    jobs = [(n, f.name) for n in names for f in FORMATS]
    t0 = time.monotonic()
    if args.jobs > 1:
        with multiprocessing.Pool(args.jobs) as pool:
            results = pool.map(one, jobs)
    else:
        results = [one(j) for j in jobs]
    bad = 0
    for name, fname, data, out, edges, secs in results:
        path = dest / f"{name}.{fname}.bin"
        excl = ", ".join(f"{k} {v}" for k, v in sorted(out.items())) or "none"
        state = ""
        if args.check:
            if not path.is_file():
                state, bad = " MISSING", bad + 1
            elif path.read_bytes() != data:
                state, bad = " DIFFERS", bad + 1
            else:
                state = " same"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            if not path.is_file() or path.read_bytes() != data:
                path.write_bytes(data)
        print(f"{name}.{fname}: {len(data)} bytes, {edges} boundary points, excluded: {excl}, {secs:.1f}s{state}")
    if not args.check and not args.only and args.out is None:
        text = stamp_text(GENERATOR.read_bytes(), {f"{n}.{fn}.bin": data for n, fn, data, *_ in results})
        if not (dest / STAMP).is_file() or (dest / STAMP).read_text() != text:
            (dest / STAMP).write_text(text)
    print(f"{len(results)} tables in {time.monotonic() - t0:.1f}s")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
