# Annex F special values with Python's math module (double only).
import math, sys
inf, nan, z = math.inf, math.nan, 0.0
def same(g, w):
    if isinstance(g, str): return False
    if math.isnan(w): return math.isnan(g)
    return g == w and math.copysign(1, g) == math.copysign(1, w)
bad = n = 0
def ck(name, f, w):
    global bad, n
    n += 1
    try: g = f()
    except Exception as e: g = type(e).__name__
    if not same(g, w):
        bad += 1; print(f"{name:24} got {g} want {w}")
U = {'exp': [(z,1),(-z,1),(-inf,0),(inf,inf),(nan,nan)],
     'exp2': [(z,1),(-z,1),(-inf,0),(inf,inf),(nan,nan)],
     'log': [(z,-inf),(-z,-inf),(1,0),(-1,nan),(inf,inf),(-inf,nan),(nan,nan)],
     'log2': [(z,-inf),(-z,-inf),(1,0),(-1,nan),(inf,inf),(-inf,nan),(nan,nan)],
     'sin': [(z,0),(-z,-0.0),(inf,nan),(-inf,nan),(nan,nan)],
     'cos': [(z,1),(-z,1),(inf,nan),(-inf,nan),(nan,nan)],
     'tan': [(z,0),(-z,-0.0),(inf,nan),(-inf,nan),(nan,nan)],
     'tanh': [(z,0),(-z,-0.0),(inf,1),(-inf,-1),(nan,nan)]}
for f, cs in U.items():
    fn = getattr(math, f, None) or (lambda x: 2.0 ** x)
    for x, w in cs: ck(f"{f}({x})", lambda: fn(x), w)
P = [(z,-3,inf),(-z,-3,-inf),(z,-2,inf),(-z,-2,inf),(z,-0.5,inf),(-z,-0.5,inf),(z,-inf,inf),(-z,-inf,inf),
 (z,3,0),(-z,3,-0.0),(z,2,0),(-z,2,0),(-z,0.5,0),(-1,inf,1),(-1,-inf,1),(1,nan,1),(1,inf,1),(1,-inf,1),
 (nan,z,1),(nan,-z,1),(inf,z,1),(-8,z,1),(-8,0.5,nan),(0.5,-inf,inf),(-0.5,-inf,inf),(2,-inf,0),(-2,-inf,0),
 (0.5,inf,0),(-0.5,inf,0),(2,inf,inf),(-2,inf,inf),(-inf,-3,-0.0),(-inf,-2,0),(-inf,-0.5,0),(-inf,3,-inf),(-inf,2,inf),(-inf,0.5,inf),
 (inf,-1,0),(inf,0.5,inf),(nan,1,nan),(2,nan,nan)]
for x, y, w in P: ck(f"pow({x},{y})", lambda: math.pow(float(x), float(y)), w)
print(f"{bad} of {n} differ from Annex F (Python {sys.version.split()[0]})")
