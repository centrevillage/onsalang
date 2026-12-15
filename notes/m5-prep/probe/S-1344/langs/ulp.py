# S-1344 probe: how Python (math) and numpy count ULP, at 0 and across 0
import math, sys
import numpy as np
from numpy.testing._private.utils import nulp_diff  # not exported by numpy.testing in this version
print(sys.version.split()[0], "numpy", np.__version__)
print("math.ulp(1.0) =", math.ulp(1.0), " math.ulp(0.0) =", math.ulp(0.0), " math.ulp(-0.0) =", math.ulp(-0.0))
print("math.nextafter(0.0, 1.0) =", math.nextafter(0.0, 1.0), " nextafter(-0.0, 1.0) =", math.nextafter(-0.0, 1.0))
print("math.nextafter(1.0, 2.0, steps=3) - 1.0 =", math.nextafter(1.0, 2.0, steps=3) - 1.0)
print("math.nextafter(sys.float_info.max, inf) =", math.nextafter(sys.float_info.max, math.inf))
f = np.float32
tiny = np.nextafter(f(0), f(1))
print("numpy nulp_diff(+0, -0) =", nulp_diff(f(0.0), f(-0.0)))
print("numpy nulp_diff(+tiny, -tiny) =", nulp_diff(tiny, -tiny))
print("numpy nulp_diff(1.0, -1.0) =", nulp_diff(f(1.0), f(-1.0)))
print("numpy nulp_diff(MAX, inf) =", nulp_diff(f(np.finfo(f).max), f(np.inf)))
try:
    np.testing.assert_array_max_ulp(f(0.0), f(-0.0), maxulp=0); print("assert_array_max_ulp(+0, -0, maxulp=0): passes")
except AssertionError as e:
    print("assert_array_max_ulp(+0, -0, maxulp=0): fails:", str(e).splitlines()[0])
try:
    np.testing.assert_array_max_ulp(f(np.nan), f(np.nan), maxulp=0); print("assert_array_max_ulp(nan, nan): passes")
except AssertionError as e:
    print("assert_array_max_ulp(nan, nan): fails")
