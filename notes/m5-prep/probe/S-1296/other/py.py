# S-1296: zero-filled sequences in Python.
import array
import sys

print(sys.version.split()[0])
f = array.array("f", bytes(4 * 2))
print("array('f', bytes(8)) =", list(f))
print("bytearray(2) =", list(bytearray(2)))
print("[0.0] * 2 =", [0.0] * 2)
print("[None] * 2 =", [None] * 2)
fs = [None] * 2
try:
    fs[1](1)
except TypeError as e:
    print("call through None: TypeError:", e)
