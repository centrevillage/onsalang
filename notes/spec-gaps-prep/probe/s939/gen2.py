import sys
n=int(sys.argv[1]); m=int(sys.argv[2])
f=", ".join(f"v{i}: T" for i in range(m))
out=[f"pub struct G0[T] {{ {f} }}"]
for k in range(1,n+1):
    out.append(f"pub struct G{k}[T] {{ x: G{k-1}[(T, T)] }}")
out.append(f"pub struct H {{ g: G{n}[U8] }}")
out.append("pub struct Other { a: U32, b: F64 }")
out.append(f"pub fn f(h: H) -> U8 {{ 0 }}")
print("\n".join(out))
