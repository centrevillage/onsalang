import sys
n=int(sys.argv[1]); kind=sys.argv[2] if len(sys.argv)>2 else "tt"
out=["pub struct G0[T] { v: T }"]
for k in range(1,n+1):
    if kind=="tt":
        out.append(f"pub struct G{k}[T] {{ x: G{k-1}[(T, T)], y: G{k-1}[Option[T]] }}")
    else:
        out.append(f"pub struct G{k}[T] {{ x: G{k-1}[(T, T)] }}")
out.append(f"pub struct H {{ g: G{n}[U8] }}")
out.append(f"pub fn f(h: H) -> U8 {{ 0 }}")
print("\n".join(out))
