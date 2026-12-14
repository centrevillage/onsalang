import sys
sys.argv=["x"]
exec(open("/tmp/advw9/e939/run.py").read().split("g=[")[0])
def gen(n, tail):
    out=["pub struct G0[T] { v: T }"]
    for k in range(1,n+1):
        out.append(f"pub struct G{k}[T] {{ x: G{k-1}[(T, T)], y: G{k-1}[Option[T]] }}")
    out.append(f"pub struct H {{ g: G{n}[U8] }}")
    out.append(tail)
    return "\n".join(out)+"\n"
g=["struct H","struct Other","error","size","panic","internal","struct P","State","struct S","struct Q","struct W"]
run("tt10_use", gen(10,"pub fn f(h: H) -> U8 { 0 }"), grep=g)
run("tt11_use", gen(11,"pub fn f(h: H) -> U8 { 0 }"), grep=g)
run("tt11_nouse", gen(11,""), grep=g)
run("tt12_nouse", gen(12,""), grep=g)
run("tt11_fieldonly", gen(11,"pub struct W { h: H }"), grep=g)
# unused struct with Str / Buf
run("str_unused", "pub struct S { name: Str, x: U8 }\npub struct Q { b: Buf[F32], x: U8 }\npub struct Other { a: U32 }\n", grep=g)
run("str_used", "pub struct S { name: Str, x: U8 }\npub fn f(s: S) -> U8 { s.x }\npub struct Other { a: U32 }\n", grep=g)
# Poly with flow state
poly = """pub flow voice(x: F32 at sample) -> F32 at sample {
    let y = x + ^y * 0.5
    y
}
pub struct Poly { voices: [voice.State; 4], gain: F32 }
pub struct Other { a: U32 }
"""
run("poly", poly, grep=g+["Poly","voices","gain"])
# flow state holding big H (m257)
big = gen2(10,257,"") + """pub flow keep(x: F32 at sample, h: H at init) -> F32 at sample {
    let hh = h
    x + ((hh.g.x.x.x.x.x.x.x.x.x.x.v0.0.0.0.0.0.0.0.0.0.0) as F32)
}
"""
run("bigstate", big, grep=g+["keep"])
