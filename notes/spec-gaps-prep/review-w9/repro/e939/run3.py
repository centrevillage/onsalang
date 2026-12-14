exec(open("/tmp/advw9/e939/run.py").read().split("g=[")[0])
g=["struct H","struct Other","error","size","panic","internal","struct P","State","struct S","struct Q","struct W","Poly","voices","gain","keep", "Wrap", "struct E", "enum"]
poly = """pub flow voice(x: F32 at sample) -> F32 at sample {
    let y = x + prev~(^y) * 0.5
    y
}
pub struct Poly { voices: [voice.State; 4], gain: F32 }
pub struct Other { a: U32 }
"""
run("poly", poly, grep=g)
run("poly_used", poly+"pub fn mk(sr: F32) -> Poly { Poly { voices: [voice.init(sr), voice.init(sr), voice.init(sr), voice.init(sr)], gain: 0.5 } }\n", grep=g)
big = gen2(10,257,"") + """fn pick(h: H, x: F32) -> F32 { x }
pub flow keep(x: F32 at sample, h: H at init) -> F32 at sample {
    let hh = h
    pick(hh, x)
}
"""
run("bigstate", big, grep=g)
# enum sizes, generic types, nested
run("misc", """pub enum E { A, B(U32), C(F64, U8) }
pub struct Wrap[T] { v: T }
pub struct UseW { w: Wrap[U16], e: E, o: Option[U32] }
struct Unmarked { a: U8 }
priv struct Hidden { a: U8 }
""", grep=g+["Unmarked","Hidden","UseW"])
