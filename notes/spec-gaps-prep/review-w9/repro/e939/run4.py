exec(open("/tmp/advw9/e939/run.py").read().split("g=[")[0])
g=["struct H","struct Other","error","size","panic","internal","State"]
big = gen2(10,257,"") + """rt fn pick(h: H, x: F32) -> F32 { x }
pub flow keep(x: F32 at sample, h: H at init) -> F32 at sample {
    let hh = h
    pick(hh, x)
}
"""
run("bigstate", big, grep=g)
