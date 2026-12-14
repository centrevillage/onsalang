import subprocess, sys, os, time
ONSA="/home/user/bin/onsa"
def run(name, src, cmds=("check","interface"), grep=None, toml=None):
    d=os.path.join("/tmp/advw9/e939", name); os.makedirs(d, exist_ok=True)
    open(os.path.join(d,"onsa.toml"),"w").write(toml or '[package]\nname = "w"\nedition = "2026"\n')
    open(os.path.join(d,"w.onsa"),"w").write(src)
    for c in cmds:
        t=time.time()
        try:
            p=subprocess.run([ONSA]+c.split()+[d], capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            print(name, c, "TIMEOUT"); continue
        out=p.stdout+p.stderr
        lines=out.splitlines()
        if grep: lines=[l for l in lines if any(g in l for g in grep)]
        print(f"## {name} {c} rc={p.returncode} {time.time()-t:.2f}s")
        for l in lines[:12]: print("   ", l[:200])
def gen2(n,m,tail=""):
    f=", ".join(f"v{i}: T" for i in range(m))
    out=[f"pub struct G0[T] {{ {f} }}"]
    for k in range(1,n+1):
        out.append(f"pub struct G{k}[T] {{ x: G{k-1}[(T, T)] }}")
    out.append(f"pub struct H {{ g: G{n}[U8] }}")
    out.append("pub struct Other { a: U32, b: F64 }")
    out.append(tail)
    return "\n".join(out)+"\n"
g=["struct H","struct Other","error","size","panic","internal"]
run("m256", gen2(10,256,"pub fn f(h: H) -> U8 { 0 }"), grep=g)
run("m257", gen2(10,257,"pub fn f(h: H) -> U8 { 0 }"), grep=g)
run("m257_nouse", gen2(10,257,""), grep=g)
run("m300", gen2(10,300,"pub fn f(h: H) -> U8 { 0 }"), grep=g)
