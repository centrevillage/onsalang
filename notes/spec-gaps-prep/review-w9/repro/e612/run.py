import subprocess, os, sys
ONSA="/home/user/bin/onsa"
TOML='''[package]
name = "t"
edition = "2026"

[export]
prefix = "t_"

[targets.c]
kind = "source"
lang = "c"
platform = "thumbv7em-none-eabihf"
fp = "strict"
provides = []
'''
def run(name, src, cmds=("check",), grep=None, toml=TOML, show=14):
    d=os.path.join("/tmp/advw9/e612", name); os.makedirs(d, exist_ok=True)
    open(os.path.join(d,"onsa.toml"),"w").write(toml)
    open(os.path.join(d,"t.onsa"),"w").write(src)
    for c in cmds:
        p=subprocess.run([ONSA]+c.split()+[d], capture_output=True, text=True, timeout=120)
        out=(p.stdout+p.stderr).splitlines()
        if grep: out=[l for l in out if any(g in l for g in grep)]
        print(f"## {name} {c} rc={p.returncode}")
        for l in out[:show]: print("   ", l[:220])
BASE='''const SINE: [F32; 8] = [0.0, 0.7071, 1.0, 0.7071, 0.0, -0.7071, -1.0, -0.7071]
@export
pub rt fn look(i: U32) -> F32 { SINE[i % 8] }
'''
run("mem_ram_const", "@mem(ram)\n"+BASE)
run("mem_bulk_const", "@mem(bulk)\n"+BASE)
run("mem_fast_const", "@mem(fast)\n"+BASE)
run("mem_fast_let", '''@export
pub flow f(x: F32 at sample) -> F32 at sample {
    @mem(fast) let d = delay~(x, 4)
    d
}
''')
run("mem_ram_let", '''@export
pub flow f(x: F32 at sample) -> F32 at sample {
    @mem(ram) let d = delay~(x, 4)
    d
}
''')
run("mem_bulk_let", '''@export
pub flow f(x: F32 at sample) -> F32 at sample {
    @mem(bulk) let d = delay~(x, 4)
    d
}
''', cmds=("check","interface"), grep=["error","State","buf","d:","d."])
run("mem_bulk_nondelay", '''const SINE: [F32; 4] = [0.0, 1.0, 0.0, -1.0]
@export
pub flow f(x: F32 at sample) -> F32 at sample {
    @mem(bulk) let t = SINE
    x + t[0]
}
''')
run("str_const", 'const NAMES: [Str; 2] = ["a", "b"]\n')
run("assoc_mem", '''struct P { x: F32 }
impl P {
    @mem(ram)
    const ZERO: P = P { x: 0.0 }
}
''')
