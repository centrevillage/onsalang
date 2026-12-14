exec(open("/tmp/advw9/e612/run.py").read().split("BASE=")[0])
vals=", ".join(f"{(i%7)*0.125}" for i in range(1024))
SRC=f'''const SINE: [F32; 1024] = [{vals}]
@export
pub flow a(i: U32 at sample) -> F32 at sample {{
    let t = SINE
    t[i % 1024]
}}
@export
pub flow b(i: U32 at sample) -> F32 at sample {{
    SINE[i % 1024]
}}
@export
pub flow c(i: U32 at sample) -> F32 at sample {{
    let t = SINE at init
    t[i % 1024]
}}
@export
pub rt fn lit(i: U32) -> F32 {{
    let t = [{", ".join(f"{(i%5)*0.25}" for i in range(256))}]
    t[i % 256]
}}
'''
run("big", SRC, cmds=("check","build --target c","interface"), grep=["error","State","t:","size","built"])
