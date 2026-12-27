#!/usr/bin/env python3
"""分けないビルド（host）と分けたビルド（hb、.wasm は web）の出力をビットで比べる。
入力は x（と Bool の on）だけの flow。領域は 0xA5 で埋めてから init し、途中で一度 reset する。
使い方: python3 -I cmp.py <包の場所> <prefix> <flow 名> ...（名の後に ! を付けると on の入力もある）"""
import subprocess, sys, os, glob, re
d, pre, flows = sys.argv[1], sys.argv[2], sys.argv[3:]
os.chdir(d)
c = '#include "' + os.path.basename(glob.glob("target/host/" + pre + "*.h")[0]) + '''"
#include <stdio.h>
#include <string.h>
static unsigned seed; static float rnd(void) { seed = seed * 1664525u + 1013904223u; return (float)(seed >> 8) / 16777216.0f; }
static _Alignas(16) unsigned char S[1 << 16], B[1 << 16];
#define N 4096
static float x[N], y[N]; static unsigned char on[N];
int main(void) {
'''
for f in flows:
    two = f.endswith("!"); f = f.rstrip("!"); p = pre + f
    arg = f"&(({p}_in){{ x + i, (void*)(on + i) }})" if two else "x + i"
    c += f'''  {{ seed = 7; for (int i = 0; i < N; i++) {{ x[i] = rnd() * 200.0f; on[i] = rnd() > 0.3f; }} memset(S, 0xA5, sizeof S); memset(B, 0xA5, sizeof B);
    {p}* s = ({p}*)S; if (sizeof S < {p.upper()}_SIZE || {p}_init(s, B, 48000.0f)) return 1;
    for (int i = 0; i < N; i += 64) {{ if (i == 2048) {p}_reset(s); if ({p}_process(s, {arg}, y + i, 64)) return 2; }}
    unsigned h = 2166136261u; for (int i = 0; i < N; i++) {{ unsigned u; memcpy(&u, y + i, 4); h = (h ^ u) * 16777619u; }} printf("{f} %08x\\n", h); }}
'''
open("cmp_gen.c", "w").write(c + "  return 0;\n}\n")
out = {}
for t in ("host", "hb"):
    for cc, x in (("gcc-13", ["-fsanitize=address,undefined"]), ("clang-18", [])):
        r = subprocess.run([cc, "-std=c11", "-O2", "-ffp-contract=off", *x, "-I", "target/" + t, "cmp_gen.c", *glob.glob(f"target/{t}/*.c"), "-lm", "-o", "cmp_bin"], capture_output=True, text=True)
        if r.returncode: sys.exit(r.stderr[:1500])
        r = subprocess.run(["./cmp_bin"], capture_output=True, text=True); out[f"{t} {cc}"] = r.stdout if r.returncode == 0 else f"exit {r.returncode} {r.stderr[:300]}"
js = '''const fs=require("fs");const b=fs.readFileSync(process.argv[2]);const m=new WebAssembly.Module(b);const meta=JSON.parse(new TextDecoder().decode(WebAssembly.Module.customSections(m,"onsa")[0]));
const e=new WebAssembly.Instance(m,{}).exports;const mem=e.memory;const base=mem.buffer.byteLength;mem.grow(8);const u8=()=>new Uint8Array(mem.buffer);
let seed=0;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.fround((seed>>>8)/16777216)};const f=Math.fround;const N=4096;
for(let a of process.argv.slice(3)){const two=a.endsWith("!");a=a.replace("!","");const p=PRE+a;const S=base,B=base+65536,X=base+131072,Y=X+N*4,ON=Y+N*4,A=ON+N;
seed=7;const h32=new DataView(mem.buffer);for(let i=0;i<N;i++){h32.setFloat32(X+i*4,f(rnd()*200),true);u8()[ON+i]=rnd()>f(0.3)?1:0;}u8().fill(0xA5,S,S+131072);
if(e[p+"_init"](S,B,48000))throw a;for(let i=0;i<N;i+=64){if(i==2048)e[p+"_reset"](S);let arg=X+i*4;if(two){h32.setUint32(A,X+i*4,true);h32.setUint32(A+4,ON+i,true);arg=A;}if(e[p+"_process"](S,arg,Y+i*4,64))throw a+" process";}
let h=2166136261>>>0;for(let i=0;i<N;i++)h=Math.imul(h^h32.getUint32(Y+i*4,true),16777619)>>>0;console.log(a,h.toString(16).padStart(8,"0"));}'''.replace("PRE", '"' + pre + '"')
open("cmp_gen.js", "w").write(js)
r = subprocess.run(["node", "cmp_gen.js", glob.glob("target/web/*.wasm")[0], *flows], capture_output=True, text=True)
out["web node"] = r.stdout if r.returncode == 0 else r.stderr[:600]
ref = out["host gcc-13"]
for k, v in out.items(): print(k, "同じ" if v == ref else "違う\n" + v)
print(ref)
for f in ("cmp_gen.c", "cmp_gen.js", "cmp_bin"): os.remove(f)
