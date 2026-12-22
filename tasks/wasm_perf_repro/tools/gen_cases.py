"""測る例の一覧と、入力・つまみ・イベントのバイト列を作る。C と JavaScript が同じファイルを読む。
   python3 gen_cases.py <onsa build --target web の出力を集めた場所> <出力先>
   つまみは 1 ブロックに 1 組で、NP 組を繰り返す。入力は NS サンプル。"""
import sys, math, json, struct, re
import numpy as np
pk, out = sys.argv[1:3]
SR, NS, NP = 48000, 96000, 1500
s = math.sin
P = {}   # 名前: (入力の種類, つまみの関数)
def c(name, kind, f=None, ev=None): P[name] = (kind, f, ev)
sv = {
 "onepole": ("audio", lambda b: [500+400*s(.01*b)]),
 "biquad": ("audio", lambda b: [800+600*s(.01*b), .707]),
 "biquad_struct": ("audio", lambda b: [800+600*s(.01*b), .707]),
 "cascade4": ("audio", lambda b: [800+600*s(.01*b), .707]),
 "svf": ("audio", lambda b: [800+600*s(.01*b), 2.0, int((b//500) % 3)]),
 "ladder": ("audio", lambda b: [800+600*s(.01*b), 2.0]),
 "echo": ("audio", lambda b: [.25+.05*s(.002*b), .5]),
 "chorus": ("audio", lambda b: [.8, .003]),
 "schroeder": ("audio", lambda b: [.84, .2]),
 "taps": ("audio", lambda b: [.5]),
 "fir_shift": ("audio", lambda b: [.9+.1*s(.01*b)]),
 "fir_ring": ("audio", lambda b: [.9+.1*s(.01*b)]),
 "sine": ("none", lambda b: [440+200*s(.01*b)]),
 "saw_blep": ("none", lambda b: [440+200*s(.01*b)]),
 "wavetable": ("none", lambda b: [440+200*s(.01*b)]),
 "quad_osc": ("none", lambda b: [440+200*s(.01*b)]),
 "noise": ("none", lambda b: [.5]),
 "adsr": ("gate", lambda b: [.01, .1, .6, .05]),
 "follower": ("audio", lambda b: [.005, .2]),
 "retrig": ("gate", lambda b: [.2]),
 "gated_lfo": ("gate", lambda b: [3.0]),
 "sah": ("trig", lambda b: [1.0]),
 "transport": ("gate", lambda b: [1000]),
 "par_voices": ("none", lambda b: [110+20*s(.01*b), 2000.0]),
 "par_bank": ("audio", lambda b: [200+50*s(.01*b), 8.0]),
 "par_nested": ("audio", lambda b: [.9]),
 "par_gated": ("ramp", lambda b: [110.0, .2]),
 "struct_bank": ("audio", lambda b: [1.0]),
 "mesh2d": ("audio", lambda b: [.2]),
 "additive": ("none", lambda b: [110+20*s(.01*b), .5]),
 "softclip": ("audio", lambda b: [4.0]),
 "clipper": ("audio", lambda b: [4.0, .5]),
 "folder": ("audio", lambda b: [3.0]),
 "crush": ("audio", lambda b: [6.0, 4]),
 "limiter": ("audio", lambda b: [.9995]),
 "smooth_gain": ("audio", lambda b: [.8 if (b//100) % 2 else .2]),
 "wobble": ("audio", lambda b: [2.0, 800.0, .8]),
}
for k, v in sv.items(): c("sv_"+k, *v)
c("survey_ring", "audio"); c("survey_vd", "audio", lambda b: [12000+2000*s(.002*b)])
c("survey_down", "audio", lambda b: [800.0]); c("survey_hold", "audio", lambda b: [4])
c("survey_clip", "audio", lambda b: [4.0]); c("survey_pargate", "ramp", lambda b: [110.0])
c("survey_pardup", "audio", None); c("survey_gain", "audio", None)
c("repro_table_osc", "none", lambda b: [220.0, .5+.5*s(.0013*b)])
c("repro_res_bank", "audio", lambda b: [.5])
c("repro_cycle_osc", "none", lambda b: [110.0, .5+.5*s(.0019*b)])
c("repro_tuned", "audio", lambda b: [700+200*s(.01*b), 1200.0, 2600.0, 100.0])
c("repro_tuned_ev", "audio", None, lambda b: [(0,0,700+200*s(.01*b))] + ([(0,1,1200.0),(0,2,2600.0)] if b == 0 else []))
for k in ("pipe","pipe1","pipe2","pipe3","pipe2n","small"): c("repro_"+k, "audio")
nt = [220,247,277,294,330,294,277,247]
ti, td = [12.9,20.0,27.0,22.0], [2.43,2.2,2.9,3.4]
F1, F2 = [700,400,300,500], [1220,2000,2300,900]
c("sing_kl", "none", {"f0": lambda b: nt[(b//200) % 8], "tongue_index": lambda b: ti[(b//200) % 4], "tongue_diam": lambda b: td[(b//200) % 4]})
c("sing_formant", "none", {"f0": lambda b: nt[(b//200) % 8], "f1": lambda b: F1[(b//200) % 4], "f2": lambda b: F2[(b//200) % 4]})
for k in ("gain","lp1","eq","verb","shaper","shaper_ev"): c("hb_"+k, "audio", None)
chord = [[48,55,60,64],[45,52,57,60],[41,48,53,57],[43,50,55,59]]
def notes(b):
    if b % 250 == 0: return [(0,0,(0x90<<16)|(n<<8)|100) for n in chord[(b//250) % 4]]
    if b % 250 == 200: return [(0,0,(0x80<<16)|(n<<8)|0) for n in chord[(b//250) % 4]]
    return []
c("hb_synth", "none", None, notes)

infos = {}
import glob, os
def leb(d, i):
    r = sh = 0
    while True:
        x = d[i]; i += 1; r |= (x & 127) << sh; sh += 7
        if x < 128: return r, i
def custom(path):
    d = open(path, "rb").read(); i = 8
    while i < len(d):
        t = d[i]; n, j = leb(d, i+1)
        if t == 0:
            l, k = leb(d, j)
            if d[k:k+l] == b"onsa": return json.loads(d[k+l:j+n])
        i = j+n
for f in sorted(glob.glob(pk + "/*/target/web/*.wasm")):
    base = os.path.basename(f)
    for fl in custom(f)["flows"]: infos[fl["name"]] = (base, fl)

blob = bytearray()
def put(b):
    while len(blob) % 8: blob.append(0)
    o = len(blob); blob.extend(b); return o
r = 22222; noise = np.zeros(2*NS)
for i in range(2*NS):
    r ^= (r << 13) & 0xffffffff; r ^= r >> 17; r ^= (r << 5) & 0xffffffff; noise[i] = r/4294967296.0 - .5
t = np.arange(NS)
def aud(ch): return .5*np.sin(2*np.pi*(220+110*ch)*(t % 48000)/SR) + .3*noise[ch*NS:(ch+1)*NS]
ramp = (t % 96000)/48000.0
sig = {"audio": [aud(0), aud(1)], "gate": [(t % 9600 < 4800)*1.0]*2, "trig": [(t % 480 < 240)*1.0]*2,
       "ramp": [np.where(ramp < 1, ramp, 2-ramp)]*2}
inputs = {k: [put(x.astype("<f4").tobytes()) for x in v] for k, v in sig.items()}
cases = []
for name, (kind, f, ev) in P.items():
    base, fl = infos[name]
    d = {"name": name, "file": base, "size": fl["size"], "in": inputs.get(kind) if kind != "none" else None,
         "ich": 0, "och": 1, "psize": 0, "poff": 0, "evoff": 0, "evidx": 0, "init": fl["init"], "proc": fl["process"]}
    if "input" in fl: d["ich"] = fl["input"]["signals"][0].get("channels", 1)
    d["och"] = fl["output"]["signals"][0].get("channels", 1)
    assert (kind != "none") == ("input" in fl), name
    if "params" in fl:
        fs = fl["params"]["fields"]
        if callable(f):
            row = lambda b, f=f: f(b)
            assert len(row(0)) == len(fs), (name, fs)
        else:
            g = f or {}
            row = lambda b, g=g, fs=fs: [g[x["name"]](b) if x["name"] in g else x["param"]["default"] for x in fs]
        fmt = "<" + "".join({"F32": "f", "U32": "I", "I32": "i"}[x["ty"]] for x in fs)
        assert struct.calcsize(fmt) == fl["params"]["size"]
        d["psize"] = fl["params"]["size"]
        d["poff"] = put(b"".join(struct.pack(fmt, *row(b)) for b in range(NP)))
    if ev:
        idx, bs = [0], b""
        for b in range(NP):
            for pos, inp, v in ev(b): bs += struct.pack("<II", pos, inp) + (struct.pack("<f", v) if isinstance(v, float) else struct.pack("<I", v))
            idx.append(len(bs)//12)
        d["evoff"] = put(bs); d["evidx"] = put(struct.pack("<%dI" % (NP+1), *idx))
    cases.append(d)
open(out + "/cases.bin", "wb").write(blob)
json.dump({"NS": NS, "NP": NP, "cases": cases}, open(out + "/cases.json", "w"))
# C の側の表
h = []
for d in cases:
    n = d["name"]; a = {"s": "s"}
    args = {"s": "(%s*)a->s" % n, "params": "a->p", "events": "a->ev", "events_len": "a->nev",
            "input": "a->xs" if d["ich"] > 1 else "a->xs[0]", "output": "a->ys" if d["och"] > 1 else "a->ys[0]", "frames": "a->n"}
    ini = {"s": "(%s*)s" % n, "bulk": "NULL", "sample_rate": "48000.0f"}
    cast = "(const void*)"
    h.append("static int i_%s(void* s) { return %s_init(%s); }" % (n, n, ", ".join(ini[x] for x in d["init"])))
    h.append("static int p_%s(const args* a) { return %s_process(%s); }" % (n, n, ", ".join(args[x] for x in d["proc"])))
h.append("static const bcase CASES[] = {")
for d in cases:
    h.append('  {"%s", %d, i_%s, p_%s, %d, %d, {%s}, %d, %d, %d, %d},' % (d["name"], d["size"], d["name"], d["name"], d["ich"], d["och"],
             ("%d, %d" % tuple(d["in"])) if d["in"] else "0, 0", d["psize"], d["poff"], d["evoff"], d["evidx"]))
h.append("};")
open(out + "/cases.inc", "w").write("\n".join(h) + "\n")
print(len(cases), "例", len(blob), "バイト")
