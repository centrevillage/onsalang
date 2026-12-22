"""cases.json から、C の側の表（cases.inc）を作る。状態の大きさは .wasm の表から取り直す。
   python3 cases_inc.py <cases.json> <.wasm の場所> <出力先>
   cases.bin は作り直さない（sin の最後の桁が機械で違い、ハッシュが比べられなくなるため）。"""
import glob, json, sys
src, wdir, out = sys.argv[1:4]

def leb(d, i):
    r = sh = 0
    while True:
        x = d[i]; i += 1; r |= (x & 127) << sh; sh += 7
        if x < 128: return r, i

def table(path):
    d = open(path, "rb").read(); i = 8
    while i < len(d):
        n, j = leb(d, i + 1)
        if d[i] == 0:
            l, k = leb(d, j)
            if d[k:k + l] == b"onsa": return json.loads(d[k + l:j + n])
        i = j + n

flows = {f["name"]: f for p in glob.glob(wdir + "/*.wasm") for f in table(p)["flows"]}
data = json.load(open(src))
h = []; rows = []
for d in data["cases"]:
    n = d["name"]; f = flows[n]
    if f["init"] != d["init"] or f["process"] != d["proc"] or f.get("params", {}).get("size", 0) != d["psize"]:
        sys.exit(f"{n}: 引数かつまみの形が cases.json と違う。gen_cases.py で作り直す")
    d["size"] = f["size"]
    args = {"s": f"({n}*)a->s", "params": "a->p", "events": "a->ev", "events_len": "a->nev",
            "input": "a->xs" if d["ich"] > 1 else "a->xs[0]", "output": "a->ys" if d["och"] > 1 else "a->ys[0]", "frames": "a->n"}
    ini = {"s": f"({n}*)s", "bulk": "NULL", "sample_rate": "48000.0f"}
    h.append(f"static int i_{n}(void* s) {{ return {n}_init({', '.join(ini[x] for x in d['init'])}); }}")
    h.append(f"static int p_{n}(const args* a) {{ return {n}_process({', '.join(args[x] for x in d['proc'])}); }}")
    a, b = d["in"] or (0, 0)
    rows.append(f'  {{"{n}", {d["size"]}, i_{n}, p_{n}, {d["ich"]}, {d["och"]}, {{{a}, {b}}}, {d["psize"]}, {d["poff"]}, {d["evoff"]}, {d["evidx"]}}},')
open(out + "/cases.inc", "w").write("\n".join(h + ["static const bcase CASES[] = {"] + rows + ["};"]) + "\n")
json.dump(data, open(out + "/cases.json", "w"))
