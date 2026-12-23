# 同じ本文を par~ の中と、切り出した flow の本体に置き、出力をビットで比べる
import random,subprocess,sys
import os
O=os.environ['ONSA']  # 試作を当ててビルドした onsa
def block(r,ind,vis,depth,uid):
    n=r.randint(2,5); names=[f'v{uid[0]+k}' for k in range(n)]; uid[0]+=n
    out=[]; here=list(vis)
    def atom(k):
        o=r.random()
        if o<.25: return 'x'
        if o<.35: return 'c'
        if o<.45: return 'fi'
        if o<.55: return f'({r.randint(1,9)/8} + 0.0 * c)' if r.random()<.5 else '(0.5 * fi)'
        return r.choice(here or ['x'])
    def back(k): return r.choice(names[k:])
    def term(k):
        o=r.random()
        if o<.3: return f'0.3 * prev~(^{back(k)})'
        if o<.4: return f'0.2 * delay~(^{back(k)} + {atom(k)} * 0.5, {r.randint(2,5)})'
        if o<.45: return f'0.2 * prev~(0.5 * prev~(^{back(k)}) - {atom(k)})'
        if o<.6: return f'lp~({atom(k)}, 0.1 * fi + 0.2)'
        if o<.65: return f'0.3 * prev~({atom(k)} at sample)'
        if o<.72: return f'lp~({atom(k)}, 0.3).when~(x > 0.1)'
        if o<.78: return f'vdelay~(^{back(k)}, 1.0 + 3.0 * abs(sin({atom(k)})), 6) * 0.2'
        if o<.9: return f'{atom(k)} * {atom(k)}'
        return f'sin({atom(k)})'
    for k,nm in enumerate(names):
        o=r.random(); p=' '*ind
        if depth>0 and o<.18:
            a,ra=block(r,ind+2,here,depth-1,uid); b,rb=block(r,ind+2,here,depth-1,uid)
            cond=r.choice(['x > 0.0','c > 0.5',f'{atom(k)} > 0.2'])
            out.append(f'{p}let {nm}: F32 = if~ {cond} {{\n{a}{p}  {ra} + 0.0 * prev~(({ra}) at sample)\n{p}}} else {{\n{b}{p}  {rb}\n{p}}}')
        elif depth>0 and o<.3:
            i=f'i{uid[0]}'; uid[0]+=1
            a,ra=block(r,ind+2,here,depth-1,uid)
            out.append(f'{p}let {nm}s = par~ {i} in 0 ..< 2 {{\n{a}{p}  {ra} * F32.from({i}) + 0.1 * prev~(({ra}) at sample)\n{p}}}\n{p}let {nm}: F32 = {nm}s[0] - {nm}s[1]')
        elif o<.38:
            q=f'q{uid[0]}'; uid[0]+=1
            out.append(f'{p}let {nm}: F32 = if {atom(k)} > 0.0 {{\n{p}  let {q} = {atom(k)} * {atom(k)}\n{p}  {q} + {q} * 0.5\n{p}}} else {{ {atom(k)} }}')
        else:
            out.append(f'{p}let {nm}: F32 = {term(k)} + {term(k)}' if r.random()<.8 else f'{p}let {nm}: F32 = {r.choice(["c * fi","sin(c + 0.3) * 0.5","0.25 + fi","c * 0.5"])}')
        here.append(nm)
    res=' + '.join(names)
    return '\n'.join(out)+'\n',f'({res}) * 0.2'
bad=0; ok=0; rej={}
for seed in range(int(sys.argv[1]),int(sys.argv[2])):
    r=random.Random(seed); b,res=block(r,4,[],2,[0])
    src=f'''use std.math.{{abs, sin}}

flow lp(x: F32 at sample, g: F32 at init) -> F32 at sample {{
  let y = x * g + (1.0 - g) * prev~(^y)
  y
}}

pub flow nest(x: F32 at sample, c: F32 at param) -> F32 at sample {{
  let ys = par~ i in 0 ..< 3 {{
    let fi = 0.3 * F32.from(i)
{b}    {res}
  }}
  ys[0] + ys[1] * ys[2]
}}

flow cell(x: F32 at sample, c: F32 at param, i: U32 at init) -> F32 at sample {{
    let fi = 0.3 * F32.from(i)
{b}    {res}
}}

pub flow split(x: F32 at sample, c: F32 at param) -> F32 at sample {{
  let ys = par~ i in 0 ..< 3 {{ cell~(x, c, i) }}
  ys[0] + ys[1] * ys[2]
}}

test "same" {{
  var a = nest.init(48000.0)
  var b = split.init(48000.0)
  for k in 0 ..< 4 {{
    let x = [0.5, -0.25, 0.75, 0.125, -0.5, 0.3, 0.9, -0.8, 0.2, -0.1, 0.6, 0.4 + 0.1 * F32.from(k)]
    var o: Buf[F32] = Buf.zeroed(12)
    var q: Buf[F32] = Buf.zeroed(12)
    nest.process(inout a, nest.Params {{ c: 0.3 * F32.from(k) }}, x, inout o)
    split.process(inout b, split.Params {{ c: 0.3 * F32.from(k) }}, x, inout q)
    for i in 0 ..< 12 {{ assert o[i].to_bits() == q[i].to_bits() }}
  }}
}}
'''
    open(f'z.onsa','w').write(src)
    p=subprocess.run([O,'test','z.onsa'],capture_output=True,text=True); t=p.stdout+p.stderr
    if '1 passed, 0 failed' in t: ok+=1
    else:
        import re
        cut=src[:src.index('flow cell(')].count(chr(10))+1
        es=[(m.group(2),int(m.group(1))) for m in re.finditer(r'z.onsa:(\d+):\d+: error\[(E\d+)\]',t)]
        n={(c,src.split(chr(10))[l-1]) for c,l in es if l<cut}; q={(c,src.split(chr(10))[l-1]) for c,l in es if l>=cut}
        if es and n!=q and es[0][0]!='E0812': print('codes differ',seed,n,q)
        m=re.search(r'error\[(E\d+)\]',t); k=m.group(1) if m else 'BAD'
        rej[k]=rej.get(k,[])+[seed]
        if not m: open(f'bad{seed}.onsa','w').write(src); open(f'bad{seed}.txt','w').write(t)
        elif k not in ('E0309',) and len(rej[k])<=1: print(seed,t[:600])
print('ok',ok,{k:(len(v),v[:6]) for k,v in rej.items()})
