# mkbig.py <directory>: packages of about 300, 1000 and 5000 lines, copies of the example of the spec.
import re,os,sys
ROOT=os.path.dirname(os.path.abspath(__file__))+'/../../..'
OUT=sys.argv[1]
text=open(ROOT+'/tests/spec/examples/voice.onsa').read()
lines=[l for l in text.splitlines() if not l.startswith('//')]
uses=sorted({l for l in lines if l.startswith('use ')})
body='\n'.join(l for l in lines if not l.startswith('use '))
names=sorted(set(re.findall(r'^(?:pub )?(?:rt )?(?:flow|fn|struct|const) (\w+)',body,re.M)))
def ren(n,i): return f'{n}_V{i}' if n.isupper() else (f'{n}V{i}' if n[0].isupper() else f'{n}_v{i}')
def copy(i): return re.sub(r'\b('+'|'.join(names)+r')\b',lambda m:ren(m.group(1),i),body)
one=len(copy(0).splitlines())
print('one copy',one,'lines',names)
for total in (300,1000,5000):
    k=max(1,round(total/one)); files=max(1,round(total/300)); per=-(-k//files)
    d=f'{OUT}/p{total}'; os.makedirs(d,exist_ok=True)
    open(d+'/onsa.toml','w').write('[package]\nname = "big"\nedition = "2026"\n\n[export]\nprefix = "b_"\n\n[targets.web]\nkind = "wasm-worklet"\n')
    n=0; i=0
    for f in range(files):
        s='\n'.join(uses)+'\n\n'+'\n\n'.join(copy(j) for j in range(i,min(k,i+per)))+'\n'
        i+=per; n+=len(s.splitlines()); open(f'{d}/m{f}.onsa','w').write(s)
        if i>=k: break
    print(d,'copies',k,'files',f+1,'lines',n)
