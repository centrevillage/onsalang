"""新しい書き方（struct・enum の @param）を、今の書き方の平らな入力に開く。動かして確かめるための道具で、コンパイラの試作ではない。
使い方: expand.py <元の pkg> <出す pkg>"""
import re,sys,pathlib,shutil
src,dst=map(pathlib.Path,sys.argv[1:3])
if dst.exists(): shutil.rmtree(dst)
shutil.copytree(src,dst,ignore=shutil.ignore_patterns('target'))
files={p:p.read_text() for p in dst.rglob('*.onsa')}
def close(t,i):
    o=t[i]; c={'(':')','{':'}','[':']'}[o]; d=0; q=False
    while True:
        ch=t[i]
        if ch=='"': q=not q
        elif not q:
            if t.startswith('//',i): i=t.index('\n',i)
            elif ch==o: d+=1
            elif ch==c:
                d-=1
                if d==0: return i
        i+=1
def split(s):
    out=[];d=0;q=False;cur='';i=0
    while i<len(s):
        ch=s[i]
        if ch=='"': q=not q
        if not q:
            if s.startswith('//',i):
                i=s.find('\n',i);
                if i<0: break
                continue
            if ch in '([{': d+=1
            if ch in ')]}': d-=1
            if ch==',' and d==0: out.append(cur.strip()); cur=''; i+=1; continue
        cur+=ch; i+=1
    if cur.strip(): out.append(cur.strip())
    return out
def attr(s):
    m=re.match(r'\s*@param\(',s)
    if not m: return None,s.strip()
    e=close(s,m.end()-1); kv={}
    for a in split(s[m.end():e]):
        k,v=a.split(':',1); kv[k.strip()]=v.strip()
    return kv,s[e+1:].strip()
structs={};enums={};consts={};home={}
for p,t in files.items():
    for m in re.finditer(r'(?:pub )?struct (\w+)[^{;]*\{',t):
        body=t[m.end():close(t,m.end()-1)]
        if '@param' in body:
            fs=[]
            for f in split(re.sub(r'^\s*///.*$','',body,flags=re.M)):
                kv,r=attr(f); n,r=r.split(':',1); ty,_,dv=r.partition('=')
                fs.append((n.strip(),ty.strip(),dv.strip(),kv or {}))
            structs[m[1]]=fs; home[m[1]]=p
    for m in re.finditer(r'(?:pub )?enum (\w+)[^{;]*\{',t):
        body=t[m.end():close(t,m.end()-1)]; enums[m[1]]=[attr(v) for v in split(re.sub(r'^\s*///.*$','',body,flags=re.M))]; home[m[1]]=p
    for m in re.finditer(r'const (\w+): [^=]+= ',t):
        i=m.end()
        if t[i] in '[' or re.match(r'\w+ \{',t[i:]):
            j=t.index('{',i) if t[i]!='[' else i; consts[m[1]]=t[i:close(t,j)+1]
def leaves(path,name,ty,dv,kv,label):
    """-> (葉の一覧, 組み直す式)"""
    dv=dv.strip(); dv=consts.get(dv,dv); lab=kv.get('label','"%s"'%name).strip('"')
    lab=(label+' '+lab).strip()
    m=re.match(r'\[(.+); (\d+)\]$',ty)
    if m:
        dvs=split(dv[1:-1]) if dv.startswith('[') and ';' not in dv else [dv[1:].split(';')[0].strip() if dv else '']*int(m[2])
        ls=[];ex=[]
        for i in range(int(m[2])):
            a,b=leaves(path+[str(i)],name,m[1],dvs[i],{'label':'"%s %d"'%(lab,i+1)},''); ls+=a; ex.append(b)
        return ls,'['+', '.join(ex)+']'
    if ty in structs:
        given={}
        if dv:
            for a in split(dv[dv.index('{')+1:-1]):
                if a!='...': k,v=a.split(':',1); given[k.strip()]=v.strip()
        ls=[];ex=[]
        for n,t2,d2,kv2 in structs[ty]:
            a,b=leaves(path+[n],n,t2,given.get(n,d2),kv2,lab); ls+=a; ex.append(f'{n}: {b}')
        return ls,ty+' { '+', '.join(ex)+' }'
    flat='_'.join(path); keys={k:v for k,v in kv.items() if k not in('label','id')}
    ident='.'.join(x for x in path)
    if ty in enums:
        vs=enums[ty]; dn=[v for _,v in vs].index(dv.split('.')[1])
        s=f'  @param(min: 0, max: {len(vs)-1}, default: {dn}, label: "{lab}", id: "{ident}")\n  {flat}: U32 at param,\n'
        chain=f'{ty}.{vs[-1][1]}'
        for i in reversed(range(len(vs)-1)): chain=f'if {flat} == {i} {{ {ty}.{vs[i][1]} }} else {{ {chain} }}'
        return [s],chain
    keys['default']=dv or keys['default']
    a=', '.join(f'{k}: {v}' for k,v in keys.items())
    return [f'  @param({a}, label: "{lab}", id: "{ident}")\n  {flat}: {ty} at param,\n'],flat
def strip_attrs(t):
    for kind in('struct','enum'):
        out='';i=0
        for m in re.finditer(r'(?:pub )?'+kind+r' (\w+)[^{;]*\{',t):
            e=close(t,m.end()-1); b=re.sub(r'[ \t]*@param\((?:[^()"]|"[^"]*")*\)\s*',lambda k:'  ',t[m.end():e]); out+=t[i:m.end()]+b; i=e
        t=out+t[i:]
    return t
for p,t in files.items():
    m=re.search(r'@export[^{]*?flow (\w+)\(',t,re.S)
    if m:
        a=m.end()-1; b=close(t,a); items=split(t[a+1:b]); out='';lets=[]
        for it in items:
            kv,r=attr(it); mm=re.match(r'(\w+): (.+) at param$',r)
            if kv is not None and mm and (mm[2] in structs or mm[2] in enums or re.match(r'\[(\w+);',mm[2]) and re.match(r'\[(\w+);',mm[2])[1] in structs):
                nolabel=kv.get('label')=='""'; path=[] if kv.get('id')=='""' else [mm[1]]
                ls,ex=leaves(path or [],mm[1],mm[2],kv.get('default',''),{k:v for k,v in kv.items() if k!='id'},'')
                if mm[2] in enums: ls=[x.replace(f'  {mm[1]}: U32',f'  {mm[1]}_n: U32') for x in ls]; ex=re.sub(r'\b%s == '%mm[1],mm[1]+'_n == ',ex)
                out+=''.join(ls); lets.append(f'  let {mm[1]} = {ex}\n')
            else: out+='  '+it+',\n'
        need={w for l in lets for w in re.findall(r'\b[A-Z]\w*',l) if w in home and home[w]!=p and not re.search(r'^use .*\b%s\b'%w,t,re.M)}
        k=t.index('{',b); t=t[:a+1]+'\n'+out+t[b:k+1]+'\n'+''.join(lets)+t[k+1:].lstrip('\n')
        for w in need:
            u=f'use {home[w].stem}.{w}\n'; i=re.search(r'^use ',t,re.M).start(); t=t[:i]+u+t[i:]
    p.write_text(strip_attrs(t))
