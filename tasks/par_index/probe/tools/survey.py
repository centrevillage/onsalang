#!/usr/bin/env python3
"""The bytes of the fields the replicas of `par` keep for hoisting, by what the expression reads:
survey.py <onsa-with-dump> <file or dir>...  -> TSV: package flow size index same both par_other
index: constants and indices only; same: no index (the same value in each replica); both."""
import os,re,subprocess,sys,concurrent.futures as cf
SZ={'Bool':1,'U8':1,'I8':1,'U16':2,'I16':2,'U32':4,'I32':4,'F32':4,'U64':8,'I64':8,'F64':8}
def size(t):
    t=t.strip()
    if t in SZ: return SZ[t]
    m=re.fullmatch(r'\[(.*); (\d+)\]',t)
    if m:
        s=size(m[1]); return None if s is None else s*int(m[2])
    if t.startswith('(') and t.endswith(')'):
        parts=[];d=0;c=''
        for ch in t[1:-1]:
            if ch in '([': d+=1
            if ch in ')]': d-=1
            if ch==',' and d==0: parts.append(c);c=''
            else: c+=ch
        parts.append(c)
        s=[size(p) for p in parts]
        return None if None in s else sum(s)
    return None
def one(onsa,p):
    r=subprocess.run([onsa,'interface',p],capture_output=True,text=True,env={**os.environ,'ONSA_PAR_DUMP':'1'})
    if r.returncode: return p,None,(r.stdout+r.stderr)[:200]
    cls={}
    for l in r.stderr.splitlines():
        f=l.split('\t')
        if f[0]=='PAR': cls[(f[1],f[2])]=(f[3],f[4])
    out=[];cur=None
    lines=r.stdout.splitlines()
    for l in lines:
        m=re.search(r'struct (\S+)\.State\s+//.*?size (\d+)',l)
        if m:
            cur=dict(flow=m[1],size=int(m[2]),index=0,same=0,both=0,unk=0,fields=[],stack=[]);out.append(cur);continue
        if cur is None: continue
        ind=len(l)-len(l.lstrip())
        if not l.startswith('    '): cur=None;continue
        t=l.strip()
        while cur['stack'] and cur['stack'][-1][0]>=ind: cur['stack'].pop()
        m=re.match(r'(\S+): \[par; (\d+)\]',t)
        if m: cur['stack'].append((ind,m[1],int(m[2])));continue
        m=re.match(r'(_hoist_\d+): (.*?)(\s+//.*)?$',t)
        if m and cur['stack']:
            n=1
            for _,_,k in cur['stack']: n*=k
            path='.'.join(x[1] for x in cur['stack'])+'.'+m[1]
            name=cur['flow'].split('.')[-1]
            c=cls.get((name,path))
            s=size(m[2])
            if c is None or s is None: cur['unk']+=1;cur['fields'].append((path,m[2],n,'?'));continue
            cur[c[1]]+=s*n;cur['fields'].append((path,m[2],n,c[1]+'/'+c[0]))
    return p,out,''
if __name__=='__main__':
    onsa=sys.argv[1];ps=[a for a in sys.argv[2:] if a!='-v'];v='-v' in sys.argv
    with cf.ThreadPoolExecutor(4) as ex:
        for p,o,e in ex.map(lambda p:one(onsa,p),ps):
            if o is None:
                print('FAIL',p,e.replace('\n',' ')[:150],sep='\t');continue
            for f in o:
                h=f['index']+f['same']+f['both']
                if h or f['unk'] or v:
                    print('OK',p,f['flow'],f['size'],f['index'],f['same'],f['both'],f['unk'],' '.join(f'{a}:{b}x{c}={d}' for a,b,c,d in f['fields']),sep='\t')
            print('N',p,len(o),sep='\t')
