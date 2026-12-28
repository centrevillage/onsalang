#!/usr/bin/env python3
"""drive.py <onsa> <pkg dir> <prefix> <c file stem> <modes,> <compilers,> [flows regex]: builds the C of each mode,
runs every exported flow of one F32 input and output on the same noise, prints the hash of the output bits and ns/sample."""
import os,re,subprocess,sys,shutil,json
onsa,pkg,pre,stem,modes,ccs=sys.argv[1:7]
rx=re.compile(sys.argv[7] if len(sys.argv)>7 else '.')
N=int(os.environ.get('N','48000')); R=int(os.environ.get('R','5')); CF=os.environ.get('CF','-O2').split()
W=os.path.join(pkg,'out');os.makedirs(W,exist_ok=True)
res={}
for m in modes.split(','):
    d=os.path.join(W,m);shutil.rmtree(d,ignore_errors=True)
    env={**os.environ,'ONSA_PAR':m}
    r=subprocess.run([onsa,'build','--target','host','--out',d,pkg],capture_output=True,text=True,env=env)
    if r.returncode: print(m,r.stdout[-800:],r.stderr[-800:]);sys.exit(1)
    h=open(f'{d}/{stem}.h').read()
    flows=[f for f in re.findall(rf'^int  ?{pre}(\w+)_process\(',h,re.M) if rx.search(f)]
    c=['#include <stdio.h>','#include <stdlib.h>','#include <string.h>','#include <math.h>','#include <time.h>',f'#include "{stem}.h"',
       'static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}',
       f'enum{{N={N}}};static float in[N],out[N];',
       'static unsigned long long h(void){unsigned long long x=1469598103934665603ull;for(int i=0;i<N;i++){unsigned u;memcpy(&u,out+i,4);x=(x^u)*1099511628211ull;}return x;}',
       'int main(void){unsigned s=1;for(int i=0;i<N;i++){s=s*1664525u+1013904223u;in[i]=(int)s*(0.5f/2147483648.0f);}']
    for f in flows:
        U=(pre+f).upper()
        has=bool(re.search(rf'typedef struct {pre}{f}_params',h))
        pd=f'{pre}{f}_params p;{pre}{f}_params_default(&p);' if has else ''
        pa='&p,' if has else ''
        c.append(f'''{{ {pre}{f}* s=aligned_alloc(64,({U}_SIZE+127)&~63);void*b={U}_BULK_SIZE?aligned_alloc(64,({U}_BULK_SIZE+127)&~63):0;{pd}
 double best=1e30;int rc=0;for(int r=0;r<{R};r++){{ rc|={pre}{f}_init(s,b,48000.0f);double t=now();for(int k=0;k+64<=N;k+=64)rc|={pre}{f}_process(s,{pa}in+k,out+k,64);t=now()-t;if(t<best)best=t;}}
 printf("{f} %d %016llx %.3f %d\\n",rc,h(),best/N,(int){U}_SIZE);}}''')
    c.append('return 0;}')
    open(f'{d}/main.c','w').write('\n'.join(c))
    for cc in ccs.split(','):
        e=f'{d}/run-{cc}'
        r=subprocess.run([cc,'-std=c11','-D_POSIX_C_SOURCE=200809L',*CF,'-ffp-contract=off','-fno-fast-math','-I',d,f'{d}/main.c',f'{d}/{stem}.c','-o',e,'-lm'],capture_output=True,text=True)
        if r.returncode: print(m,cc,r.stderr[:1500]);sys.exit(1)
for rep in range(int(os.environ.get('REP','1'))):
  for m in modes.split(','):
    for cc in ccs.split(','):
        o=subprocess.run([f'{W}/{m}/run-{cc}'],capture_output=True,text=True).stdout
        for l in o.splitlines():
            f,rc,hh,ns,sz=l.split()
            k=(f,m,cc)
            v=res.get(k); ns=float(ns)
            res[k]=(rc,hh,min(ns,v[2]) if v else ns,sz)
flows=[];[flows.append(k[0]) for k in res if k[0] not in flows]
print('flow',*[f'{m}:bytes' for m in modes.split(',')],*[f'{m}/{cc}' for cc in ccs.split(',') for m in modes.split(',')],'same',sep='\t')
for f in flows:
    a=[res[(f,m,cc)] for cc in ccs.split(',') for m in modes.split(',')]
    print(f,*[res[(f,m,ccs.split(',')[0])][3] for m in modes.split(',')],*[f'{x[2]:.2f}' for x in a],'yes' if len({(x[0],x[1]) for x in a})==1 else 'NO '+' '.join(x[1][:6]+'/'+x[0] for x in a),sep='\t')
