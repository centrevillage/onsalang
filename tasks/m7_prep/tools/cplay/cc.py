# cc.py <package with a source target `src`>...: the time from a save to a shared library, by the level of optimisation.
import subprocess,time,statistics as st,glob,sys,os,tempfile
O=os.environ.get('ONSA') or os.path.dirname(os.path.abspath(__file__))+'/../../../../target/release/onsa'
X=tempfile.mkdtemp()+'/x'
def t(c,n=7):
    r=[]
    for _ in range(n):
        a=time.perf_counter(); subprocess.run(c,check=True,capture_output=True); r.append((time.perf_counter()-a)*1e3)
    return st.median(r)
for p in sys.argv[1:]:
    d=p; b=t([O,'build','--target','src',d]); cs=glob.glob(d+'/target/src/*.c')
    print(p,'onsa build source %.1f ms, C %d KB'%(b,sum(os.path.getsize(c) for c in cs)//1024),flush=True)
    for cc in ['gcc','clang']:
        for o in ['-O0','-O1','-O2']:
            f=['-std=c11',o,'-ffp-contract=off','-fPIC','-I'+d+'/target/src']
            k=t([cc,*f,'-c',*cs,'-o',X+'.o']) ; l=t([cc,*f,'-shared',*cs,'-o',X+'.so','-lm'])
            print('  %s %s: compile %.0f, with link %.0f ms'%(cc,o,k,l),flush=True)
