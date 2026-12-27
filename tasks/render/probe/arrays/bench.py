import subprocess,sys,time,os
onsa=sys.argv[1]; forms=sys.argv[2].split(','); Ns=[int(x) for x in sys.argv[3].split(',')]
tmp=f'/tmp/arr{os.getpid()}'; os.makedirs(tmp,exist_ok=True)
def run(form,N,frames):
    src=subprocess.check_output([sys.executable,'gen.py',form,str(N),str(frames)],text=True)
    p=f'{tmp}/t.onsa'; open(p,'w').write(src)
    t=time.perf_counter(); r=subprocess.run([onsa,'test',p],capture_output=True,text=True); dt=time.perf_counter()-t
    if r.returncode: print(form,N,(r.stdout+r.stderr)[:600]); return None
    return dt
for form in forms:
    row=[]
    for N in Ns:
        a=run(form,N,10)
        if a is None: break
        # choose frames so the difference is about 0.3..1.5 s
        fr=200
        while True:
            b=run(form,N,fr); d=b-a
            if d>0.25 or fr>=200000: break
            fr=min(200000,int(fr*max(2,min(20,0.5/max(d,0.005)))))
        b2=run(form,N,fr); d=min(b,b2)-min(a,run(form,N,10))
        row.append(f'{N}: {d/(fr-10)*1e6:.2f} us')
    print(f'{form:16}','  '.join(row),flush=True)
