"""cmp.py <旧の dir> <新の dir> <flow の頭 st_strip> <入力ch> <出力ch> <旧の .onsa> [音を入れない=noin]  同じつまみ・同じ入力で 2 つの C の出力をビットで比べる"""
import ctypes as C,re,sys,subprocess,random,struct
import array
old,new,pre,ni,no,src=sys.argv[1:7]; midi=ni=='m'; ni=0 if midi else int(ni);no=int(no)
T={'bool':C.c_bool,'float':C.c_float,'uint32_t':C.c_uint32,'int32_t':C.c_int32,'int8_t':C.c_int8,'uint8_t':C.c_uint8}
rng=[]
t=open(src).read(); t=t[t.index('@export'):]
for m in re.finditer(r'@param\(([^\n]*)\)\s*\n?\s*(\w+): (\w+) at param',t):
    g=lambda k:(lambda x:float(x[1]) if x else None)(re.search(k+r': (-?[\d.]+)',m[1])); rng.append((m[2],m[3],g('min'),g('max')))
def load(d):
    so=f'{d}/x.so'; subprocess.check_call(['gcc','-std=c11','-O1','-ffp-contract=off','-shared','-fPIC','-I'+d,'-o',so]+[f'{d}/{f}' for f in __import__('os').listdir(d) if f.endswith('.c')]+['-lm'])
    h=open(f'{d}/'+[f for f in __import__('os').listdir(d) if f.startswith(pre) and f.endswith('.h') or pre in open(f'{d}/{f}',errors='ignore').read() and f.endswith('.h')][0]).read()
    b=re.search(r'typedef struct %s_params \{(.*?)\} %s_params;'%(pre,pre),h,re.S)[1]
    fs=[(n,T[ty]) for ty,n in re.findall(r'(\w+) (\w+);',b)]
    P=type('P',(C.Structure,),{'_fields_':fs}); sz=lambda k:int(re.search(r'%s_%s +(\d+)'%(pre.upper(),k),h)[1])
    return C.CDLL(so),P,fs,sz('SIZE'),sz('BULK_SIZE')
A,B=load(old),load(new)
assert len(A[2])==len(B[2])==len(rng),(len(A[2]),len(B[2]),len(rng))
print('つまみ',len(rng),'状態',A[3],B[3])
N=128;R=random.Random(1);tot=0;bad=0;sound=0
F=C.c_float*N
for trial in range(24):
    st=[]
    for L,P,fs,s,b in(A,B):
        m=C.create_string_buffer(s+64);mb=C.create_string_buffer(b+64);al=lambda x:(C.addressof(x)+63)&~63
        i=getattr(L,pre+'_init');i.argtypes=[C.c_void_p,C.c_void_p,C.c_float];assert i(al(m),al(mb),48000.0)==0
        pr=getattr(L,pre+'_process');pr.argtypes=[C.c_void_p]*3+[C.c_uint32,C.c_void_p,C.c_uint32] if midi else [C.c_void_p]*4+[C.c_uint32]; pp=P(); d=getattr(L,pre+'_params_default');d.argtypes=[C.c_void_p];d(C.byref(pp))
        if trial==0:
            v=[getattr(pp,f[0]) for f in fs]; st and (print('既定値が同じ:',v==st[0][4]))
            st.append((pr,al(m),pp,(m,mb),v,fs))
        else: st.append((pr,al(m),pp,(m,mb),None,fs))
    for blk in range(60):
        if blk%12==0 and (trial or blk):
            for k,(n,ty,lo,hi) in enumerate(rng):
                if R.random()<.5:
                    v=R.random()<.6 if ty=='Bool' else R.randint(int(lo),int(hi)) if ty in('U32','I32','U8','I8') else R.uniform(lo,hi)
                    for s in st: setattr(s[2],s[5][k][0],v)
        ev=[]
        if midi:
            for pos in sorted(R.sample(range(N),R.choice([0,0,1,2]))):
                u=R.random(); key=R.randint(36,84)
                ev+=[pos,0,(0x900000|key<<8|R.randint(1,127)) if u<.45 else (0x800000|key<<8) if u<.85 else 0xE00000|R.randint(0,127)<<8|R.randint(0,127) if u<.93 else 0xB00100|R.randint(0,127)]
        E_=(C.c_uint32*max(len(ev),1))(*ev)
        xs=[F(*[R.uniform(-.8,.8) for _ in range(N)]) for _ in range(ni)]; outs=[]
        for s in st:
            ys=[F() for _ in range(no)]; I=xs[0] if ni==1 else (C.c_void_p*max(ni,1))(*[C.addressof(x) for x in xs]) ; O=ys[0] if no==1 else (C.c_void_p*no)(*[C.addressof(y) for y in ys])
            (s[0](s[1],C.byref(s[2]),E_,len(ev)//3,O,N) if midi else s[0](s[1],C.byref(s[2]),I,O,N)); outs.append(b''.join(bytes(y) for y in ys))
        tot+=N; bad+=outs[0]!=outs[1]; sound+=any(outs[0])
print(f'{tot} フレーム、違うブロック {bad} / {24*60}、音のあるブロック {sound}')
