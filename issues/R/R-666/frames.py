import pathlib,sys,re
def leb(b,i):
 n=0
 for k in range(5):
  v=b[i+k]
  n|=(v&127)<<(7*k)
  if v<128: return n,i+k+1
def chunk(b,i):
 n,i=leb(b,i)
 return b[i:i+n],i+n
for f in sys.argv[1:]:
 b=pathlib.Path(f).read_bytes()
 i=8
 while i<len(b):
  t=b[i]
  a,i=chunk(b,i+1)
  if t==5: print(f,leb(a,2)[0]*65536)
  if t!=10: continue
  n,j=leb(a,0)
  for k in range(n):
   u,j=chunk(a,j)
   frames=[leb(u,m.end())[0] for m in re.finditer(b'\x23\x03\x41',u) if u[leb(u,m.end())[1]]==107]
   copies=[leb(u,m.start()+1)[0] for m in re.finditer(b'\x41[\x80-\xff]*[\x00-\x7f]\xfc\x0a\x00\x00',u)]
   if k in (1,2,3):print(k,'frames',frames,'copies',len(copies),copies[-4:],'frame.get (first 40B)',u[:40].hex())
