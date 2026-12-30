def f32(s):
    h=0x811C9DC5
    for b in s.encode(): h=((h^b)*0x01000193)&0xffffffff
    return h
def f128(s):
    h=0x6C62272E07BB014262B821756295C58D; p=(1<<88)+0x13B
    for b in s.encode(): h=((h^b)*p)&((1<<128)-1)
    return h
for a in ("swea","ltijmzj"): print(a,hex(f32(a)&0x7fffffff),hex(f32(a)&0x3fffffff))
print("%032X"%f128("onsa.vst3:com.example.voice"))
print(hex(0x40000000+((65535*16+15)*256+255)))
