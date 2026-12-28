#!/usr/bin/env python3
"""The sizes of the states of a package and the bytes of the fields of hoisting: fields.py <onsa> <dir> [-v]"""
import re,subprocess,sys
def states(onsa,d,extra=()):
    r=subprocess.run([onsa,'interface',*extra,d],capture_output=True,text=True)
    if r.returncode: return None,r.stderr+r.stdout[:400]
    out=[];cur=None
    for l in r.stdout.splitlines():
        m=re.search(r'struct (\S+)\.State\s+//.*?size (\d+|[^,]*),',l)
        if m: cur=[m[1],m[2],[]];out.append(cur);continue
        if cur is not None and l.startswith('    '): cur[2].append(l.strip())
        elif cur is not None and l.strip().startswith('pub'): cur=None
    return out,''
if __name__=='__main__':
    s,e=states(sys.argv[1],sys.argv[2])
    if s is None: print(e);sys.exit(1)
    for n,z,f in s:
        print(n,z)
        if '-v' in sys.argv:
            for x in f: print('    ',x)
