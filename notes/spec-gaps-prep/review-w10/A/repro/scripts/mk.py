import sys, os
# usage: mk.py <dir> <file-with-source>  -> makes package dir with onsa.toml and src/main.onsa
d, src = sys.argv[1], sys.argv[2]
os.makedirs(os.path.join(d, "src"), exist_ok=True)
open(os.path.join(d, "onsa.toml"), "w").write(open("/tmp/advA/probe/a/onsa.toml").read())
open(os.path.join(d, "src", "main.onsa"), "w").write(open(src).read())
