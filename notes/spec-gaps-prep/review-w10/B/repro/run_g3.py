import subprocess, sys, os
onsa = "/home/user/onsalang/target/release/onsa"
root = sys.argv[1]
for d in sorted(os.listdir(root)):
    p = os.path.join(root, d)
    if not os.path.isdir(p): continue
    c = subprocess.run([onsa, "check"], cwd=p, capture_output=True, text=True, timeout=60)
    b = subprocess.run([onsa, "build", "--target", "host"], cwd=p, capture_output=True, text=True, timeout=60)
    def first(r):
        t = (r.stdout + r.stderr).strip().splitlines()
        errs = [l for l in t if "error[" in l]
        return (" | ".join(e[:170] for e in errs)) if errs else (t[0][:60] if t else "")
    print(f"{d:16} check={c.returncode} [{first(c)}]  build={b.returncode} [{first(b)}]")
