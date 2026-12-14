import subprocess, sys, shlex
ONSA = '/home/user/onsalang/target/release/onsa'
# usage: run.py CWD 'args...' 'args...'
cwd = sys.argv[1]
for a in sys.argv[2:]:
    try:
        p = subprocess.run([ONSA] + shlex.split(a), cwd=cwd, capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired:
        print(f'$ onsa {a}\n  TIMEOUT'); continue
    out = (p.stdout + p.stderr).strip().splitlines()
    print(f'$ onsa {a}   -> exit {p.returncode}')
    for l in out[:14]:
        print('   | ' + l[:200])
    if len(out) > 14: print(f'   | ... ({len(out)} lines)')
