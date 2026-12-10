import os, subprocess, sys
base = "/private/tmp/claude-501/s/839017397762/scratchpad/w806/u7b/f/b2"
pre = '''pub enum Q {
  A(U32),
  C(Buf[F32]),
  D,
}

pub enum W {
  L(Q),
  M,
  N(Q, U32),
}

fn bz(n: U32) -> Buf[F32] uses {Alloc} {
  Buf.zeroed(n)
}
'''
cases = {
 'a': ("Option[Q]", "Some(Q.D) | None => 100,\n    _ => 400,"),
 'b': ("Option[Q]", "None | Some(Q.A(_)) => 100,\n    _ => 400,"),
 'c': ("Option[Q]", "Some(Q.D) | Some(Q.A(_)) => 100,\n    _ => 400,"),
 'd': ("W", "W.L(Q.D) | W.M => 100,\n    _ => 400,"),
 'e': ("Option[Option[Q]]", "Some(Some(Q.D)) | Some(None) => 100,\n    _ => 400,"),
 'f': ("W", "W.L(Q.D) | W.N(Q.A(_), _) => 100,\n    _ => 400,"),
 'g': ("W", "W.M | W.N(Q.D, 1) => 100,\n    _ => 400,"),
 'h': ("(Option[Q], U32)", "(Some(Q.D), _) | (None, 1) => 100,\n    _ => 400,"),
 'i': ("Option[Q]", "Some(Q.D) | None => 100,\n    Some(Q.C(b)) => b.len(),\n    Some(Q.A(n)) => n,"),
 'j': ("Option[Q]", "Some(Q.D) | None if true => 100,\n    _ => 400,"),
 'k': ("Option[Q]", "Some(Q.D) | Some(Q.A(_)) | None => 100,\n    _ => 400,"),
}
for k, (ty, arms) in cases.items():
    d = f"{base}/h7{k}"
    os.makedirs(d, exist_ok=True)
    open(d + "/onsa.toml", "w").write('[package]\nname = "p"\nedition = "2026"\n')
    open(d + "/p.onsa", "w").write(pre + f'\nfn f(move v: {ty}) -> U32 uses {{Alloc}} {{\n  match move v {{\n    {arms}\n  }}\n}}\n\ntest "t" {{\n  assert 1 == 1\n}}\n')
    out = []
    for b in ('W806U7BF', 'W806U7B'):
        p = subprocess.run(['python3', '-B', '/Users/centrevillage/projects/onsalang/tools/guard.py', 'run', '6', '60', '--', f'/private/tmp/claude-501/s/839017397762/scratchpad/bin/{b}/onsa', 'test', d], capture_output=True, text=True)
        out.append(p.returncode)
    print(k, ty, arms.split('=>')[0].strip(), 'new/old rc', out)
