"""案の構文 `let x default d = e` と `x: T at event default d` を、今の構文に書き換える（試作の処理系で動かすため）。
使い方: python3 expand.py 入力 出力"""
import re, sys

def balanced(s, i, stop):
    """i から、括弧の外の stop の字までの位置"""
    depth = 0
    while i < len(s):
        c = s[i]
        if depth == 0 and s.startswith(stop, i): return i
        if c in '([{': depth += 1
        elif c in ')]}':
            if depth == 0: return i
            depth -= 1
        elif depth == 0 and c == ',' and stop == ',': return i
        i += 1
    raise SystemExit('stop not found')

def flow(text):
    out, starts = text, {}
    # let
    while True:
        m = re.search(r'let (\w+)((?:: [^=\n]*?)?) default ', out)
        if not m: break
        j = balanced(out, m.end(), ' = ')
        d = out[m.end():j]
        # 式の終わり: 次の行が字下げ 2 の let か、字下げの浅い字まで
        k = j + 3
        depth = 0
        while k < len(out):
            c = out[k]
            if c in '([{': depth += 1
            elif c in ')]}': depth -= 1
            elif depth == 0 and (c == '\n' or out.startswith('  //', k)): break
            k += 1
        e = out[j+3:k]
        starts[m[1]] = d
        out = out[:m.start()] + f'let {m[1]}{m[2]} = starts_at({d}, {e})' + out[k:]
    # 入力
    ins = []
    while True:
        m = re.search(r'(\w+): ([^,()]*?) at event default ', out)
        if not m: break
        j = balanced(out, m.end(), ',')
        d = out[m.end():j]
        ins.append((m[1], d)); starts[m[1]] = d
        out = out[:m.start()] + f'{m[1]}_in: {m[2]} at event' + out[j:]
    if ins:
        b = out.index('{\n') + 2
        out = out[:b] + ''.join(f'  let {n} = starts_at({d}, {n}_in)\n' for n, d in ins) + out[b:]
    for n, d in starts.items():
        out = re.sub(r'(prev~\(\^?' + n + r')\)', lambda m: m[1] + ', ' + d + ')', out)
    return out

src = open(sys.argv[1]).read()
parts = re.split(r'(?m)^(?=(?:pub )?flow |test |rt fn |fn |const |struct |enum |impl |///|//)', src)
new = ''.join(flow(p) if re.match(r'(?:pub )?flow ', p) else p for p in parts)
if new != src and 'fn starts_at' not in new:
    lines = new.split('\n')
    last = max([i for i, l in enumerate(lines) if l.startswith('use ')], default=-1)
    lines.insert(last + 1, 'rt fn starts_at[T](d: T, e: T) -> T { e }')
    new = '\n'.join(lines)
open(sys.argv[2], 'w').write(new)
