"""実験用: repro.onsa と tract.onsa から Onsa が作った repro_repro.c を、課題ごとに手で直す。

Onsa のソースは変えない。「コンパイラや実行時の関数がこう出すようになったら、どれだけ速くなるか」を測るためだけのもの。
出力は元とビットで同じになる（bench の compare で確かめる）。

  python3 variants.py [--b] [--ev] [--over] [--fill] <元の repro_repro.c> <書き出し先>

--b    (W10-12 b) u32 の +、-、* から桁あふれの検査を外す。このソースでは全て区間から結果が型に収まると分かる所。
--ev   (W10-07) tuned の変化の検査を毎サンプルからブロックの頭（____ctl）へ移す。ホストが「変わった」イベントを送る形の真似。
--over (R-629) tract_step3 の var o = s の写し（(*out) = (*s)）を外す。続く輪が、out の全ての要素を読む前に書く。
--fill (R-630, R-631) tract_step2n の l と、tract_step3 の jr・jl の 0 埋めを外す。どれも、埋めた値は読まれない。
"""
import re
import sys

args = [a for a in sys.argv[1:] if not a.startswith('--')]
flags = {a for a in sys.argv[1:] if a.startswith('--')}
if len(args) != 2 or flags - {'--b', '--ev', '--over', '--fill'}:
    sys.exit(__doc__)
src = open(args[0]).read()


def check_count(what, actual, expected):
    if actual != expected:
        sys.exit(f'{what}: expected {expected}, got {actual}')


def must_replace(text, old, new, what, expected=1):
    check_count(what, text.count(old), expected)
    return text.replace(old, new)


def split_call(text, start):
    """text[start] が関数名の頭。( ) の中を最上位のカンマで分け、(引数, 呼び出しの終わり) を返す。"""
    open_paren = text.index('(', start)
    depth, i, parts, cur = 0, open_paren, [], open_paren + 1
    while True:
        c = text[i]
        if c == '(':
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0:
                parts.append(text[cur:i].strip())
                return parts, i + 1
        elif c == ',' and depth == 1:
            parts.append(text[cur:i].strip())
            cur = i + 1
        elif c == '"':
            i = text.index('"', i + 1)
        i += 1


if '--b' in flags:
    ops = [('onsa__add_u32', '+', 7), ('onsa__sub_u32', '-', 14), ('onsa__mul_u32', '*', 2)]
    for name, op, expected in ops:
        count = 0
        while call := re.search(r'\b' + name + r'\(', src):
            pos = call.start()
            parts, end = split_call(src, pos)
            if len(parts) != 4:
                sys.exit(f'unexpected call shape at {pos}: {parts}')
            src = src[:pos] + f'((uint32_t)(({parts[0]}) {op} ({parts[1]})))' + src[end:]
            count += 1
        check_count(name, count, expected)

if '--ev' in flags:
    check = '''  std__core__Option__N10_repro__Tune g__event;
  repro__on_change____tick(&g__event, &s->t__on_change_0);
  if (g__event.tag == 1) {
    repro__tuned____ev_0(&(*s), &g__event.u.v_Some.f0);
  } else {
  }
'''
    src = must_replace(src, check, '', '--ev tick')
    ctl_tail = '''  repro__on_change____ctl(&s->t__on_change_0, &g__t);
'''
    src = must_replace(src, ctl_tail, ctl_tail + check, '--ev ctl')

if '--over' in flags:
    copy = '  (*out) = (*s);\n'
    after = '  for (uint32_t i__1 = UINT32_C(0); i__1 < UINT32_C(44); i__1++) {\n    out->r.a[i__1] = (float)(jr.a'
    src = must_replace(src, copy + after, after, '--over tract_step3')

if '--fill' in flags:
    for arr, n in (('jr', 45), ('jl', 45), ('out->l', 44)):
        fill = ('  {\n    uint32_t onsa__i;\n'
                f'    for (onsa__i = 0; onsa__i < {n}; onsa__i++) {arr}.a[onsa__i] = 0x0p+0f;\n  }}\n')
        src = must_replace(src, fill, '', f'--fill {arr}')

open(args[1], 'w').write(src)
