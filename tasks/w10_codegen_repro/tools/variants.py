"""実験用: repro.onsa と tract.onsa から Onsa が作った repro_repro.c を、課題ごとに手で直す。

Onsa のソースは変えない。「コンパイラや実行時の関数がこう出すようになったら、どれだけ速くなるか」を測るためだけのもの。
出力は元とビットで同じになる（bench の compare で確かめる）。

  python3 variants.py [--b] [--c] [--ev] <元の repro_repro.c> <書き出し先>

--b    (W10-12 b) u32 の +、-、* から桁あふれの検査を外す。このソースでは全て区間から結果が型に収まると分かる所。
--c    (W10-12 c) res_bank の `par~` の出力を配列に集めてから別の輪で足すのをやめ、一つの輪の中で重みをかけて足す。足す順は同じ。
--ev   (W10-07) tuned の変化の検査を毎サンプルからブロックの頭（____ctl）へ移す。ホストが「変わった」イベントを送る形の真似。
"""
import re
import sys

args = [a for a in sys.argv[1:] if not a.startswith('--')]
flags = {a for a in sys.argv[1:] if a.startswith('--')}
if len(args) != 2 or flags - {'--b', '--c', '--ev'}:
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
    ops = [('onsa__add_u32', '+', 6), ('onsa__sub_u32', '-', 7), ('onsa__mul_u32', '*', 2)]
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

if '--c' in flags:
    src = must_replace(src, '''ONSA__INLINE float repro__res_bank____tick(repro__res_bank__State* s, float x) {
  onsa__arr_f32_6 ys;
  for (uint32_t g__i = UINT32_C(0); g__i < UINT32_C(6); g__i++) {
    float ys__section_0 = repro__section____tick(&s->ys.a[g__i].section_0, x);
    ys.a[g__i] = ys__section_0;
  }
  float g__out = repro__weighted_sum(&ys, &s->gains);
  return g__out;
}
''', '''ONSA__INLINE float repro__res_bank____tick(repro__res_bank__State* s, float x) {
  float sum = 0.0f;
  for (uint32_t g__i = UINT32_C(0); g__i < UINT32_C(6); g__i++) {
    float y = repro__section____tick(&s->ys.a[g__i].section_0, x);
    sum = (float)(sum + (float)(y * s->gains.a[g__i]));
  }
  return sum;
}
''', '--c')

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

open(args[1], 'w').write(src)
