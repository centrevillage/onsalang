"""実験用: repro.onsa から Onsa が作った onsa_repro.c を、課題ごとに手で直す。

Onsa のソースは変えない。「コンパイラや実行時の関数がこう出すようになったら、どれだけ速くなるか」を測るためだけのもの。
出力は元とビットで同じになる（bench の compare で確かめる）。

  python3 variants.py [--a] [--b] [--c] [--copy] [--ev] <元の onsa_repro.c> <書き出し先>

--a    (W10-12 a) `U32.trunc_sat_from(F32)` を double の trunc() を通さずに作る。NaN と範囲外の扱いは元と同じ。
--b    (W10-12 b) u32 の +、-、* から桁あふれの検査を外す。このソースでは全て区間から結果が型に収まると分かる所。
--c    (W10-12 c) res_bank の `par~` の出力を配列に集めてから別の輪で足すのをやめ、一つの輪の中で重みをかけて足す。足す順は同じ。
--copy (W10-09) cycle_osc の 1 サンプル処理で、Cycle（516 バイト）を写さずに状態の中を直に読み、周期の頭だけ直に書く。
--ev   (W10-07) tuned の変化の検査を毎サンプルからブロックの頭（____ctl）へ移す。ホストが「変わった」イベントを送る形の真似。
"""
import sys

args = [a for a in sys.argv[1:] if not a.startswith('--')]
flags = {a for a in sys.argv[1:] if a.startswith('--')}
src = open(args[0]).read()


def must_replace(text, old, new, what):
    if old not in text:
        sys.exit(f'the generated code has changed shape ({what}); update this script')
    return text.replace(old, new, 1)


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


if '--a' in flags:
    helper = '''
/* 実験: trunc_sat を double の trunc() を通さずに作る（NaN・範囲外の扱いは onsa_trunc_sat_u32_f32 と同じ） */
static inline uint32_t exp_trunc_sat_u32_f32(float x) {
  if (!(x > 0.0f)) return 0u;
  if (x >= 4294967296.0f) return UINT32_MAX;
  return (uint32_t)(int64_t)x;
}
'''
    src = must_replace(src, '#include "onsa__runtime.h"\n', '#include "onsa__runtime.h"\n' + helper, '--a')
    src = src.replace('onsa_trunc_sat_u32_f32(', 'exp_trunc_sat_u32_f32(')

if '--b' in flags:
    ops = {'onsa_add_u32(': '+', 'onsa_sub_u32(': '-', 'onsa_mul_u32(': '*'}
    changed = True
    while changed:
        changed = False
        for name, op in ops.items():
            pos = src.find(name)
            while pos != -1 and (src[pos - 1].isalnum() or src[pos - 1] == '_'):
                pos = src.find(name, pos + 1)
            if pos == -1:
                continue
            parts, end = split_call(src, pos)
            if len(parts) != 4:
                sys.exit(f'unexpected call shape at {pos}: {parts}')
            src = src[:pos] + f'((uint32_t)(({parts[0]}) {op} ({parts[1]})))' + src[end:]
            changed = True

if '--c' in flags:
    src = must_replace(src, '''ONSA_INLINE float repro__res_bank____tick(repro__res_bank__State* s, float x) {
  onsa_arr_f32_6 ys;
  for (uint32_t onsa__i = UINT32_C(0); onsa__i < UINT32_C(6); onsa__i++) {
    float ys__section_0 = repro__section____tick(&s->ys.a[onsa__i].section_0, x);
    ys.a[onsa__i] = ys__section_0;
  }
  float onsa__out = repro__weighted_sum(&ys, &s->gains);
  return onsa__out;
}
''', '''ONSA_INLINE float repro__res_bank____tick(repro__res_bank__State* s, float x) {
  float sum = 0.0f;
  for (uint32_t onsa__i = UINT32_C(0); onsa__i < UINT32_C(6); onsa__i++) {
    float y = repro__section____tick(&s->ys.a[onsa__i].section_0, x);
    sum = (float)(sum + (float)(y * s->gains.a[onsa__i]));
  }
  return sum;
}
''', '--c')

if '--copy' in flags:
    start = src.index('ONSA_INLINE float repro__cycle_osc____tick(repro__cycle_osc__State* s) {')
    end = src.index('\n}\n', start) + 3
    f = src[start:end]
    f = must_replace(f, '  repro__Cycle cyc = s->cyc;\n  repro__Cycle cyc_3 = cyc;\n',
                     '  const repro__Cycle* cyc_3 = &s->cyc;\n', '--copy read')
    f = f.replace('cyc_3.', 'cyc_3->')
    f = must_replace(f, '''  onsa_tup_repro__Cycle_f32 onsa__tuple;
  if (wrapped) {
    repro__make_cycle(&onsa__tuple.f0, onsa_fmin_f32(onsa_fmax_f32(s->shape, 0.0f), 1.0f), g_4);
    onsa__tuple.f1 = (float)(1.9f - g_4);
  } else {
    onsa__tuple = ((onsa_tup_repro__Cycle_f32){ .f0 = cyc_3, .f1 = g_4 });
  }
  repro__Cycle cyc_next = onsa__tuple.f0;
  float g_next = onsa__tuple.f1;
''', '''  float g_next = g_4;
  if (wrapped) {
    repro__make_cycle(&s->cyc, onsa_fmin_f32(onsa_fmax_f32(s->shape, 0.0f), 1.0f), g_4);
    g_next = (float)(1.9f - g_4);
  }
''', '--copy write')
    f = must_replace(f, '  s->cyc = cyc_next;\n', '', '--copy store')
    assert 'cyc_3.' not in f and 'cyc_next' not in f
    src = src[:start] + f + src[end:]

if '--ev' in flags:
    check = '''  std__core__Option__N10_repro__Tune onsa__event;
  repro__on_change____tick(&onsa__event, &s->t__on_change_0);
  if (onsa__event.tag == 1) {
    repro__tuned____ev_0(&(*s), &onsa__event.u.v_Some.f0);
  } else {
  }
'''
    src = must_replace(src, check, '', '--ev tick')
    ctl_tail = '''  repro__on_change____ctl(&s->t__on_change_0, &onsa__t);
'''
    src = must_replace(src, ctl_tail, ctl_tail + check, '--ev ctl')

open(args[1], 'w').write(src)
