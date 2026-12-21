"""survey.onsa の生成 C を手で直した版を作る（R-636〜R-643 の効き目を測るため）。
   python3 -B -I tools/variants.py <survey_survey.c> <出力ディレクトリ>
出力ディレクトリの下に版ごとのディレクトリ（survey_survey.c と、元のヘッダへのリンク）を作る。
どの版も API と出力を変えない（bench が出力のビットの一致を確かめる）。置換が当たらなければ落ちる。
  inplace  R-636: ring の状態を写さず、その場で書く（tick の局所への写しと push の頭の (*out) = (*r) を外す）
  chunk    R-637: down の process の輪を 32 サンプルの区切りで分け、遅い段の呼び出しを内の輪の外に出す
  rdsub    R-638: vd の読みの位置の % を一度の比べと引き算にし、整数の検査を外す
  rdhoist  R-638: rdsub に加え、block の値の遅延の整数部と端数を block の段で 1 回作る
  nocheck  R-639: 整数の検査（溢れ・添字・NaN の変換）を全て外す
  fminmax  R-640: std の min・max を C の fminf・fmaxf にする（NaN の扱いが違うので、測りのためだけ）
  parsum   R-641: pargate の par~ の出力を配列に書かず、足しながら回す（足す順は同じ）
  share    R-642: pardup の 8 本で同じ係数 exp を 1 回だけ作り、写す
  nojmp    R-643: 公開の process の setjmp と浮動小数の環境の出入りを外す（初期化の旗の確かめは残す）
"""
import os, re, sys

src, outdir = sys.argv[1], sys.argv[2]
C = open(src).read()
INC = '#include "onsa__runtime.h"\n'


def sub1(t, old, new):
    n = t.count(old)
    if n != 1:
        sys.exit(f"variants.py: {n} matches for: {old[:70]!r}")
    return t.replace(old, new)


NOCHECK = """
/* variant: 整数の検査を外す */
#define onsa__add_u32(a, b, f, l) ((uint32_t)((uint32_t)(a) + (uint32_t)(b)))
#define onsa__sub_u32(a, b, f, l) ((uint32_t)((uint32_t)(a) - (uint32_t)(b)))
#define onsa__idx(i, n, f, l) (i)
#define onsa__rem_u32(a, b, f, l) ((uint32_t)(a) % (uint32_t)(b))
#define onsa__trunc_u32_f32(x, f, l) ((uint32_t)(x))
#define onsa__trunc_sat_u32_f32(x) ((uint32_t)(x))
"""


def nocheck(t):
    return sub1(t, INC, INC + NOCHECK)


def inplace(t):
    t = sub1(t, "  survey__Ring r__prev_0 = s->r__prev_0;\n  survey__push(&s->r__prev_0, &r__prev_0, x);",
             "  survey__push(&s->r__prev_0, &s->r__prev_0, x);")
    return sub1(t, "ONSA__INLINE void survey__push(survey__Ring* out, const survey__Ring* r, float x) {\n  (*out) = (*r);",
                "ONSA__INLINE void survey__push(survey__Ring* out, const survey__Ring* r, float x) {\n  if (out != r) { (*out) = (*r); }")


def chunk(t):
    old = """  for (uint32_t i = UINT32_C(0); i < len; i++) {
    if (((uint32_t)(s->_tick & UINT32_C(31))) == UINT32_C(0)) {
      survey__down____tick_32(&(*s));
    }
    float x = input.ptr[i];
    float v = survey__down____tick(&(*s), x);
    output.ptr[i] = v;
  }"""
    new = """  uint32_t i = UINT32_C(0);
  while (i < len) {
    if (((uint32_t)(s->_tick & UINT32_C(31))) == UINT32_C(0)) {
      survey__down____tick_32(&(*s));
    }
    uint32_t run = UINT32_C(32) - (s->_tick & UINT32_C(31));
    if (run > len - i) run = len - i;
    float a = s->a___hoist_0, y = s->y__prev_0;
    for (uint32_t j = 0; j < run; j++, i++) {
      float x = input.ptr[i];
      y = (float)(x + (float)(a * (float)(y - x)));
      output.ptr[i] = y;
    }
    s->y__prev_0 = y;
    s->_tick = onsa__wadd_u32(s->_tick, run);
  }"""
    return sub1(t, old, new)


REM2 = """
/* variant: 2b 未満と分かっている被除数の % を比べと引き算に（vdelay の読みでだけ成り立つ） */
#undef onsa__rem_u32
#define onsa__rem_u32(a, b, f, l) onsa__rem2((a), (b))
static inline uint32_t onsa__rem2(uint32_t a, uint32_t b) { return a >= b ? a - b : a; }
"""


def rdsub(t):
    # vd の tick の中の剰余だけを替える（他の flow の % は変えない）
    # the definition (its line ends with `{`), not the forward declaration
    m = re.search(r"ONSA__INLINE float survey__vd____tick\([^;{]*\) \{\n.*?\n}\n", t, re.S)
    if m is None or m.group(0).count("onsa__rem_u32(") != 2:
        sys.exit("variants.py: rdsub: the two remainders of survey__vd____tick not found")
    body = m.group(0).replace("onsa__rem_u32(", "onsa__rem2_vd(")
    t = t[:m.start()] + body + t[m.end():]
    return sub1(t, INC, INC + NOCHECK + "static inline uint32_t onsa__rem2_vd(uint32_t a, uint32_t b, const char* f, uint32_t l) "
                "{ (void)f; (void)l; return a >= b ? a - b : a; }\n")


def rdhoist(t):
    t = rdsub(t)
    t = sub1(t, "ONSA__INLINE void survey__vd____ctl(survey__vd__State* s, const survey__vd__Params* p) {\n  (void)s;\n  s->d = p->d;\n}",
             "static uint32_t vd_k; static float vd_f;\n"
             "ONSA__INLINE void survey__vd____ctl(survey__vd__State* s, const survey__vd__Params* p) {\n  (void)s;\n  s->d = p->d;\n"
             "  float dc = p->d >= 0x1p+0f ? (p->d <= 0x1.77p+15f ? p->d : 0x1.77p+15f) : 0x1p+0f;\n"
             "  vd_k = (uint32_t)dc; vd_f = dc - (float)vd_k;\n}")
    m = re.search(r"  float g_out__vdelay_0__d = s->d;\n.*?  float g_out__vdelay_0__f = \(float\)\(g_out__vdelay_0__dc - \(\(float\)g_out__vdelay_0__k\)\);\n", t, re.S)
    return t[:m.start()] + "  uint32_t g_out__vdelay_0__k = vd_k;\n  float g_out__vdelay_0__f = vd_f;\n" + t[m.end():]


def fminmax(t):
    return sub1(t, INC, INC + "#define onsa__fmax_f32(a, b) fmaxf(a, b)\n#define onsa__fmin_f32(a, b) fminf(a, b)\n")


def parsum(t):
    old = """  onsa__arr_f32_8 vs;
  for (uint32_t g__i = UINT32_C(0); g__i < UINT32_C(8); g__i++) {
    float vs__gated_0 = survey__gated____at_xixi____tick(&s->vs.a[g__i].gated_0, g);
    vs.a[g__i] = vs__gated_0;
  }
  float g__out = std__math__sum__F32__8(&vs);"""
    new = """  float g__out = 0.0f;
  for (uint32_t g__i = UINT32_C(0); g__i < UINT32_C(8); g__i++) {
    float vs__gated_0 = survey__gated____at_xixi____tick(&s->vs.a[g__i].gated_0, g);
    g__out = g__i == 0 ? vs__gated_0 : (float)(g__out + vs__gated_0);
  }"""
    return sub1(t, old, new)


def share(t):
    old = """  for (uint32_t i = UINT32_C(0); i < UINT32_C(8); i++) {
    survey__lp____at_xxi__Params g__t = ((survey__lp____at_xxi__Params){ .fc = p->fc });
    survey__lp____at_xxi____ctl(&s->ys.a[i].lp_0, &g__t);
  }"""
    new = """  survey__lp____at_xxi__Params g__t = ((survey__lp____at_xxi__Params){ .fc = p->fc });
  survey__lp____at_xxi____ctl(&s->ys.a[0].lp_0, &g__t);
  for (uint32_t i = UINT32_C(1); i < UINT32_C(8); i++) {
    s->ys.a[i].lp_0.a = s->ys.a[0].lp_0.a;
  }"""
    return sub1(t, old, new)


def nojmp(t):
    # 全ての公開の process から setjmp と浮動小数の環境の出入りを外す（init は今のまま）
    out, n = [], 0
    for m in re.finditer(r"^int survey_\w+_process\(.*?\n}\n", t, re.S | re.M):
        body = m.group(0)
        g = re.search(r"\n  (survey__\w+__process__guarded\(.*?\);)\n", body).group(1)
        head = body[:body.index("  onsa__fpenv onsa__fp;")]
        body2 = head + "  " + g + "\n  ONSA__FENCE(s);\n  return 0;\n}\n"
        out.append((m.start(), m.end(), body2)); n += 1
    if n != 8:
        sys.exit(f"variants.py: nojmp matched {n} process functions, expected 8")
    for a, b, body2 in reversed(out):
        t = t[:a] + body2 + t[b:]
    return t


V = {"inplace": inplace, "chunk": chunk, "rdsub": rdsub, "rdhoist": rdhoist, "nocheck": nocheck,
     "fminmax": fminmax, "parsum": parsum, "share": share, "nojmp": nojmp}
gen = os.path.dirname(os.path.abspath(src))
for name, f in V.items():
    d = os.path.join(outdir, name)
    os.makedirs(d, exist_ok=True)
    open(os.path.join(d, "survey_survey.c"), "w").write(f(C))
    for h in ("survey_survey.h", "onsa.h", "onsa__runtime.h"):
        dst = os.path.join(d, h)
        if not os.path.lexists(dst):
            os.symlink(os.path.join(gen, h), dst)
print("variants in", outdir)