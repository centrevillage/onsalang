"""生成 C を手で直した版を作る。usage: variant.py <生成 C の写しのディレクトリ> <版>
gen: そのまま。noflag: ホストの例外のフラグを戻さない（制御の値は戻す）。nojmp: setjmp を外す。bare: setjmp と浮動小数の環境の出入りを外す。
each: eq と synth と shaper の param の段を、読むつまみが変わった部分だけ計算し直す（前の値は静的な変数。インスタンス一つの測りだけに使える）。
置換が当たらなければ落ちる。"""
import sys
top, v = sys.argv[1:]
path = top + "/onsa__runtime.h"
s = open(path).read()
def sub(old, new, count=1):
    global s
    assert s.count(old) == count, (old, s.count(old))
    s = s.replace(old, new)
if v == "noflag":
    sub("  ONSA__FP_READ(FPSR, x);\n  if (x != s->fpsr) ONSA__FP_WRITE(FPSR, s->fpsr);\n", "")
    sub("  if (_mm_getcsr() != *s) _mm_setcsr(*s);\n", "  uint32_t x = _mm_getcsr();\n  if ((x ^ *s) & ~0x3fu) _mm_setcsr((*s & ~0x3fu) | (x & 0x3fu));\n")
if v in ("nojmp", "bare"):
    sub("#define ONSA__SETJMP _setjmp\n", "#define ONSA__SETJMP(b) ((void)(b), 0)\n")
    sub("#define ONSA__SETJMP setjmp\n", "#define ONSA__SETJMP(b) ((void)(b), 0)\n")
    sub("  if (onsa__jmp_keyed) pthread_setspecific(onsa__jmp_key, p);\n", "  (void)p;\n")
    sub("ONSA__INLINE void onsa__jmp_set(jmp_buf* p) { onsa__current_jmp = p; }\n", "ONSA__INLINE void onsa__jmp_set(jmp_buf* p) { (void)p; }\n")
    s = s.replace("return onsa__jmp_keyed ? (jmp_buf*)pthread_getspecific(onsa__jmp_key) : NULL;", "return NULL;")
if v == "bare":
    sub("  onsa__fp_save(&s->v);\n", "  (void)s;\n")
    sub("  onsa__fp_restore(&s->v);\n", "  (void)s;\n")
open(path, "w").write(s)
if v == "each":  # S-1467 (3): each pure part of the control stage is done again only when one of the knobs it reads changed
    path = top + "/hb_hb.c"
    s = open(path).read()
    for i in range(1, 5):
        c = "c%d" % (i - 1)
        sub("  fx__Biquad %s;\n  fx__peaking(&%s, p->f%d, p->g%d, p->q%d, s->sr);\n" % (c, c, i, i, i), (
            "  static float k@[4]; static fx__Biquad m@; static bool d@;\n"
            "  if (!d@ || k@[0] != p->f@ || k@[1] != p->g@ || k@[2] != p->q@ || k@[3] != s->sr) {\n"
            "    d@ = true; k@[0] = p->f@; k@[1] = p->g@; k@[2] = p->q@; k@[3] = s->sr;\n"
            "    fx__peaking(&m@, p->f@, p->g@, p->q@, s->sr);\n  }\n").replace("@", str(i)) + "  fx__Biquad %s = m%d;\n" % (c, i))
    n = 0
    a = s.index("ONSA__INLINE void fx__synth____ctl(fx__synth__State* s, const fx__synth__Params* p) {\n")
    b = s.index("\n}\n", a)
    body = s[a:b]
    for e, k in (("tanf((float)((float)(std__core__num__F32__PI * p->cutoff) / s->sr))", "cutoff"), ("fx__rate(p->attack, s->sr)", "attack"),
                 ("fx__rate(p->decay, s->sr)", "decay"), ("fx__rate(p->release, s->sr)", "release"),
                 ("exp2f((float)(p->detune / 0x1.2cp+10f))", "detune"), ("std__dsp__db_to_amp(p->level)", "level")):
        assert body.count(e) == 1, e
        at = body.rindex("\n", 0, body.index(e)) + 1
        body = body.replace(e, "r%d" % n)
        body = body[:at] + ("  static float n@[2], r@; static bool e@;\n"
            "  if (!e@ || n@[0] != p->KNOB || n@[1] != s->sr) { e@ = true; n@[0] = p->KNOB; n@[1] = s->sr; r@ = EXPR; }\n"
            ).replace("@", str(n)).replace("KNOB", k).replace("EXPR", e) + body[at:]
        n += 1
    s = s[:a] + body + s[b:]
    sub("  fx__curve(&s->t, p->drive);\n", "  if (!h0 || w0 != p->drive) { h0 = true; w0 = p->drive; fx__curve(&s->t, p->drive); }\n")
    # 表は状態にあり、_init で消える。印も一緒に消す
    sub("ONSA__INLINE void fx__shaper__init(fx__shaper__State* out, float sample_rate) {\n",
        "ONSA__INLINE void fx__shaper__init(fx__shaper__State* out, float sample_rate) {\n  h0 = false;\n")
    sub("ONSA__INLINE void fx__shaper____ctl(fx__shaper__State* s, const fx__shaper__Params* p);\n",
        "static float w0; static bool h0;\nONSA__INLINE void fx__shaper____ctl(fx__shaper__State* s, const fx__shaper__Params* p);\n")
    open(path, "w").write(s)
