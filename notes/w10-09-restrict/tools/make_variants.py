"""Make hand variants of the generated onsa_sing.c for the restrict probe.

A  : as generated
B  : restrict on the sret out of internal rt fns (lf_params, reflections, tract_step, Tract__default)
B2 : B + restrict on the borrowed (const) aggregate args of tract_step and lf_wave
C  : the three copies of the tract removed by hand (zero init, build into out, state field by address)
D  : C + restrict as B
D2 : C + restrict as B2
Each file also gets bench_tract(s, g): the tract part of sing__kl____tick, copied line for line.
The definition of tract_step is marked TRACT_ATTR so the bench can force it out of line.
"""
import sys, pathlib, re
src = pathlib.Path(sys.argv[1]).read_text()
outdir = pathlib.Path(sys.argv[2]); outdir.mkdir(parents=True, exist_ok=True)

def sub1(s, old, new):
    n = s.count(old)
    assert n >= 1, old
    return s.replace(old, new)

OUTS = [("void sing__lf_params(sing__Lf* out", "void sing__lf_params(sing__Lf* ONSA_RESTRICT out"),
        ("void sing__reflections(onsa_arr_f32_44* out", "void sing__reflections(onsa_arr_f32_44* ONSA_RESTRICT out"),
        ("void sing__tract_step(sing__Tract* out", "void sing__tract_step(sing__Tract* ONSA_RESTRICT out"),
        ("void sing__Tract__default(sing__Tract* out", "void sing__Tract__default(sing__Tract* ONSA_RESTRICT out")]
INS = [("const sing__Tract* s, const onsa_arr_f32_44* k", "const sing__Tract* ONSA_RESTRICT s, const onsa_arr_f32_44* ONSA_RESTRICT k"),
       ("float sing__lf_wave(const sing__Lf* p", "float sing__lf_wave(const sing__Lf* ONSA_RESTRICT p")]

OLD_STEP = src[src.index("ONSA_INLINE void sing__tract_step(sing__Tract* out, const sing__Tract* s, const onsa_arr_f32_44* k, float g) {"):]
OLD_STEP = OLD_STEP[:OLD_STEP.index("\n}\n") + 3]
NEW_STEP = '''ONSA_INLINE void sing__tract_step(sing__Tract* out, const sing__Tract* s, const onsa_arr_f32_44* k, float g) {
  /* hand: r and l are built in out (no zero fill, no local arrays, no copy at the end) */
  out->r.a[UINT32_C(0)] = (float)((float)((float)(s->l.a[UINT32_C(0)] * 0.75f) + g) * 0.999f);
  uint32_t onsa_t1 = sing__N;
  for (uint32_t i = UINT32_C(1); i < onsa_t1; i++) {
    float w = (float)((*k).a[i] * (float)(s->r.a[onsa_sub_u32(i, UINT32_C(1), "sing.onsa", 129)] + s->l.a[i]));
    out->r.a[i] = (float)((float)(s->r.a[onsa_sub_u32(i, UINT32_C(1), "sing.onsa", 130)] - w) * 0.999f);
    out->l.a[onsa_sub_u32(i, UINT32_C(1), "sing.onsa", 131)] = (float)((float)(s->l.a[i] + w) * 0.999f);
  }
  float* onsa__r = &out->l.a[onsa_sub_u32(sing__N, UINT32_C(1), "sing.onsa", 133)];
  (void)onsa__r;
  (*onsa__r) = (float)((float)(s->r.a[onsa_sub_u32(sing__N, UINT32_C(1), "sing.onsa", 133)] * -0.85f) * 0.999f);
}
'''
OLD_TICK = '''  sing__Tract s1__prev_0 = s->s1__prev_0;
  sing__Tract s1;
  sing__tract_step(&s1, &s1__prev_0, &s->k, g_9);
  sing__Tract s2;
  sing__tract_step(&s2, &s1, &s->k, g_9);
  float onsa__t = s1.r.a[onsa_sub_u32(sing__N, UINT32_C(1), "sing.onsa", 163)];
  float onsa__out = (float)((float)((float)(onsa__t + s2.r.a[onsa_sub_u32(sing__N, UINT32_C(1), "sing.onsa", 163)]) * 0.5f) * s->gain);
  s->s1__prev_0 = s2;
'''
NEW_TICK = '''  /* hand: the old state is passed by address; s2 is built straight into the state field */
  sing__Tract s1;
  sing__tract_step(&s1, &s->s1__prev_0, &s->k, g_9);
  sing__tract_step(&s->s1__prev_0, &s1, &s->k, g_9);
  float onsa__t = s1.r.a[onsa_sub_u32(sing__N, UINT32_C(1), "sing.onsa", 163)];
  float onsa__out = (float)((float)((float)(onsa__t + s->s1__prev_0.r.a[onsa_sub_u32(sing__N, UINT32_C(1), "sing.onsa", 163)]) * 0.5f) * s->gain);
'''
assert OLD_TICK in src

def bench_fn(tick):
    return ("\n/* probe: the tract part of sing__kl____tick, line for line */\n"
            "static __attribute__((noinline)) float bench_tract(sing__kl__State* s, float g_9) {\n" + tick + "  return onsa__out;\n}\n")

HDR = ("/* restrict probe variant %s — hand-edited from the C that onsa build made; NOT the compiler's output. */\n"
       "#ifndef ONSA_RESTRICT\n#define ONSA_RESTRICT restrict\n#endif\n"
       "#ifndef TRACT_ATTR\n#define TRACT_ATTR ONSA_INLINE\n#endif\n")

def make(name, copies, outs, ins):
    s = src
    tick = OLD_TICK
    if copies:
        s = s.replace(OLD_STEP, NEW_STEP)
        s = s.replace(OLD_TICK, NEW_TICK)
        tick = NEW_TICK
    # mark the definition (not the prototype) of tract_step
    i = s.index("ONSA_INLINE void sing__tract_step(", s.index("ONSA_INLINE void sing__tract_step(") + 10)
    s = s[:i] + "TRACT_ATTR" + s[i+len("ONSA_INLINE"):]
    if outs:
        for o, n in OUTS: s = sub1(s, o, n)
    if ins:
        for o, n in INS: s = sub1(s, o, n)
    s = HDR % name + s + bench_fn(tick)
    (outdir / f"sing_{name}.c").write_text(s)

make("A", False, False, False)
make("B", False, True, False)
make("B2", False, True, True)
make("C", True, False, False)
make("D", True, True, False)
make("D2", True, True, True)
