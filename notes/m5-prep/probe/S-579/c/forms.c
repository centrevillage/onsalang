// S-579 probe (2026-12-15): the forms of the one-pole smoother in F32.
// gcc -std=c11 -O2 -ffp-contract=off -fno-fast-math forms.c -lm
// A: y = x + a * (p - x)      (the spec §17 `smooth`)
// B: y = p + g * (x - p)      (g = 1 - a)
// C: y = a * p + g * x        (two products, as `lin_up` and `vdelay`)
#include <math.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <xmmintrin.h>
#include <pmmintrin.h>

static float fa(float x, float p, float a, float g) { (void)g; return x + a * (p - x); }
static float fb(float x, float p, float a, float g) { (void)a; return p + g * (x - p); }
static float fc(float x, float p, float a, float g) { return a * p + g * x; }
typedef float (*form)(float, float, float, float);
static const form forms[3] = {fa, fb, fc};
static const char *names[3] = {"A x+a(p-x)", "B p+g(x-p)", "C a*p+g*x"};

static int32_t ord(float f) { int32_t i; memcpy(&i, &f, 4); return i < 0 ? INT32_MIN - i : i; }
static long ulps(float a, float b) { long d = (long)ord(a) - (long)ord(b); return d < 0 ? -d : d; }

int main(void) {
  float taus[] = {0.001f, 0.01f, 0.1f, 1.0f};
  float srs[] = {48000.0f, 96000.0f};
  printf("== 1. step to a constant x: the distance left after 200 time constants (ulps of x)\n");
  for (int s = 0; s < 2; s++)
    for (int t = 0; t < 4; t++) {
      float n = taus[t] * srs[s];
      float a = (float)exp(-1.0 / (double)n);
      float g = 1.0f - a;
      long steps = (long)(n * 200.0f);
      for (int f = 0; f < 3; f++) {
        float targets[] = {1.0f, 1000.0f, 0.3f};
        printf("tau %5.3f s @ %5.0f (a=%.9g) %-11s", taus[t], srs[s], a, names[f]);
        for (int k = 0; k < 3; k++) {
          float x = targets[k], p = 0.0f;
          for (long i = 0; i < steps; i++) p = forms[f](x, p, a, g);
          printf("  x=%-6g left %ld", x, ulps(p, x));
        }
        printf("\n");
      }
    }

  printf("\n== 2. decay to x = 0 from 1 (strict: no FTZ): the value after 200 time constants\n");
  for (int t = 0; t < 4; t++) {
    float n = taus[t] * 48000.0f;
    float a = (float)exp(-1.0 / (double)n);
    float g = 1.0f - a;
    long steps = (long)(n * 200.0f);
    for (int f = 0; f < 3; f++) {
      float p = 1.0f;
      for (long i = 0; i < steps; i++) p = forms[f](0.0f, p, a, g);
      printf("tau %5.3f s %-11s y = %g (%s)\n", taus[t], names[f], p,
             p == 0.0f ? "zero" : (fpclassify(p) == FP_SUBNORMAL ? "SUBNORMAL, stuck" : "normal"));
    }
  }
  printf("   the same with FTZ and DAZ on (strict-ftz):\n");
  unsigned csr = _mm_getcsr();
  _mm_setcsr(csr | 0x8040);
  for (int t = 0; t < 4; t++) {
    float n = taus[t] * 48000.0f;
    float a = (float)exp(-1.0 / (double)n);
    float g = 1.0f - a;
    long steps = (long)(n * 200.0f);
    for (int f = 0; f < 3; f++) {
      volatile float p = 1.0f;
      for (long i = 0; i < steps; i++) p = forms[f](0.0f, p, a, g);
      printf("tau %5.3f s %-11s y = %g\n", taus[t], names[f], (double)p);
    }
  }
  _mm_setcsr(csr);

  printf("\n== 3. the ends: a = 0 (no smoothing) and a = 1 (hold), and a difference that overflows\n");
  {
    float xs[] = {1.0f, 0.1f, 3.0e38f, -3.0e38f, 1.0e-3f};
    float ps[] = {1.0e8f, 0.7f, -3.0e38f, 3.0e38f, 12345.678f};
    for (int f = 0; f < 3; f++) {
      int pass0 = 1, hold1 = 1;
      for (int k = 0; k < 5; k++) {
        float y0 = forms[f](xs[k], ps[k], 0.0f, 1.0f);
        float y1 = forms[f](xs[k], ps[k], 1.0f, 0.0f);
        if (y0 != xs[k]) pass0 = 0;
        if (y1 != ps[k]) hold1 = 0;
      }
      float yo = forms[f](-3.0e38f, 3.0e38f, 0.5f, 0.5f);
      printf("%-11s a=0 gives x: %s   a=1 gives p: %s   x=-3e38 p=3e38 a=0.5: %g\n", names[f],
             pass0 ? "yes" : "NO", hold1 ? "yes" : "NO", yo);
    }
  }

  printf("\n== 4. a coefficient one ulp off (two libms): the widest gap of the outputs (ulps)\n");
  for (int s = 0; s < 2; s++)
    for (int t = 0; t < 4; t++) {
      float n = taus[t] * srs[s];
      float a = (float)exp(-1.0 / (double)n);
      float a2 = nextafterf(a, 2.0f);
      long steps = (long)(n * 20.0f);
      float p = 0.0f, q = 0.0f;
      long worst = 0; long at = 0;
      for (long i = 0; i < steps; i++) {
        float x = 1.0f;
        p = fa(x, p, a, 1.0f - a);
        q = fa(x, q, a2, 1.0f - a2);
        long d = ulps(p, q);
        if (d > worst) { worst = d; at = i; }
      }
      printf("tau %5.3f s @ %5.0f  form A, step 0->1: worst %ld ulps at sample %ld (of %ld)\n", taus[t], srs[s],
             worst, at, steps);
    }
  return 0;
}
