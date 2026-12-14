/* For normal arguments whose strict result is normal (not subnormal), does glibc's libm give the
   same bits with the x86 FTZ+DAZ bits set? Random bit patterns, a fixed seed. */
#include <math.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <xmmintrin.h>
#include <pmmintrin.h>

static uint64_t s = 0x9e3779b97f4a7c15ull;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static double d_of(uint64_t b) { double d; memcpy(&d, &b, 8); return d; }
static float f_of(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }
static int ok_d(double x) { return isnormal(x) || x == 0.0; }
static void on(int v) { _MM_SET_FLUSH_ZERO_MODE(v ? _MM_FLUSH_ZERO_ON : _MM_FLUSH_ZERO_OFF); _MM_SET_DENORMALS_ZERO_MODE(v ? _MM_DENORMALS_ZERO_ON : _MM_DENORMALS_ZERO_OFF); }

typedef double (*F1)(double); typedef float (*G1)(float);
int main(void) {
  const char *nd[] = {"exp","exp2","log","log2","sin","cos","tan","tanh","pow"};
  F1 fd[] = {exp, exp2, log, log2, sin, cos, tan, tanh, 0};
  G1 gf[] = {expf, exp2f, logf, log2f, sinf, cosf, tanf, tanhf, 0};
  const int N = 1000000;
  for (int k = 0; k < 9; k++) {
    long n = 0, diff = 0, nf = 0, difff = 0;
    for (int i = 0; i < N; i++) {
      double x = d_of(rnd()), y = d_of(rnd());
      float xf = f_of((uint32_t)rnd()), yf = f_of((uint32_t)rnd());
      if (k == 8) { y = (double)((int64_t)(rnd() % 64) - 32) / 4.0; yf = (float)y; x = fabs(x); xf = fabsf(xf); }
      if (isnormal(x) && (k != 8 || isnormal(y) || y == 0.0)) {
        double a = k == 8 ? pow(x, y) : fd[k](x);
        if (ok_d(a) && !isnan(a)) {
          on(1); volatile double b = k == 8 ? pow(x, y) : fd[k](x); on(0);
          n++; if (memcmp(&a, (const void*)&b, 8)) diff++;
        }
      }
      if (isnormal(xf)) {
        float a = k == 8 ? powf(xf, yf) : gf[k](xf);
        if ((isnormal(a) || a == 0.0f) && !isnan(a)) {
          on(1); volatile float b = k == 8 ? powf(xf, yf) : gf[k](xf); on(0);
          nf++; if (memcmp(&a, (const void*)&b, 4)) difff++;
        }
      }
    }
    printf("%-5s double %ld of %ld differ   float %ld of %ld differ\n", nd[k], diff, n, difff, nf);
  }
  return 0;
}
