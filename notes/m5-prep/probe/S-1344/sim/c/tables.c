/* S-1344 probe: each function through the C backend's binding (host libm, `fl_`) and through
 * the port compiled to C (`fs_`, the interpreter's bits), on the correctly rounded tables of
 * tests/precision (D-12) and on the special values of C99 Annex F (precision.rs SPECIAL). */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include "s_s.h"

static int64_t ord64(uint64_t b, int wide) {
  uint64_t sign = wide ? 1ull << 63 : 1ull << 31;
  int64_t m = (int64_t)(b & ~sign);
  return (b & sign) ? -m : m;
}
static int isnan_b(uint64_t b, int wide) {
  return wide ? ((b & ~(1ull << 63)) > 0x7ff0000000000000ull) : ((b & 0x7fffffffu) > 0x7f800000u);
}
static uint64_t dB(uint64_t a, uint64_t b, int wide) {
  if (isnan_b(a, wide) || isnan_b(b, wide)) return (isnan_b(a, wide) && isnan_b(b, wide)) ? 0 : UINT64_MAX;
  int64_t d = ord64(a, wide) - ord64(b, wide);
  return (uint64_t)(d < 0 ? -d : d);
}
static uint64_t dA(uint64_t a, uint64_t b, int wide) {
  if (isnan_b(a, wide) || isnan_b(b, wide)) return (isnan_b(a, wide) && isnan_b(b, wide)) ? 0 : UINT64_MAX;
  (void)wide;
  return a > b ? a - b : b - a;
}
static uint64_t f2b(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static uint64_t d2b(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static float b2f(uint64_t b) { uint32_t u = (uint32_t)b; float x; memcpy(&x, &u, 4); return x; }
static double b2d(uint64_t b) { double x; memcpy(&x, &b, 8); return x; }

typedef struct { const char* t; float (*l32)(float); float (*s32)(float); double (*l64)(double); double (*s64)(double);
                 float (*l32b)(float, float); float (*s32b)(float, float); double (*l64b)(double, double); double (*s64b)(double, double); } Fn;
static const Fn FNS[] = {
  {"exp", s_fl_expf, s_fs_expf, s_fl_exp, s_fs_exp, 0, 0, 0, 0},
  {"exp2", s_fl_exp2f, s_fs_exp2f, s_fl_exp2, s_fs_exp2, 0, 0, 0, 0},
  {"log", s_fl_logf, s_fs_logf, s_fl_log, s_fs_log, 0, 0, 0, 0},
  {"log2", s_fl_log2f, s_fs_log2f, s_fl_log2, s_fs_log2, 0, 0, 0, 0},
  {"sin", s_fl_sinf, s_fs_sinf, s_fl_sin, s_fs_sin, 0, 0, 0, 0},
  {"cos", s_fl_cosf, s_fs_cosf, s_fl_cos, s_fs_cos, 0, 0, 0, 0},
  {"tan", s_fl_tanf, s_fs_tanf, s_fl_tan, s_fs_tan, 0, 0, 0, 0},
  {"tanh", s_fl_tanhf, s_fs_tanhf, s_fl_tanh, s_fs_tanh, 0, 0, 0, 0},
  {"pow", 0, 0, 0, 0, s_fl_powf, s_fs_powf, s_fl_pow, s_fs_pow},
};

static uint64_t call(const Fn* f, int wide, int soft, const uint64_t* a) {
  if (f->l32) {
    if (!wide) return f2b((soft ? f->s32 : f->l32)(b2f(a[0])));
    return d2b((soft ? f->s64 : f->l64)(b2d(a[0])));
  }
  if (!wide) return f2b((soft ? f->s32b : f->l32b)(b2f(a[0]), b2f(a[1])));
  return d2b((soft ? f->s64b : f->l64b)(b2d(a[0]), b2d(a[1])));
}

static void table(const char* dir, const Fn* f, int wide) {
  char path[512];
  snprintf(path, sizeof path, "%s/%s.%s.bin", dir, f->t, wide ? "f64" : "f32");
  FILE* fp = fopen(path, "rb");
  if (!fp) { perror(path); exit(1); }
  unsigned char h[24];
  if (fread(h, 1, 24, fp) != 24 || memcmp(h, "ONSAPREC", 8)) { fprintf(stderr, "%s: not a table\n", path); exit(1); }
  uint32_t width, arity, count;
  memcpy(&width, h + 12, 4); memcpy(&arity, h + 16, 4); memcpy(&count, h + 20, 4);
  int size = width / 8;
  uint64_t worst_l = 0, worst_s = 0, worst_x = 0, worst_xA = 0;
  long over_l = 0, over_s = 0, differ = 0, differB3 = 0;
  for (uint32_t r = 0; r < count; r++) {
    uint64_t w[3] = {0, 0, 0};
    for (uint32_t i = 0; i <= arity; i++) {
      unsigned char b[8] = {0};
      if (fread(b, 1, size, fp) != (size_t)size) { fprintf(stderr, "%s: short\n", path); exit(1); }
      memcpy(&w[i], b, size);
    }
    uint64_t want = w[arity];
    uint64_t gl = call(f, wide, 0, w), gs = call(f, wide, 1, w);
    uint64_t bl = dB(want, gl, wide), bs = dB(want, gs, wide), bx = dB(gl, gs, wide), ax = dA(gl, gs, wide);
    if (bl > worst_l) worst_l = bl;
    if (bs > worst_s) worst_s = bs;
    if (bl > 2) over_l++;
    if (bs > 2) over_s++;
    if (gl != gs) differ++;
    if (bx > 2) differB3++;
    if (bx > worst_x) worst_x = bx;
    if (ax > worst_xA) worst_xA = ax;
  }
  fclose(fp);
  printf("%-5s %s  points=%u | host libm: worst %llu steps from CR, %ld over 2 | port: worst %llu, %ld over 2 | libm vs port: %ld differ, worst B %llu (A %llu), %ld over 2\n",
         f->t, wide ? "F64" : "F32", count, (unsigned long long)worst_l, over_l, (unsigned long long)worst_s, over_s,
         differ, (unsigned long long)worst_x, (unsigned long long)worst_xA, differB3);
}

/* precision.rs SPECIAL (C99 Annex F, S-1343): table, a, b, want (NaN: any NaN) */
#define I INFINITY
#define N NAN
static const struct { const char* t; double a, b, want; } SP[] = {
  {"exp", 0.0, 0, 1.0}, {"exp", -0.0, 0, 1.0}, {"exp", I, 0, I}, {"exp", -I, 0, 0.0}, {"exp", N, 0, N}, {"exp", 1000.0, 0, I}, {"exp", -1000.0, 0, 0.0},
  {"exp2", 0.0, 0, 1.0}, {"exp2", -0.0, 0, 1.0}, {"exp2", I, 0, I}, {"exp2", -I, 0, 0.0}, {"exp2", N, 0, N}, {"exp2", 2000.0, 0, I}, {"exp2", -2000.0, 0, 0.0},
  {"log", 0.0, 0, -I}, {"log", -0.0, 0, -I}, {"log", 1.0, 0, 0.0}, {"log", -1.0, 0, N}, {"log", -I, 0, N}, {"log", I, 0, I}, {"log", N, 0, N},
  {"log2", 0.0, 0, -I}, {"log2", -0.0, 0, -I}, {"log2", 1.0, 0, 0.0}, {"log2", -1.0, 0, N}, {"log2", -I, 0, N}, {"log2", I, 0, I}, {"log2", N, 0, N},
  {"sin", 0.0, 0, 0.0}, {"sin", -0.0, 0, -0.0}, {"sin", I, 0, N}, {"sin", -I, 0, N}, {"sin", N, 0, N},
  {"cos", 0.0, 0, 1.0}, {"cos", -0.0, 0, 1.0}, {"cos", I, 0, N}, {"cos", -I, 0, N}, {"cos", N, 0, N},
  {"tan", 0.0, 0, 0.0}, {"tan", -0.0, 0, -0.0}, {"tan", I, 0, N}, {"tan", -I, 0, N}, {"tan", N, 0, N},
  {"tanh", 0.0, 0, 0.0}, {"tanh", -0.0, 0, -0.0}, {"tanh", I, 0, 1.0}, {"tanh", -I, 0, -1.0}, {"tanh", N, 0, N},
  {"pow", 0.0, -3.0, I}, {"pow", -0.0, -3.0, -I}, {"pow", 0.0, -2.0, I}, {"pow", -0.0, -2.0, I}, {"pow", -0.0, -0.5, I},
  {"pow", 0.0, -I, I}, {"pow", -0.0, -I, I}, {"pow", 0.0, 3.0, 0.0}, {"pow", -0.0, 3.0, -0.0}, {"pow", -0.0, 2.0, 0.0},
  {"pow", -0.0, 0.5, 0.0}, {"pow", 0.0, I, 0.0},
  {"pow", -1.0, I, 1.0}, {"pow", -1.0, -I, 1.0}, {"pow", 1.0, N, 1.0}, {"pow", 1.0, -I, 1.0}, {"pow", 1.0, 3.5, 1.0},
  {"pow", N, 0.0, 1.0}, {"pow", N, -0.0, 1.0}, {"pow", I, 0.0, 1.0}, {"pow", -2.0, 0.0, 1.0},
  {"pow", -2.0, 3.0, -8.0}, {"pow", -2.0, 2.0, 4.0}, {"pow", -8.0, 0.5, N}, {"pow", -2.0, 1.5, N},
  {"pow", 0.5, -I, I}, {"pow", -0.5, -I, I}, {"pow", 2.0, -I, 0.0}, {"pow", -2.0, -I, 0.0}, {"pow", 0.5, I, 0.0}, {"pow", 2.0, I, I}, {"pow", -2.0, I, I},
  {"pow", -I, -3.0, -0.0}, {"pow", -I, -2.0, 0.0}, {"pow", -I, -0.5, 0.0}, {"pow", -I, 3.0, -I}, {"pow", -I, 2.0, I}, {"pow", -I, 0.5, I},
  {"pow", I, -1.0, 0.0}, {"pow", I, -I, 0.0}, {"pow", I, 0.5, I}, {"pow", I, I, I},
  {"pow", N, 1.0, N}, {"pow", 2.0, N, N},
};

static void special(void) {
  int total = 0, bad_l = 0, bad_s = 0, bit_differ = 0;
  for (size_t i = 0; i < sizeof SP / sizeof SP[0]; i++) {
    const Fn* f = 0;
    for (size_t j = 0; j < sizeof FNS / sizeof FNS[0]; j++) if (!strcmp(FNS[j].t, SP[i].t)) f = &FNS[j];
    for (int wide = 0; wide <= 1; wide++) {
      uint64_t a[2] = {wide ? d2b(SP[i].a) : f2b((float)SP[i].a), wide ? d2b(SP[i].b) : f2b((float)SP[i].b)};
      uint64_t want = wide ? d2b(SP[i].want) : f2b((float)SP[i].want);
      uint64_t gl = call(f, wide, 0, a), gs = call(f, wide, 1, a);
      int nanw = isnan(SP[i].want);
      int okl = nanw ? isnan_b(gl, wide) : gl == want, oks = nanw ? isnan_b(gs, wide) : gs == want;
      int same = (isnan_b(gl, wide) && isnan_b(gs, wide)) || gl == gs;
      total++;
      if (!okl) { bad_l++; printf("  host libm %s%s(%g, %g) = %llx, want %g\n", SP[i].t, wide ? "" : "f", SP[i].a, SP[i].b, (unsigned long long)gl, SP[i].want); }
      if (!oks) { bad_s++; printf("  port %s%s(%g, %g) = %llx, want %g\n", SP[i].t, wide ? "" : "f", SP[i].a, SP[i].b, (unsigned long long)gs, SP[i].want); }
      if (!same) bit_differ++;
    }
  }
  printf("Annex F (precision.rs SPECIAL, F32 and F64): %d values; host libm off %d, port off %d; libm and port differ in the bits (NaN = NaN) %d\n",
         total, bad_l, bad_s, bit_differ);
}

int main(int argc, char** argv) {
  const char* dir = argc > 1 ? argv[1] : "/home/user/onsalang/tests/precision";
  for (size_t j = 0; j < sizeof FNS / sizeof FNS[0]; j++) { table(dir, &FNS[j], 0); table(dir, &FNS[j], 1); }
  special();
  return 0;
}
