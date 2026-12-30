/* S-1608 の式を、今の onsa__snap（runtime/c/plugin/onsa__plugin.h）と同じ字で写した道に通して崩す。
   gcc -std=c11 -Wall -Wextra -pedantic -O2 formula.c -lm */
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef enum { F32, F64, INT } kind;
typedef struct { kind k; double min, max, def, step; bool log; double base, inc, scale, last; } param;

/* onsa__snap と同じ */
static double snap(const param* p, double x) {
  x = x >= p->min ? (x <= p->max ? x : p->max) : p->min;
  if (p->inc != 0) {
    const double scaled = x * p->scale, width = scaled - p->base;
    const double q = isfinite(width) ? width / p->inc : scaled / p->inc - p->base / p->inc;
    const double lower = floor(q);
    const double k = fmin(p->last, lower + (q - lower >= 0.5));
    if (isfinite(k)) x = fma(k, p->inc, p->base) / p->scale;
    x = fmin(p->max, fmax(p->min, x));
  }
  return p->k == F32 ? (float)x : x;
}
/* S-1608 の式 */
static double to01(const param* p, double x) {
  if (p->min == p->max) return 0;
  if (p->log) return (log2(x) - log2(p->min)) / (log2(p->max) - log2(p->min));
  return (x - p->min) / (p->max - p->min);
}
static double from01(const param* p, double t) {
  double x = p->log ? exp2(log2(p->min) + t * (log2(p->max) - log2(p->min))) : p->min + t * (p->max - p->min);
  return snap(p, x);
}
static param cont(kind k, double a, double b, bool lg) { return (param){ k, a, b, a, 0, lg, a, 0, 1, 0 }; }
static param grid(kind k, double a, double b, double s) { return (param){ k, a, b, a, s, false, a, s, 1, floor((b - a) / s) }; }

static void indivisible(void) {
  puts("[1] 段で割り切れない範囲。ホストは段 k を k / stepCount で送る（VST3 の文書の式）");
  double t[][3] = { {0,10,3}, {0,127,10}, {1,8,2}, {0,109,10}, {20,20000,100}, {0,99,10} };
  for (size_t i = 0; i < sizeof t / sizeof *t; i++) {
    param p = grid(INT, t[i][0], t[i][1], t[i][2]);
    int n = (int)p.last, bad = 0, dup = 0, first = -1; double prev = NAN;
    for (int k = 0; k <= n; k++) {
      double want = p.base + k * p.inc, got = from01(&p, (double)k / n);
      if (got != want) { bad++; if (first < 0) first = k; }
      if (got == prev) dup++;
      prev = got;
    }
    printf("  min=%g max=%g step=%g stepCount=%d: 違う段 %d", t[i][0], t[i][1], t[i][2], n, bad);
    if (bad) printf("（初めは段 %d: 期待 %g、得た値 %g）、届かない段 %d", first, p.base + first * p.inc, from01(&p, (double)first / n), dup);
    printf("、一番上の値の t=%.17g\n", to01(&p, p.base + p.last * p.inc));
  }
}
static void divisible(void) {
  puts("[2] 割り切れる段 k/n: 今の道 / 文書の式、倍精度と F32 に丸めた t");
  int64_t ns[] = { 1, 2, 3, 7, 10, 100, 127, 1023, 4095, 16383, 65535, 999999, 1000000, 4000000, 8000000, 8388608, 12000000, 16777215, 16777216 };
  for (size_t i = 0; i < sizeof ns / sizeof *ns; i++) {
    int64_t n = ns[i], a = 0, b = 0, c = 0, d = 0; param p = grid(INT, 0, (double)n, 1);
    for (int64_t k = 0; k <= n; k++) {
      double t = (double)k / (double)n; float f = (float)t;
      a += from01(&p, t) != k; b += from01(&p, f) != k;
      c += fmin(n, floor(t * (n + 1))) != k; d += fmin(n, floor((double)f * (n + 1))) != k;
    }
    printf("  n=%-9lld 今の道 F64:%lld F32:%lld   文書 F64:%lld F32:%lld\n", (long long)n, (long long)a, (long long)b, (long long)c, (long long)d);
  }
}
static void zero(void) {
  puts("[3] F32 linear: 0.0 と、範囲の中の小さい値が元に戻るか");
  double t[][2] = { {-60,12}, {-1,1}, {-24,24}, {-12,12}, {-100,100}, {-60,6}, {-90,10}, {-48,18}, {-70,5}, {-96,24}, {-80,20}, {-5,3}, {-3,10}, {-0.1,0.7} };
  for (size_t i = 0; i < sizeof t / sizeof *t; i++) {
    param p = cont(F32, (float)t[i][0], (float)t[i][1], false);
    printf("  [%g, %g] 0.0 -> %g", t[i][0], t[i][1], from01(&p, to01(&p, 0)));
    double v[] = { 1e-3f, 1e-8f, 1e-10f, 1e-12f };
    for (int j = 0; j < 4; j++) { double r = from01(&p, to01(&p, v[j])); printf("  %g %s", v[j], r == v[j] ? "同じ" : "違う"); }
    puts("");
  }
  int bad = 0, all = 0;
  for (int a = 1; a <= 100; a++) for (int b = 1; b <= 100; b++) { param p = cont(F32, -a, b, false); all++; bad += from01(&p, to01(&p, 0)) != 0; }
  printf("  整数の範囲 [-a, b]（1..100 の全て）で 0.0 が 0.0 に戻らない: %d / %d\n", bad, all);
  /* 全ての F32 を [-60, 12] で */
  param p = cont(F32, -60, 12, false); uint64_t n = 0, m = 0; float worst = 0;
  for (int s = 0; s < 2; s++) for (uint32_t u = 0;; u++) {
    uint32_t w = u | (uint32_t)s << 31; float x; memcpy(&x, &w, 4);
    if (!(x >= -60 && x <= 12)) break;
    float r = (float)from01(&p, to01(&p, x)); n++;
    if (r != x) { m++; if (fabsf(x) > worst) worst = fabsf(x); }
  }
  printf("  [-60, 12] の全ての F32 %llu 個のうち戻らない物 %llu 個（一番大きい絶対値 %g）\n", (unsigned long long)n, (unsigned long long)m, worst);
}
static void logs(void) {
  puts("[4] F32 log 20..20000 の全数、と、min の小さい log");
  double r[][2] = { {20, 20000}, {0.001, 1000}, {1e-38, 3e38}, {1e-45, 1} };
  for (int i = 0; i < 4; i++) {
    param p = cont(F32, (float)r[i][0], (float)r[i][1], true); uint32_t a, b; float fa = (float)p.min, fb = (float)p.max; memcpy(&a, &fa, 4); memcpy(&b, &fb, 4);
    uint32_t step = i == 0 ? 1 : 97; uint64_t n = 0, bad = 0, bad32 = 0;
    for (uint64_t u = a; u <= b; u += step) { float x; uint32_t w = (uint32_t)u; memcpy(&x, &w, 4); n++; double t = to01(&p, x); bad += (float)from01(&p, t) != x; bad32 += (float)from01(&p, (float)t) != x; }
    printf("  [%g, %g] %llu 個: 戻らない %llu、t を F32 に丸めると戻らない %llu\n", r[i][0], r[i][1], (unsigned long long)n, (unsigned long long)bad, (unsigned long long)bad32);
  }
}
static void f64(void) {
  puts("[5] F64 の端");
  param w = cont(F64, -1e308, 1e308, false);
  printf("  [-1e308, 1e308] t(0)=%g  t(min)=%g  t(max)=%g  from(0)=%g from(0.5)=%g from(1)=%g\n", to01(&w, 0), to01(&w, w.min), to01(&w, w.max), from01(&w, 0), from01(&w, .5), from01(&w, 1));
  double a = 1e300, b = nextafter(a, INFINITY); param l = cont(F64, a, b, true);
  printf("  log、隣り合う min と max: t(min)=%g from(0.5)=%g\n", to01(&l, a), from01(&l, .5));
  int bad = 0, n = 0; double wmin = 0, wmax = 0, wgot = 0;
  for (int i = -99; i <= 99; i++) for (int j = i + 1; j <= 100; j++) { param p = cont(F64, i / 10.0, j / 10.0, false); n++; double g = from01(&p, 1); if (g != p.max) { if (!bad) wmin = p.min, wmax = p.max, wgot = g; bad++; } }
  printf("  F64 linear の [i/10, j/10] %d 組: t=1 が max にならない %d（例 [%g, %g] -> %.17g）\n", n, bad, wmin, wmax, wgot);
  bad = n = 0;
  for (int i = 1; i <= 200; i++) for (int j = i + 1; j <= 400; j += 7) { param p = cont(F64, i, j * 10, true); n++; bad += from01(&p, 1) != p.max || from01(&p, 0) != p.min; }
  printf("  F64 log の整数の範囲 %d 組: 端が元に戻らない %d\n", n, bad);
  param u = cont(F64, 0, 1, false), v = cont(F64, -60, 12, false), q = cont(F64, 20, 20000, true); int c[3] = { 0 }; uint64_t s = 1;
  for (int i = 0; i < 1000000; i++) { s = s * 6364136223846793005u + 1442695040888963407u; double t = (double)(s >> 11) * 0x1p-53, x;
    x = t; c[0] += from01(&u, to01(&u, x)) != x; x = -60 + 72 * t; c[1] += from01(&v, to01(&v, x)) != x; x = 20 + 19980 * t; c[2] += from01(&q, to01(&q, x)) != x; }
  printf("  F64 の無作為の 100 万個で元に戻らない: [0,1] %d、[-60,12] %d、log [20,20000] %d\n", c[0], c[1], c[2]);
}
static void counts(void) {
  puts("[6] stepCount（int32）に入らない段の数。§14.3 の IS_STEPPED の条件は型を問わないが、2^24 の上限は整数の型だけ");
  param p = grid(F32, 0, 4e9, 1), q = grid(F64, 0, 1e15, 1);
  printf("  F32 0..4e9 step 1: 段の数 %.0f、F64 0..1e15 step 1: %.0f、INT32_MAX %d\n", p.last, q.last, INT32_MAX);
}
static void ints(void) {
  puts("[7] AU は値を Float32 で渡す。段の数は 2^24 以下でも値が F32 に入らない整数のつまみ");
  double t[][3] = { {4000000000.0, 4000000010.0, 1}, {-2147483648.0, -2147483548.0, 1}, {16777216, 16777226, 1}, {0, 4294967295.0, 65537} };
  for (int i = 0; i < 4; i++) { param p = grid(INT, t[i][0], t[i][1], t[i][2]); int bad = 0; for (double k = 0; k <= p.last; k++) { double x = p.base + k * p.inc; bad += snap(&p, (float)x) != x; }
    printf("  min=%.0f max=%.0f step=%.0f: %.0f 段のうち F32 を通すと違う段になる %d\n", p.min, p.max, p.step, p.last + 1, bad); }
  puts("  同じつまみを S-1608 の 0〜1（倍精度）で:");
  for (int i = 0; i < 4; i++) { param p = grid(INT, t[i][0], t[i][1], t[i][2]); int bad = 0; for (double k = 0; k <= p.last; k++) { double x = p.base + k * p.inc; bad += from01(&p, to01(&p, x)) != x; } printf("   %d", bad); }
  puts("");
}
static void tiny(void) {
  puts("[8] 小さい step（連続に近い）: F32 0..1 step 1e-7、-60..12 step 0.001 の値を往復");
  param p = grid(F32, 0, 1, 1); p.max = 1; p.step = (float)1e-7; p.inc = 1; p.scale = 1e7; p.last = 1e7;
  param q = grid(F32, -60, 12, 1); q.step = 0.001f; q.base = -60000; q.inc = 1; q.scale = 1000; q.last = 72000;
  param* a[] = { &p, &q };
  for (int i = 0; i < 2; i++) { int bad = 0, b32 = 0; for (double k = 0; k <= a[i]->last; k++) { double x = snap(a[i], (a[i]->base + k * a[i]->inc) / a[i]->scale); double t = to01(a[i], x); bad += from01(a[i], t) != x; b32 += from01(a[i], (float)t) != x; } printf("  %.0f 段: 違う %d、t を F32 に丸めると %d\n", a[i]->last + 1, bad, b32); }
}
int main(void) { indivisible(); divisible(); zero(); logs(); f64(); counts(); ints(); tiny(); }
