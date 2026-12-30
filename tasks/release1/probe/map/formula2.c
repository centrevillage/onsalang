/* 補い: 0.0 の戻らない範囲の例、式の書き方（fma と足す順）の違い、libm が 1 ulp 違う時。 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
static double lin(double a, double b, double t) { return a + t * (b - a); }
static double linf(double a, double b, double t) { return fma(t, b - a, a); }
static double lerp2(double a, double b, double t) { return a * (1 - t) + b * t; }
static double ulp(double x, int n) { return n > 0 ? nextafter(x, INFINITY) : n < 0 ? nextafter(x, -INFINITY) : x; }
int main(void) {
  puts("[1] 既定 0.0 が 0.0 に戻らない範囲の例（F32 の値に丸めた後）");
  int n = 0, m = 0, f = 0, l = 0, any = 0;
  for (int a = 1; a <= 100; a++) for (int b = 1; b <= 100; b++) {
    double t = (0.0 + a) / (double)(b + a);
    int x = (float)lin(-a, b, t) != 0, y = (float)linf(-a, b, t) != 0, z = (float)lerp2(-a, b, t) != 0;
    n += x; f += y; l += z; m += (float)lin(-a, b, t) != (float)linf(-a, b, t); any++;
    if (x && (a == 48 || a == 60 || a == 72 || a == 96 || a == 24 || a == 12 || a == 40 || a == 100) && (b == 6 || b == 12 || b == 10 || b == 24 || b == 18 || b == 20 || b == 3 || b == 5)) printf("  [-%d, %d] 0 -> %g\n", a, b, (double)(float)lin(-a, b, t));
  }
  printf("  %d 組: min+t*(max-min) %d、fma %d、min*(1-t)+max*t %d。前の二つで値の違う組 %d\n", any, n, f, l, m);
  puts("[2] 自動化の途中の点（無作為の t 1,000 万個、F32 のつまみ）: 式の書き方で F32 の値が違う数");
  uint64_t s = 1; int d1 = 0, d2 = 0, g[3] = {0}, big = 0; const double A = log2(20.0), B = log2(20000.0);
  for (int i = 0; i < 10000000; i++) {
    s = s * 6364136223846793005u + 1442695040888963407u; double t = (double)(s >> 11) * 0x1p-53;
    d1 += (float)lin(-60, 12, t) != (float)linf(-60, 12, t); d2 += (float)lin(-60, 12, t) != (float)lerp2(-60, 12, t);
    double x = exp2(A + t * (B - A));
    float base = (float)x, e = (float)ulp(x, 1), h = (float)exp2(ulp(A, 1) + t * (B - ulp(A, 1))), k = (float)exp2(A + t * (ulp(B, 1) - A));
    g[0] += e != base; g[1] += h != base; g[2] += k != base;
    big += fabsf(h - base) > nextafterf(base, INFINITY) - base || fabsf(k - base) > nextafterf(base, INFINITY) - base;
  }
  printf("  linear: fma と違う %d、min*(1-t)+max*t と違う %d\n", d1, d2);
  printf("  log 20..20000: exp2 が 1 ulp 違うと %d、log2(min) が %d、log2(max) が %d。F32 の 1 ulp を越えて違う %d\n", g[0], g[1], g[2], big);
}
