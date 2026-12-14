/* Annex F (C11 F.10) special values of the 9 functions of std.math, in float and double.
   Prints each case that differs from Annex F (sign of zero counts; any NaN is a NaN). */
#include <math.h>
#include <stdio.h>
#include <string.h>
#include <float.h>

static int same_d(double got, double want) {
  if (isnan(want)) return isnan(got);
  if (got != want) return 0;
  return signbit(got) == signbit(want);
}
static int bad = 0, n = 0;
#define CK(name, expr_d, expr_f, want) do { \
  double gd = (expr_d); float gf = (expr_f); n += 2; \
  if (!same_d(gd, (want))) { bad++; printf("double %-22s got %a want %a\n", name, gd, (double)(want)); } \
  if (!same_d((double)gf, (want))) { bad++; printf("float  %-22s got %a want %a\n", name, (double)gf, (double)(want)); } \
} while (0)
#define U1(fn, x, want) CK(#fn "(" #x ")", fn(x), fn##f((float)(x)), want)
#define P(x, y, want) CK("pow(" #x "," #y ")", pow(x, y), powf((float)(x), (float)(y)), want)

int main(void) {
  volatile double z = 0.0, inf = INFINITY, nan_ = NAN;
  U1(exp, z, 1.0); U1(exp, -z, 1.0); U1(exp, -inf, 0.0); U1(exp, inf, inf); U1(exp, nan_, nan_);
  U1(exp2, z, 1.0); U1(exp2, -z, 1.0); U1(exp2, -inf, 0.0); U1(exp2, inf, inf); U1(exp2, nan_, nan_);
  U1(log, z, -inf); U1(log, -z, -inf); U1(log, 1.0, 0.0); U1(log, -1.0, nan_); U1(log, inf, inf); U1(log, -inf, nan_); U1(log, nan_, nan_);
  U1(log2, z, -inf); U1(log2, -z, -inf); U1(log2, 1.0, 0.0); U1(log2, -1.0, nan_); U1(log2, inf, inf); U1(log2, -inf, nan_); U1(log2, nan_, nan_);
  U1(sin, z, 0.0); U1(sin, -z, -0.0); U1(sin, inf, nan_); U1(sin, -inf, nan_); U1(sin, nan_, nan_);
  U1(cos, z, 1.0); U1(cos, -z, 1.0); U1(cos, inf, nan_); U1(cos, -inf, nan_); U1(cos, nan_, nan_);
  U1(tan, z, 0.0); U1(tan, -z, -0.0); U1(tan, inf, nan_); U1(tan, -inf, nan_); U1(tan, nan_, nan_);
  U1(tanh, z, 0.0); U1(tanh, -z, -0.0); U1(tanh, inf, 1.0); U1(tanh, -inf, -1.0); U1(tanh, nan_, nan_);
  P(z, -3.0, inf); P(-z, -3.0, -inf); P(z, -2.0, inf); P(-z, -2.0, inf); P(z, -0.5, inf); P(-z, -0.5, inf);
  P(z, -inf, inf); P(-z, -inf, inf);
  P(z, 3.0, 0.0); P(-z, 3.0, -0.0); P(z, 2.0, 0.0); P(-z, 2.0, 0.0); P(-z, 0.5, 0.0);
  P(-1.0, inf, 1.0); P(-1.0, -inf, 1.0); P(1.0, nan_, 1.0); P(1.0, inf, 1.0); P(1.0, -inf, 1.0);
  P(nan_, z, 1.0); P(nan_, -z, 1.0); P(inf, z, 1.0); P(-8.0, z, 1.0);
  P(-8.0, 0.5, nan_);
  P(0.5, -inf, inf); P(-0.5, -inf, inf); P(2.0, -inf, 0.0); P(-2.0, -inf, 0.0);
  P(0.5, inf, 0.0); P(-0.5, inf, 0.0); P(2.0, inf, inf); P(-2.0, inf, inf);
  P(-inf, -3.0, -0.0); P(-inf, -2.0, 0.0); P(-inf, -0.5, 0.0); P(-inf, 3.0, -inf); P(-inf, 2.0, inf); P(-inf, 0.5, inf);
  P(inf, -1.0, 0.0); P(inf, 0.5, inf);
  P(nan_, 1.0, nan_); P(2.0, nan_, nan_);
  printf("%d of %d differ from Annex F\n", bad, n);
  return 0;
}
