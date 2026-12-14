#include <math.h>
#include <float.h>
#include <stdio.h>
#include <string.h>
/* a libm that is wrong everywhere: the wrapper alone must give the Annex F values */
static float bad_sinf(float x) { (void)x; return 42.0f; }
static float bad_logf(float x) { (void)x; return 42.0f; }
static float bad_powf(float x, float y) { (void)x; (void)y; return 42.0f; }
static inline float w_sinf(float x) {
  if (!(fabsf(x) <= FLT_MAX)) return x - x;   /* NaN, +-inf -> NaN */
  if (x == 0.0f) return x;                     /* +-0 -> +-0 */
  return bad_sinf(x);
}
static inline float w_logf(float x) {
  if (x == 0.0f) return -INFINITY;
  if (!(x > 0.0f)) return (x - x) / (x - x);   /* x < 0, -inf, NaN -> NaN */
  if (x == INFINITY) return x;
  if (x == 1.0f) return 0.0f;
  return bad_logf(x);
}
static inline int is_int(float y) { return y == truncf(y); }
static inline int is_odd(float y) { return is_int(y) && fabsf(y) < 0x1p24f && ((long)y & 1); }
static float w_powf_slow(float x, float y) {
  if (y == 0.0f || x == 1.0f) return 1.0f;
  if (isnan(x) || isnan(y)) return x + y;
  if (isinf(y)) { float a = fabsf(x); if (a == 1.0f) return 1.0f; return (a < 1.0f) == (y > 0) ? 0.0f : INFINITY; }
  if (x == 0.0f) { int odd = is_odd(y); if (y > 0) return odd ? x : 0.0f; return odd ? copysignf(INFINITY, x) : INFINITY; }
  if (isinf(x)) { int odd = is_odd(y); if (x > 0) return y > 0 ? INFINITY : 0.0f; if (y > 0) return odd ? -INFINITY : INFINITY; return odd ? -0.0f : 0.0f; }
  if (x < 0.0f && !is_int(y)) return (x - x) / (x - x);
  return bad_powf(x, y);
}
static inline float w_powf(float x, float y) {
  if (x > 0.0f && x != 1.0f && x <= FLT_MAX && fabsf(y) <= FLT_MAX && y != 0.0f) return bad_powf(x, y);
  return w_powf_slow(x, y);
}

static int same(double g, double w) { if (isnan(w)) return isnan(g); return g == w && signbit(g) == signbit(w); }
static int bad = 0, n = 0;
#define P(x, y, want) do { n++; float g = w_powf((float)(x), (float)(y)); if (!same(g, want)) { bad++; printf("pow(%s,%s) got %a\n", #x, #y, (double)g); } } while (0)
#define U1(fn, x, want) do { n++; float g = w_##fn##f((float)(x)); if (!same(g, want)) { bad++; printf(#fn "(%s) got %a\n", #x, (double)g); } } while (0)
int main(void) { volatile double z = 0.0, inf = INFINITY, nan_ = NAN;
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
  U1(log, z, -inf); U1(log, -z, -inf); U1(log, 1.0, 0.0); U1(log, -1.0, nan_); U1(log, inf, inf); U1(log, -inf, nan_); U1(log, nan_, nan_);
  U1(sin, z, 0.0); U1(sin, -z, -0.0); U1(sin, inf, nan_); U1(sin, -inf, nan_); U1(sin, nan_, nan_);
printf("%d of %d differ from Annex F with a broken libm behind the wrapper\n", bad, n); return 0; }
