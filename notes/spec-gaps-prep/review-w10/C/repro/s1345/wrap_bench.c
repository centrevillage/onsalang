/* Cost of an Annex F wrapper in front of glibc's libm (option (1) of S-1345): the wrapper decides the
   special inputs itself and passes only ordinary ones to the libm. 10^7 calls, normal inputs. */
#include <math.h>
#include <float.h>
#include <stdio.h>
#include <time.h>
static inline float w_sinf(float x) {
  if (!(fabsf(x) <= FLT_MAX)) return x - x;   /* NaN, +-inf -> NaN */
  if (x == 0.0f) return x;                     /* +-0 -> +-0 */
  return sinf(x);
}
static inline float w_logf(float x) {
  if (x == 0.0f) return -INFINITY;
  if (!(x > 0.0f)) return (x - x) / (x - x);   /* x < 0, -inf, NaN -> NaN */
  if (x == INFINITY) return x;
  if (x == 1.0f) return 0.0f;
  return logf(x);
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
  return powf(x, y);
}
static inline float w_powf(float x, float y) {
  if (x > 0.0f && x != 1.0f && x <= FLT_MAX && fabsf(y) <= FLT_MAX && y != 0.0f) return powf(x, y);
  return w_powf_slow(x, y);
}
#define N 10000000
#define BENCH(label, expr) do { volatile float acc = 0; clock_t t = clock(); \
  for (int i = 0; i < N; i++) { float x = 0.5f + (float)i * 1e-7f; acc += expr; } \
  printf("%-14s %.1f ns/call\n", label, (double)(clock() - t) / CLOCKS_PER_SEC * 1e9 / N); } while (0)
int main(void) {
  for (int r = 0; r < 2; r++) {
    BENCH("sinf", sinf(x)); BENCH("w_sinf", w_sinf(x));
    BENCH("logf", logf(x)); BENCH("w_logf", w_logf(x));
    BENCH("powf", powf(x, 1.3f)); BENCH("w_powf", w_powf(x, 1.3f));
  }
  return 0;
}
