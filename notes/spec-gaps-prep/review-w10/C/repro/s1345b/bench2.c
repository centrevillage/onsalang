/* cost of a one-compare wrapper (bit test) and of the draft's wrapper, against glibc; three input ranges */
#include <math.h>
#include <float.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
static inline uint32_t fb(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
__attribute__((noinline)) static float sin_slow(float x) { if (x != x || fabsf(x) > FLT_MAX) return x - x; return copysignf(0.0f, x); }
static inline float b_sinf(float x) { uint32_t m = fb(x) << 1; if (__builtin_expect(m - 1u >= 0xff000000u - 1u, 0)) return sin_slow(x); return sinf(x); }
static inline float w_sinf(float x) { if (!(fabsf(x) <= FLT_MAX)) return x - x; if (x == 0.0f) return x; return sinf(x); }
__attribute__((noinline)) static float log_slow(float x) { if (x == 0.0f) return -INFINITY; if (!(x > 0.0f)) return (x - x) / (x - x); if (x == 1.0f) return 0.0f; return x; }
static inline float b_logf(float x) { uint32_t u = fb(x); if (__builtin_expect(u - 1u >= 0x7f800000u - 1u || u == 0x3f800000u, 0)) return log_slow(x); return logf(x); }
static inline float w_logf(float x) { if (x == 0.0f) return -INFINITY; if (!(x > 0.0f)) return (x - x) / (x - x); if (x == INFINITY) return x; if (x == 1.0f) return 0.0f; return logf(x); }
#define N 20000000
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
#define BENCH(label, expr) do { double best = 1e9; for (int r = 0; r < 5; r++) { float acc = 0; double t = now(); \
  for (int i = 0; i < N; i++) { float x = 0.5f + (float)i * 1e-7f; acc += expr; } double d = (now() - t) * 1e9 / N; if (d < best) best = d; sink = acc; } \
  printf("%-8s %.2f ns/call\n", label, best); } while (0)
volatile float sink;
int main(void) {
  BENCH("sinf", sinf(x)); BENCH("w_sinf", w_sinf(x)); BENCH("b_sinf", b_sinf(x));
  BENCH("logf", logf(x)); BENCH("w_logf", w_logf(x)); BENCH("b_logf", b_logf(x));
  BENCH("tanhf", tanhf(x)); BENCH("expf", expf(x));
  return 0;
}
