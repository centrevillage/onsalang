/* S-1345 x S-1347: the wrapper of the draft under the FTZ/DAZ of x86 (strict-ftz, S-105/S-111). */
#include <math.h>
#include <float.h>
#include <stdio.h>
#include <string.h>
#include <xmmintrin.h>
#include <pmmintrin.h>
static inline float w_sinf(float x) {
  if (!(fabsf(x) <= FLT_MAX)) return x - x;
  if (x == 0.0f) return x;
  return sinf(x);
}
static inline float w_logf(float x) {
  if (x == 0.0f) return -INFINITY;
  if (!(x > 0.0f)) return (x - x) / (x - x);
  if (x == INFINITY) return x;
  if (x == 1.0f) return 0.0f;
  return logf(x);
}
static unsigned bits(float f) { unsigned u; memcpy(&u, &f, 4); return u; }
int main(void) {
  volatile float d = 0x1p-140f, nd = -0x1p-140f;
  printf("no ftz : w_sinf(2^-140) bits %08x, w_logf(2^-140) = %a\n", bits(w_sinf(d)), (double)w_logf(d));
  _MM_SET_FLUSH_ZERO_MODE(_MM_FLUSH_ZERO_ON); _MM_SET_DENORMALS_ZERO_MODE(_MM_DENORMALS_ZERO_ON);
  float s = w_sinf(d), sn = w_sinf(nd), l = w_logf(d), raw = sinf(d), rawl = logf(d);
  _MM_SET_FLUSH_ZERO_MODE(_MM_FLUSH_ZERO_OFF); _MM_SET_DENORMALS_ZERO_MODE(_MM_DENORMALS_ZERO_OFF);
  printf("ftz/daz: w_sinf(2^-140) bits %08x (0 is 00000000), w_sinf(-2^-140) bits %08x, w_logf(2^-140) = %a\n", bits(s), bits(sn), (double)l);
  printf("ftz/daz: glibc sinf(2^-140) bits %08x, logf(2^-140) = %a\n", bits(raw), (double)rawl);
  return 0;
}
