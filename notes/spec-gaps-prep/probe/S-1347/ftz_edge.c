/* Near the smallest normal: results of exp/exp2/pow just above 2^-1022 (2^-126), and sin/tan/tanh of
   arguments just above it, with and without the x86 FTZ+DAZ bits. Counts differing bits among
   results that are normal in strict. */
#include <math.h>
#include <stdio.h>
#include <string.h>
#include <xmmintrin.h>
#include <pmmintrin.h>
static void on(int v) { _MM_SET_FLUSH_ZERO_MODE(v ? _MM_FLUSH_ZERO_ON : _MM_FLUSH_ZERO_OFF); _MM_SET_DENORMALS_ZERO_MODE(v ? _MM_DENORMALS_ZERO_ON : _MM_DENORMALS_ZERO_OFF); }
#define RUN(name, T, expr, lo, hi, isn) do { long n = 0, d = 0; for (int i = 0; i <= 200000; i++) { \
  volatile T x = (T)(lo + (hi - lo) * i / 200000.0); T a = expr; if (!isn(a)) continue; \
  on(1); volatile T b = expr; on(0); n++; if (memcmp(&a, (const void*)&b, sizeof(T))) d++; } \
  printf("%-28s %ld of %ld differ\n", name, d, n); } while (0)
int main(void) {
  RUN("exp, x in [-708.5,-707]", double, exp(x), -708.5, -707.0, isnormal);
  RUN("exp2, x in [-1022.5,-1021]", double, exp2(x), -1022.5, -1021.0, isnormal);
  RUN("pow(0.5, x), x in [1021,1022.5]", double, pow(0.5, x), 1021.0, 1022.5, isnormal);
  RUN("sin, x in 2^-1022*[1,4]", double, sin(x), 0x1p-1022, 0x1p-1020, isnormal);
  RUN("tanh, x in 2^-1022*[1,4]", double, tanh(x), 0x1p-1022, 0x1p-1020, isnormal);
  RUN("tan, x in 2^-1022*[1,4]", double, tan(x), 0x1p-1022, 0x1p-1020, isnormal);
  RUN("log, x in 2^-1022*[1,4]", double, log(x), 0x1p-1022, 0x1p-1020, isnormal);
  RUN("expf, x in [-87.5,-86]", float, expf(x), -87.5, -86.0, isnormal);
  RUN("exp2f, x in [-126.5,-125]", float, exp2f(x), -126.5, -125.0, isnormal);
  RUN("powf(0.5, x), x in [125,126.5]", float, powf(0.5f, x), 125.0, 126.5, isnormal);
  RUN("sinf, x in 2^-126*[1,4]", float, sinf(x), 0x1p-126, 0x1p-124, isnormal);
  RUN("tanhf, x in 2^-126*[1,4]", float, tanhf(x), 0x1p-126, 0x1p-124, isnormal);
  RUN("logf, x in 2^-126*[1,4]", float, logf(x), 0x1p-126, 0x1p-124, isnormal);
  return 0;
}
