// S-579 probe (2026-12-15): the pole from seconds without a transcendental.
// gcc -std=c11 -O2 -ffp-contract=off -fno-fast-math pade.c -lm
// n = time * sr (F32). Matched pole: exp(-1/n), correctly rounded from double (reference).
// BE:   a = n / (n + 1)                  (backward Euler)
// PADE: a = 1 - 2 / (2n + 1)             (the [1/1] Pade form of exp(-1/n) = (2n - 1) / (2n + 1))
// Prints the gap to the reference (ulps of a) and the time constant the pole gives
// (-1 / ln a, in samples) against n.
#include <math.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
static int32_t bitsf(float f) { int32_t i; memcpy(&i, &f, 4); return i; }
int main(void) {
  float taus[] = {0.00002f, 0.0001f, 0.0005f, 0.001f, 0.003f, 0.01f, 0.03f, 0.1f, 0.3f, 1.0f, 10.0f};
  float sr = 48000.0f;
  printf("%9s %10s | %12s | %6s %10s | %6s %10s\n", "tau s", "n", "exp pole", "BE ulp", "BE tau/n", "PD ulp", "PD tau/n");
  for (int i = 0; i < 11; i++) {
    float n = taus[i] * sr;
    float ref = (float)exp(-1.0 / (double)n);
    float be = n / (n + 1.0f);
    float pd = 1.0f - 2.0f / (2.0f * n + 1.0f);
    double tbe = -1.0 / log((double)be), tpd = -1.0 / log((double)pd);
    printf("%9.5f %10.2f | %.10f | %6d %10.6f | %6d %10.6f\n", taus[i], n, ref, bitsf(be) - bitsf(ref), tbe / n,
           bitsf(pd) - bitsf(ref), tpd / n);
  }
  // A sweep: the share of time constants (1 ms .. 2 s at 44.1, 48, 96 kHz) where PADE equals the
  // correctly rounded exp pole, and the widest gap.
  int same = 0, total = 0, worst = 0;
  float srs[] = {44100.0f, 48000.0f, 96000.0f};
  for (int s = 0; s < 3; s++)
    for (int k = 0; k < 2000; k++) {
      float t = (float)(0.001 * pow(2000.0, k / 1999.0));
      float n = t * srs[s];
      float ref = (float)exp(-1.0 / (double)n);
      float pd = 1.0f - 2.0f / (2.0f * n + 1.0f);
      int d = abs(bitsf(pd) - bitsf(ref));
      total++;
      if (d == 0) same++;
      if (d > worst) worst = d;
    }
  printf("sweep 1 ms .. 2 s: PADE equals the rounded exp pole in %d of %d, widest gap %d ulp\n", same, total, worst);
  return 0;
}
