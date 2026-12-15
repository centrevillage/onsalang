/* How often the port and the host libm differ on the arguments the flows of flows.c compute. */
#include <stdio.h>
#include <math.h>
#include "s_s.h"
#define SR 48000.0f
int main(void) {
  long n = 0, dc = 0, de = 0, dt = 0, ds = 0;
  for (float fc = 20.0f; fc <= 20000.0f; fc += 0.37f) {
    float wa = (2.0f * 3.14159265358979323846f * fc) / SR; n++;
    if (s_fl_cosf(wa) != s_fs_cosf(wa)) dc++;
  }
  printf("cosf of w = 2 pi fc / sr, fc in 20..20000 step 0.37: %ld of %ld differ\n", dc, n);
  n = 0;
  for (float bw = 1.0f; bw <= 2000.0f; bw += 0.013f) {
    float ra = -(3.14159265358979323846f * bw) / SR; n++;
    if (s_fl_expf(ra) != s_fs_expf(ra)) de++;
  }
  printf("expf of -pi bw / sr, bw in 1..2000 step 0.013: %ld of %ld differ\n", de, n);
  n = 0;
  for (float t = 1e-4f; t <= 10.0f; t *= 1.0001f) {
    float a = -1.0f / (t * SR); n++;
    if (s_fl_expf(a) != s_fs_expf(a)) dt++;
  }
  printf("expf of -1/(t sr), t in 1e-4..10 ratio 1.0001: %ld of %ld differ\n", dt, n);
  n = 0;
  for (float x = -3.0f; x <= 3.0f; x += 1e-4f) { n++; if (s_fl_tanhf(x) != s_fs_tanhf(x)) dt++; }
  n = 0; long dtt = 0;
  for (float x = -3.0f; x <= 3.0f; x += 1e-4f) { n++; if (s_fl_tanhf(x) != s_fs_tanhf(x)) dtt++; }
  printf("tanhf on -3..3 step 1e-4: %ld of %ld differ\n", dtt, n);
  n = 0;
  for (float x = -7.0f; x <= 7.0f; x += 1e-4f) { n++; if (s_fl_sinf(x) != s_fs_sinf(x)) ds++; }
  printf("sinf on -7..7 step 1e-4: %ld of %ld differ\n", ds, n);
  return 0;
}
