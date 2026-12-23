#define _POSIX_C_SOURCE 200809L
#include "lo_lo.h"
#include <stdio.h>
#include <time.h>
static _Alignas(LO_BAD_ALIGN) unsigned char a[LO_GOOD_SIZE], b[LO_BAD_SIZE];
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
int main(void) {
  static float x[480], y[480];
  lo_good_init((lo_good*)a, 0, 48000.f); lo_bad_init((lo_bad*)b, 0, 48000.f);
  double t = now(); lo_good_process((lo_good*)a, x, y, 480); double g = now() - t;
  t = now(); lo_bad_process((lo_bad*)b, x, y, 480); double d = now() - t;
  printf("good %.0f ns/sample, bad %.0f ns/sample\n", g / 480 * 1e9, d / 480 * 1e9);
  return 0;
}
