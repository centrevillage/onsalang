#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "x_g.h"
int main(void) {
  _Alignas(16) static uint8_t st[X_G_SIZE];
  x_g* s = (x_g*)st;
  printf("init %d\n", x_g_init(s, NULL, 1.0f, 48000.0f));
  x_g_params pp; memset(&pp, 0, sizeof pp);
  float a[5] = {1, 2, 3, 4, 5};
  int r0 = x_g_process(s, &pp, a, a, 4);          /* in place: allowed */
  printf("in place: %d  %g %g %g %g\n", r0, a[0], a[1], a[2], a[3]);
  int r1 = x_g_process(s, &pp, a, a + 1, 4);      /* partial overlap */
  printf("partial: %d  %g %g %g %g %g\n", r1, a[0], a[1], a[2], a[3], a[4]);
  return 0;
}
