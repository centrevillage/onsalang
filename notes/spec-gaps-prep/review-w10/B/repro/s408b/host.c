#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "sp_sp.h"
int main(void) {
  /* type-differing overlap on malloc'd storage (no declared type) */
  void* m = malloc(4 * sizeof(float));
  memset(m, 0, 16);
  uint32_t r = sp_tw((float*)m, 4, (const uint32_t*)m, 4);
  printf("tw: %08x\n", r);
  free(m);
  float a[4] = {1, 2, 3, 4};
  sp_psum(a, 4, a, 4);
  printf("psum same range: %g %g %g %g (separate buffers: 1 3 5 7)\n", a[0], a[1], a[2], a[3]);
  uint32_t x = 1;
  uint32_t t = sp_two(&x, &x);
  printf("two: ret %u x %u (two separate: ret 4)\n", t, x);
  uint32_t ix[3] = {1, 0, 0};
  uint32_t s = sp_idx(ix, 3, ix, 3);
  printf("idx: s %u panic %d ix %u %u %u (separate: s 1, no panic)\n", s, sp_take_panic(), ix[0], ix[1], ix[2]);
  return 0;
}
