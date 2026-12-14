#include <stdio.h>
#include <stdint.h>
#include "sp_sp.h"
int main(void) {
  uint32_t xs[3] = {1, 2, 3};
  sp_count(&xs[1], xs, 3);           /* n aliases xs[1]; Onsa semantics (no overlap) gives 2+1+2+3 = 8 */
  printf("count: %u\n", xs[1]);
  float a[4] = {1, 1, 1, 1};
  sp_mix(a + 1, 3, a, 3, 1.0f);      /* dst = a[1..4), src = a[0..3); no overlap would give 2 2 2 */
  printf("mix: %g %g %g %g\n", a[0], a[1], a[2], a[3]);
  return 0;
}
