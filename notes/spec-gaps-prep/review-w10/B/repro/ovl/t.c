#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
/* the runtime's onsa_overlaps, copied from runtime/c/onsa__runtime.h:643 */
static bool onsa_overlaps(const void* a, size_t an, const void* b, size_t bn) {
  uintptr_t pa = (uintptr_t)a; uintptr_t pb = (uintptr_t)b;
  if (pa == pb && an == bn) return false;
  return pa >= pb ? pa - pb < bn : pb - pa < an;
}
/* a candidate for exported functions: the same range is an overlap, an empty range overlaps nothing */
static bool meets(const void* a, size_t an, const void* b, size_t bn) {
  uintptr_t pa = (uintptr_t)a; uintptr_t pb = (uintptr_t)b;
  if (an == 0 || bn == 0) return false;
  return pa >= pb ? pa - pb < bn : pb - pa < an;
}
int main(void) {
  float a[8];
  printf("process form (same || overlaps), both empty at one pointer: %d\n", ((const void*)a == (const void*)a) || onsa_overlaps(a, 0, a, 0));
  printf("onsa_overlaps: empty range inside another: %d\n", onsa_overlaps(a + 2, 0, a, 32));
  printf("onsa_overlaps: same range: %d, same start other length: %d\n", onsa_overlaps(a, 16, a, 16), onsa_overlaps(a, 16, a, 8));
  printf("meets: same range %d, partial %d, adjacent %d, empty inside %d, both empty %d, scalar in span %d\n",
         meets(a, 16, a, 16), meets(a + 1, 12, a, 12), meets(a, 8, a + 2, 8), meets(a + 2, 0, a, 32), meets(a, 0, a, 0), meets(a + 1, 4, a, 12));
  return 0;
}
