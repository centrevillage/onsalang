#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "sp_sp.h"
int main(void) {
  void* m = malloc(4 * sizeof(float));
  memset(m, 0, 16);
  uint32_t r = sp_tw((float*)m, 4, (const uint32_t*)m, 4);
  printf("tw: %08x\n", r);
  free(m);
  return 0;
}
