#include <stdint.h>
#include <stdio.h>
_Static_assert((int8_t)(uint8_t)200 == -56, "modular conversion");
_Static_assert((int32_t)UINT32_MAX == -1, "modular conversion 32");
_Static_assert(-1 == ~0, "two's complement");
int main(int argc, char** argv) {
  (void)argv;
  uint32_t u = 4000000000u + (uint32_t)argc;
  int32_t s = (int32_t)u;
  int64_t w = 300 + argc;
  int8_t n = (int8_t)w;
  printf("%d %d\n", (int)s, (int)n);
  return 0;
}
