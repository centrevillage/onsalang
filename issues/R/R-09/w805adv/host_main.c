#include <stdio.h>
#include "p9_p9.h"
int main(void) {
  printf("via_inout %u (211)\n", (unsigned)p9_via_inout());
  printf("via_arm %u (201)\n", (unsigned)p9_via_arm(1));
  printf("via_early %u (201)\n", (unsigned)p9_via_early());
  return 0;
}
