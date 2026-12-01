#include <stdio.h>
#include "r09_r09.h"
int main(void) {
  printf("alias_whole %u\n", (unsigned)r09_alias_whole());
  printf("alias_field %u\n", (unsigned)r09_alias_field());
  printf("alias_index %u\n", (unsigned)r09_alias_index(1));
  printf("alias_let %u\n", (unsigned)r09_alias_let());
  return 0;
}
