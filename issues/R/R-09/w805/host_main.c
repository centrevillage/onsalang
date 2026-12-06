#include <stdio.h>
#include "pc_pc.h"
int main(void) {
  printf("inout_dest %u\n", (unsigned)pc_inout_dest());
  printf("field_dest %u\n", (unsigned)pc_field_dest());
  printf("view_dest %u\n", (unsigned)pc_view_dest());
  printf("view_whole %u\n", (unsigned)pc_view_whole());
  printf("arm_dest1 %u\n", (unsigned)pc_arm_dest(1));
  printf("arm_dest0 %u\n", (unsigned)pc_arm_dest(0));
  return 0;
}
