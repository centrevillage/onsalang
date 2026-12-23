#include "sd_sd.h"
#include <stdio.h>
static _Alignas(SD_F_ALIGN) unsigned char mem[SD_F_SIZE];
int main(void) { printf("init=%d\n", sd_f_init((sd_f*)mem, 0, 48000.f)); return 0; }
