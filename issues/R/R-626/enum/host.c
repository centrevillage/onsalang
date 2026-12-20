#include "en_en.c"
#include <stdio.h>
static _Alignas(16) uint8_t one[4096];
static float x[512], y[512];
static uint32_t h(uint32_t v) { for (int i = 0; i < 512; i++) { uint32_t b; memcpy(&b, y + i, 4); v = (v ^ b) * 16777619u; } return v; }
int main(void) { uint32_t k = 5; for (int i = 0; i < 512; i++) { k = k * 1664525u + 1013904223u; x[i] = (float)(k >> 16) / 32768.0f - 1.0f; }
  { static _Alignas(EN_SAME_ALIGN) uint8_t m[EN_SAME_SIZE]; uint32_t v = 2166136261u; int st = en_same_init((en_same*)m, NULL, 48000.0f);
    for (int r = 0; r < 3; r++) { st += en_same_process((en_same*)m, x, y, 512); v = h(v); if (r == 1) en_same_reset((en_same*)m); } printf("same %d %08x\n", st, v); }
  { static _Alignas(EN_SIZES_ALIGN) uint8_t m[EN_SIZES_SIZE]; uint32_t v = 2166136261u; int st = en_sizes_init((en_sizes*)m, NULL, 48000.0f);
    for (int r = 0; r < 3; r++) { st += en_sizes_process((en_sizes*)m, x, y, 512); v = h(v); if (r == 1) en_sizes_reset((en_sizes*)m); } printf("sizes %d %08x\n", st, v); }
  { static _Alignas(EN_ARR_ALIGN) uint8_t m[EN_ARR_SIZE]; uint32_t v = 2166136261u; int st = en_arr_init((en_arr*)m, NULL, 48000.0f);
    for (int r = 0; r < 3; r++) { st += en_arr_process((en_arr*)m, x, y, 512); v = h(v); if (r == 1) en_arr_reset((en_arr*)m); } printf("arr %d %08x\n", st, v); }
  { static _Alignas(EN_SWAP_ALIGN) uint8_t m[EN_SWAP_SIZE]; uint32_t v = 2166136261u; int st = en_swap_init((en_swap*)m, NULL, 48000.0f);
    for (int r = 0; r < 3; r++) { st += en_swap_process((en_swap*)m, x, y, 512); v = h(v); if (r == 1) en_swap_reset((en_swap*)m); } printf("swap %d %08x\n", st, v); }
  { static _Alignas(EN_LINE_ALIGN) uint8_t m[EN_LINE_SIZE]; uint32_t v = 2166136261u; int st = en_line_init((en_line*)m, NULL, 48000.0f);
    for (int r = 0; r < 3; r++) { st += en_line_process((en_line*)m, x, y, 512); v = h(v); if (r == 1) en_line_reset((en_line*)m); } printf("line %d %08x\n", st, v); }
  for (int r = 0; r < 3; r++) {
    { int st = en_same_init((en_same*)one, NULL, 48000.0f); st += en_same_process((en_same*)one, x, y, 512); printf("reuse same %d %08x\n", st, h(7)); }
    { int st = en_sizes_init((en_sizes*)one, NULL, 48000.0f); st += en_sizes_process((en_sizes*)one, x, y, 512); printf("reuse sizes %d %08x\n", st, h(7)); }
    { int st = en_arr_init((en_arr*)one, NULL, 48000.0f); st += en_arr_process((en_arr*)one, x, y, 512); printf("reuse arr %d %08x\n", st, h(7)); }
    { int st = en_swap_init((en_swap*)one, NULL, 48000.0f); st += en_swap_process((en_swap*)one, x, y, 512); printf("reuse swap %d %08x\n", st, h(7)); }
    { int st = en_line_init((en_line*)one, NULL, 48000.0f); st += en_line_process((en_line*)one, x, y, 512); printf("reuse line %d %08x\n", st, h(7)); }
  }
  return 0; }
