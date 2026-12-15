// S-579 probe (2026-12-15): the ends of the three forms, case by case.
// gcc -std=c11 -O2 -ffp-contract=off -fno-fast-math ends.c
#include <stdio.h>
static float fa(float x, float p, float a) { return x + a * (p - x); }
static float fb(float x, float p, float a) { float g = 1.0f - a; return p + g * (x - p); }
static float fc(float x, float p, float a) { float g = 1.0f - a; return a * p + g * x; }
int main(void) {
  float xs[] = {1.0f, 0.1f, 1.0e7f, 3.0e38f};
  float ps[] = {1.0e8f, 0.7f, 0.3f, -3.0e38f};
  for (int k = 0; k < 4; k++) {
    printf("x=%-8g p=%-10g | a=0: A %-12.9g B %-12.9g C %-12.9g | a=1: A %-12.9g B %-12.9g C %-12.9g\n", xs[k], ps[k],
           fa(xs[k], ps[k], 0.0f), fb(xs[k], ps[k], 0.0f), fc(xs[k], ps[k], 0.0f), fa(xs[k], ps[k], 1.0f),
           fb(xs[k], ps[k], 1.0f), fc(xs[k], ps[k], 1.0f));
  }
  return 0;
}
