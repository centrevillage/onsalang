#include <stdio.h>
#include <math.h>
#include "q_kah.h"
int main(void) { static float x[100000]; for (int i = 0; i < 100000; i++) x[i] = 0.1f; double w = 100000 * (double)0.1f; float a, b, c; q_kahan_strict(x, 100000, &a); q_kahan_relaxed(x, 100000, &b); q_naive_strict(x, 100000, &c); printf("誤差: kahan strict %.1e relaxed %.1e / 素の和 %.1e\n", a - w, b - w, c - w); }
