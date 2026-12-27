#include <stdio.h>
#include <math.h>
#include "e_sem.h"
int main(void) { float x[64], o, p; for (int i = 0; i < 64; i++) x[i] = 1.0f + i % 3;
  e_back(x, 64, 1e8f, &o); e_back_strict(x, 64, 1e8f, &p); printf("back %g strict %g (simplified would be %g) ", o, p, 1.0 * 22 + 2 * 21 + 3 * 21);
  x[40] = NAN; e_total(x, 64, &o); printf("nan %d ", isnan(o)); x[40] = INFINITY; e_total(x, 64, &o); printf("inf %g ", o); x[50] = -INFINITY; e_total(x, 64, &o); printf("inf-inf %d ", isnan(o));
  for (int i = 0; i < 64; i++) x[i] = i < 32 ? 1 : -1; e_peak(x, 64, &o); printf("peak %g\n", o); }
