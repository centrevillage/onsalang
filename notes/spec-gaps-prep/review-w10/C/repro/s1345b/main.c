#include <stdio.h>
#include <math.h>
#include "target/c/x_x.h"
int main(void) { printf("pow(1,NaN)=%a log(0)=%a sin(0)+1=%a pow(1,y=NaN)=%a\n", x_k1(), x_k2(), x_k3(), x_k4(NAN)); return 0; }
