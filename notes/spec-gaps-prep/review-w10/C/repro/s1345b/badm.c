/* a libm that differs from Annex F in the fdlibm 5.3 way plus log(0) = -HUGE (the old SVID mode) */
#include <float.h>
double pow(double x, double y) { (void)x; (void)y; return 42.0; }
double log(double x) { (void)x; return -DBL_MAX; }
double sin(double x) { (void)x; return 42.0; }
