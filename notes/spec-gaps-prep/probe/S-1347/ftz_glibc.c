/* glibc's libm on x86-64 with the MXCSR FTZ and DAZ bits set (what strict-ftz sets at an export
   entry, spec §15.5), for subnormal arguments; and the value (b2) would give (DAZ the argument). */
#include <math.h>
#include <stdio.h>
#include <xmmintrin.h>
#include <pmmintrin.h>

static void show(const char *name, double strict, double ftz, double b2) {
  printf("%-22s strict %-24a under FTZ+DAZ %-24a (b2) %a\n", name, strict, ftz, b2);
}
int main(void) {
  volatile double sd = 0x1p-1060, half = 0.5, big = -745.0, two = 2.0;
  volatile float sf = 0x1p-140f, halff = 0.5f;
  double r[8]; float rf[3];
  r[0] = log(sd); r[1] = pow(sd, half); r[2] = sin(sd); r[3] = tanh(sd); r[4] = exp(big); r[5] = log2(sd); r[6] = cos(sd); r[7] = pow(two, -1060.0);
  rf[0] = logf(sf); rf[1] = powf(sf, halff); rf[2] = sinf(sf);
  _MM_SET_FLUSH_ZERO_MODE(_MM_FLUSH_ZERO_ON);
  _MM_SET_DENORMALS_ZERO_MODE(_MM_DENORMALS_ZERO_ON);
  double q[8]; float qf[3];
  q[0] = log(sd); q[1] = pow(sd, half); q[2] = sin(sd); q[3] = tanh(sd); q[4] = exp(big); q[5] = log2(sd); q[6] = cos(sd); q[7] = pow(two, -1060.0);
  qf[0] = logf(sf); qf[1] = powf(sf, halff); qf[2] = sinf(sf);
  _MM_SET_FLUSH_ZERO_MODE(_MM_FLUSH_ZERO_OFF);
  _MM_SET_DENORMALS_ZERO_MODE(_MM_DENORMALS_ZERO_OFF);
  show("log(2^-1060)", r[0], q[0], -INFINITY);
  show("log2(2^-1060)", r[5], q[5], -INFINITY);
  show("pow(2^-1060, 0.5)", r[1], q[1], 0.0);
  show("sin(2^-1060)", r[2], q[2], 0.0);
  show("tanh(2^-1060)", r[3], q[3], 0.0);
  show("cos(2^-1060)", r[6], q[6], 1.0);
  show("exp(-745)", r[4], q[4], 0.0);
  show("pow(2, -1060)", r[7], q[7], 0.0);
  show("logf(2^-140)", rf[0], qf[0], -INFINITY);
  show("powf(2^-140, 0.5)", rf[1], qf[1], 0.0);
  show("sinf(2^-140)", rf[2], qf[2], 0.0);
  return 0;
}
