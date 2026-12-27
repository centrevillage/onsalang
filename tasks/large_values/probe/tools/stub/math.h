#pragma once
#define NAN __builtin_nanf("")
#define INFINITY __builtin_inff()
#define isnan(x) __builtin_isnan(x)
#define isfinite(x) __builtin_isfinite(x)
#define signbit(x) __builtin_signbit(x)
float fabsf(float);double fabs(double);float sqrtf(float);double sqrt(double);float floorf(float);double floor(double);float ceilf(float);double ceil(double);float truncf(float);double trunc(double);float rintf(float);double rint(double);float fmodf(float,float);double fmod(double,double);float copysignf(float,float);double copysign(double,double);
#define D(n) float n##f(float); double n(double);
D(sin) D(cos) D(tan) D(asin) D(acos) D(atan) D(sinh) D(cosh) D(tanh) D(exp) D(exp2) D(expm1) D(log) D(log2) D(log10) D(log1p) D(cbrt) D(round)
#undef D
float powf(float,float);double pow(double,double);float atan2f(float,float);double atan2(double,double);float hypotf(float,float);double hypot(double,double);float fminf(float,float);float fmaxf(float,float);float ldexpf(float,int);double ldexp(double,int);
