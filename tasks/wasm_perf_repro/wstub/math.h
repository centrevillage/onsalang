#pragma once
#define NAN __builtin_nanf("")
#define INFINITY __builtin_inff()
#define isnan(x) __builtin_isnan(x)
#define isinf(x) __builtin_isinf(x)
#define isfinite(x) __builtin_isfinite(x)
#define signbit(x) __builtin_signbit(x)
#define floorf __builtin_floorf
#define ceilf __builtin_ceilf
#define truncf __builtin_truncf
#define rintf __builtin_rintf
#define nearbyintf __builtin_nearbyintf
#define sqrtf __builtin_sqrtf
#define fabsf __builtin_fabsf
#define copysignf __builtin_copysignf
#define floor __builtin_floor
#define ceil __builtin_ceil
#define trunc __builtin_trunc
#define rint __builtin_rint
#define sqrt __builtin_sqrt
#define fabs __builtin_fabs
#define copysign __builtin_copysign
float expf(float), exp2f(float), sinf(float), cosf(float), tanf(float), tanhf(float), logf(float), powf(float, float), fmodf(float, float);
double fmod(double, double), exp(double), exp2(double), sin(double), cos(double), tan(double), tanh(double), log(double), log2(double), pow(double,double);
float log2f(float);
