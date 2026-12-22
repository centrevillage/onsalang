#include <math.h>
#define SM(f) float soft_##f(float);
SM(expf) SM(exp2f) SM(sinf) SM(cosf) SM(tanf) SM(tanhf) SM(logf)
float soft_powf(float, float);
#define expf soft_expf
#define exp2f soft_exp2f
#define sinf soft_sinf
#define cosf soft_cosf
#define tanf soft_tanf
#define tanhf soft_tanhf
#define logf soft_logf
#define powf soft_powf
