#pragma once
typedef int fenv_t;
#define FE_TONEAREST 0
#define feholdexcept(x) ((void)(x), 0)
#define fegetround() 0
#define fesetround(x) 0
#define fesetenv(x) ((void)(x), 0)
