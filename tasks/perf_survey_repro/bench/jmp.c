#include <setjmp.h>
#include <fenv.h>
#include <stdio.h>
#include <time.h>
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static jmp_buf jb; static sigjmp_buf sjb;
volatile int sink;
int main(void){
  const int N=2000000; double t0,t1; fenv_t e;
  t0=now(); for(int i=0;i<N;i++){ if(setjmp(jb)) sink++; } t1=now(); printf("setjmp      %.1f ns\n",(t1-t0)/N);
  t0=now(); for(int i=0;i<N;i++){ if(_setjmp(jb)) sink++; } t1=now(); printf("_setjmp     %.1f ns\n",(t1-t0)/N);
  t0=now(); for(int i=0;i<N;i++){ if(sigsetjmp(sjb,0)) sink++; } t1=now(); printf("sigsetjmp0  %.1f ns\n",(t1-t0)/N);
  t0=now(); for(int i=0;i<N;i++){ fegetenv(&e); fesetenv(&e); } t1=now(); printf("fegetenv+fesetenv %.1f ns\n",(t1-t0)/N);
  return 0;
}
