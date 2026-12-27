#include "fm_forms.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define N 256
static float x[N],y[N];
#define T(U,f) { fm_##f* s=aligned_alloc(64,(FM_##U##_SIZE+127)/64*64); fm_##f##_init(s,NULL,48000.f); double best=1e18; for(int r=0;r<9;r++){double a=now(); fm_##f##_process(s,x,y,N); double e=now()-a; if(e<best)best=e;} printf("%-16s %9.1f ns/sample  size %d\n",#f,best/N,FM_##U##_SIZE); free(s);}
int main(void){for(int i=0;i<N;i++)x[i]=(float)((i*7919)%2001-1000)/1000.f; T(B_READ_AFTER,b_read_after) T(B_TWO_LINES,b_two_lines) T(C_WORK_SAMPLE,c_work_sample) T(C_TWO_STEPS,c_two_steps) T(C_SHIFT,c_shift)}
