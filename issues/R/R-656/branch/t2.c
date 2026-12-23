#define _POSIX_C_SOURCE 200809L
#include "r_ring.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
int main(){ void*m=aligned_alloc(64,(R_TWO_TAPS_IF_SIZE+63)/64*64); r_two_taps_if*s=m; r_two_taps_if_init(s,NULL,48000);
 enum{N=4096}; static float x[N],y[N]; x[0]=1; const float*i[1]={x}; float*o[1]={y};
 struct timespec a,b; clock_gettime(CLOCK_MONOTONIC,&a); r_two_taps_if_process(s,i[0],o[0],N); clock_gettime(CLOCK_MONOTONIC,&b);
 printf("ns/sample %.1f y1000=%f\n",((b.tv_sec-a.tv_sec)*1e9+(b.tv_nsec-a.tv_nsec))/N,y[999]);}
