/* The plain build in blocks of 128 against the kept build one frame at a time; reads every kept value. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <dlfcn.h>
#include "vh_voice.h"
typedef int (*I)(void*,void*,float); typedef int (*P)(void*,const vh_voice_params*,float*,uint32_t); typedef void (*D)(vh_voice_params*);
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
int main(void){ enum{N=128*375}; static float a[N],b[N]; static double sum[64]; void*h[2]={dlopen("./plain.so",RTLD_NOW),dlopen("./tap.so",RTLD_NOW)}; vh_voice_params p; ((D)dlsym(h[0],"vh_voice_params_default"))(&p);
 _Alignas(64) char s[4096],t[4096]; ((I)dlsym(h[0],"vh_voice_init"))(s,0,48000); ((I)dlsym(h[1],"vh_voice_init"))(t,0,48000); P f=(P)dlsym(h[0],"vh_voice_process"),g=(P)dlsym(h[1],"vh_voice_process");
 for(int k=0;k<N;k+=128) f(s,k?0:&p,a+k,128); int off[64],n=0; FILE*o=fopen("off.txt","r"); while(fscanf(o,"%d",&off[n])==1)n++;
 double t0=now(); for(int k=0;k<N;k++){ g(t,k?0:&p,b+k,1); for(int i=0;i<n;i++){float x;memcpy(&x,t+off[i],4);sum[i]+=x*x;} } double t1=now();
 printf("same output: %s, %d values, %.1f ns/sample\n",memcmp(a,b,sizeof a)?"NO":"yes",n,(t1-t0)/N); return 0; }
