/* restrict probe: times the tract part of sing.kl and the whole voice for one hand variant.
 * Build: cc -std=c11 -O2 -ffp-contract=off -fno-fast-math -I<gen>/target/host -DVARIANT='"sing_X.c"' bench.c -lm */
#define _POSIX_C_SOURCE 199309L
#include <time.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef NOINLINE_TRACT
#define TRACT_ATTR static __attribute__((noinline)) ONSA_UNUSED
#endif
#include VARIANT
#ifndef REPS
#define REPS 15
#endif
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
static int cmp(const void*a,const void*b){double x=*(const double*)a,y=*(const double*)b;return (x>y)-(x<y);}
static double median(double*v,int n){qsort(v,n,sizeof*v,cmp);return v[n/2];}
enum{NS=48000*10, BLK=64};
static float gsig[1024];
static float buf[BLK];
int main(int argc, char** argv){
  for(int i=0;i<1024;i++) gsig[i]=sinf(i*0.06f);
  sing_kl st; sing_kl_params p; sing_kl_params_default(&p);
  /* checksum: 2 s from a fresh instance, vowel moved every 0.5 s */
  sing_kl_init(&st,NULL,48000.0f);
  unsigned long long h=1469598103934665603ull;
  for(int b=0;b<96000/BLK;b++){ p.tongue_index=12.9f+ (float)((b*BLK/24000)%4)*3.0f; p.tongue_diam=2.43f+0.2f*(float)((b*BLK/24000)%3);
    sing_kl_process(&st,&p,buf,BLK);
    for(int i=0;i<BLK;i++){unsigned u; memcpy(&u,&buf[i],4); h=(h^u)*1099511628211ull;} }
  printf("checksum %016llx\n",h);
  if(argc>1){ /* icount mode: only the tract loop, for callgrind --toggle-collect=bench_tract */
    sing_kl_params_default(&p); sing_kl_init(&st,NULL,48000.0f); sing_kl_process(&st,&p,buf,BLK);
    int n=atoi(argv[1]); volatile float a2=0; for(int s=0;s<n;s++) a2+=bench_tract(&st,gsig[s&1023]); return 0; }
  sing_kl_params_default(&p);
  sing_kl_init(&st,NULL,48000.0f); sing_kl_process(&st,&p,buf,BLK); /* runs ctl: k is set */
  volatile float acc=0; double tt[REPS], tv[REPS];
  for(int rep=0;rep<REPS;rep++){
    double t0=now();
    for(int s=0;s<NS;s++) acc+=bench_tract(&st,gsig[s&1023]);
    tt[rep]=(now()-t0)/NS*1e9;
    t0=now();
    for(int s=0;s<NS;s+=BLK){ sing_kl_process(&st,&p,buf,BLK); acc+=buf[0]; }
    tv[rep]=(now()-t0)/NS*1e9;
  }
  double mt=median(tt,REPS), mv=median(tv,REPS);
  printf("tract %.1f\nvoice %.1f\ntract_min %.1f\nvoice_min %.1f\n",mt,mv,tt[0],tv[0]);
  return 0;}
