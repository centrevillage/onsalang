/* S-1608 の直した式: 上の端は最後の段、F64、t=0/1 は端の値、段に寄せる所は onsa__snap と同じ */
#include <math.h>
#include <stdio.h>
#include <stdint.h>
typedef struct { double min,max,step; int isf32; } P;
static double snap(P p,double x){ double n=floor((p.max-p.min)/p.step+1e-9); double q=(x-p.min)/p.step; double lo=floor(q); double k=fmin(n,lo+(q-lo>=0.5)); if(k<0)k=0; double v=p.min+k*p.step; return p.isf32?(double)(float)v:v; }
static double from(P p,double t){ double a=p.min,b=snap(p,p.max); if(!(t>0))return snap(p,a); if(t>=1)return b; double x=a+t*(b-a); return snap(p,x);}
int main(void){
  P c[]={{0,127,10,0},{0,109,10,0},{20,20000,100,1},{0,19.9,5,1},{1,16,2,0},{0,1,0.1,1},{-60,12,0.1,1},{0,16777216,1,1},{0,1000000,1,1},{0,16383,1,1},{-24,24,1,1},{0,1,0.001,1}};
  for(unsigned i=0;i<sizeof c/sizeof*c;i++){ P p=c[i]; double n=floor((p.max-p.min)/p.step+1e-9); long bad=0,badf=0,old=0;
    for(double k=0;k<=n;k++){ double want=snap(p,p.min+k*p.step); if(from(p,k/n)!=want)bad++; if(from(p,(double)(float)(k/n))!=want)badf++;
      double x=p.min+(k/n)*(p.max-p.min); if(snap(p,x)!=want)old++; }
    printf("min %g max %g step %g: intervals %.0f, last-step end: %ld (f32 t: %ld), max end: %ld\n",p.min,p.max,p.step,n,bad,badf,old);
  }
  /* 連続の linear: 0.0 が戻るか（同じ t なら値を変えない規則の前） */
  long z=0; for(int a=1;a<=100;a++)for(int b=1;b<=100;b++){ double t=(0.0-(-a))/(double)(b+a); double x=-a+t*(a+b); if((float)x!=0.0f)z++; } printf("0.0 does not return: %ld of 10000\n",z);
  return 0; }
