#include <stdio.h>
#include <stdlib.h>
#include "pn_panics.h"
#define RUN(f,U,call) { void*s=calloc(1,U##_SIZE+64); int a=pn_##f##_init(s,0,48000.f); int b=-9,c=-9; float in[4]={0.1f,0.2f,0.95f,0.1f},out[4]={7,7,7,7}; b=call; printf(#f " init=%d process=%d out=%g %g %g %g\n",a,b,out[0],out[1],out[2],out[3]); (void)c; }
int main(void){
#ifdef P15
RUN(p1_always,PN_P1_ALWAYS,pn_p1_always_process(s,in,out,4))
RUN(p5_under,PN_P5_UNDER,pn_p5_under_process(s,in,out,4))
#endif
RUN(p2_guarded,PN_P2_GUARDED,pn_p2_guarded_process(s,in,out,4))
RUN(p3_late,PN_P3_LATE,pn_p3_late_process(s,in,out,4))
pn_p4_param_params p={0.f}; RUN(p4_param,PN_P4_PARAM,pn_p4_param_process(s,&p,in,out,4))
p.k=1.f; RUN(p4_param,PN_P4_PARAM,pn_p4_param_process(s,&p,in,out,4))
}
