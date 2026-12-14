typedef struct { float a[8]; } arr8;
__attribute__((section(".data.onsa_ram"))) static const arr8 C = {{0,1,2,3,4,5,6,7}};
__attribute__((section(".data.onsa_ram"))) static arr8 D = {{0,1,2,3,4,5,6,7}};
float fc(unsigned i){return C.a[i&7];}
float fd(unsigned i){D.a[0]+=1; return D.a[i&7];}
