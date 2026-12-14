typedef struct { float a[8]; } arr8;
int counter = 1;
__attribute__((section(".data"))) static const arr8 F = {{0,1,2,3,4,5,6,7}};
float ff(unsigned i){counter++; return F.a[i&7];}
