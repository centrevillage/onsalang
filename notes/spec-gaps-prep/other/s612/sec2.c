typedef struct { float a[8]; } arr8;
int counter = 1;
__attribute__((section(".data"))) static arr8 E = {{0,1,2,3,4,5,6,7}};
float fe(unsigned i){counter++; return E.a[i&7];}
