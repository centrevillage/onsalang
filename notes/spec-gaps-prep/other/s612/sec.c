typedef struct { float a[8]; } arr8;
static const arr8 A = {{0,1,2,3,4,5,6,7}};                 /* (a) const: .rodata */
static arr8 B = {{0,1,2,3,4,5,6,7}};                       /* (b) non-const, never written */
__attribute__((section(".data.onsa_rc"))) static const arr8 C = {{0,1,2,3,4,5,6,7}}; /* (c) const + section */
__attribute__((section(".data.onsa_ram"))) static arr8 D = {{0,1,2,3,4,5,6,7}};       /* (d) non-const + section */
float fa(unsigned i){return A.a[i&7];}
float fb(unsigned i){return B.a[i&7];}
float fc(unsigned i){return C.a[i&7];}
float fd(unsigned i){return D.a[i&7];}
float k(void){return A.a[3]+B.a[3]+C.a[3]+D.a[3];}
