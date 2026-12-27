#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
static long n; static void*(*m)(size_t);
void*malloc(size_t s){ if(!m) m=dlsym(RTLD_NEXT,"malloc"); if(s==1048576) __atomic_add_fetch(&n,1,0); return m(s);}
__attribute__((destructor)) static void d(){ fprintf(stderr,"mallocs of 1 MiB: %ld\n",n);}
