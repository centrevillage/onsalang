// One record per call, followed by the state after each successful frame.
#include <stdio.h>
#include <stdlib.h>
#include <stdbool.h>
#include "headers.h"

static void status(int rc) {
    unsigned char code = (unsigned char)rc;
    fwrite(&code, 1, 1, stdout);
    if (rc) exit(3);
}

int main(void) {
