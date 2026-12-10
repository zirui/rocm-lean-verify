#include <hip/hip_runtime.h>

// Exchange the two 16-word fragments in each 32-word row of a tile.
extern "C" __global__ void tile(const unsigned *input, unsigned *output) {
    unsigned i = threadIdx.x;
    output[i] = input[i ^ 16];
}
