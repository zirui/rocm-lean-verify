#include <hip/hip_runtime.h>

// One full wave: 64 packed 8-byte fragments for A, followed by 64 for B.
using I32x4 = int __attribute__((ext_vector_type(4)));
extern "C" __global__ void mfma(const long long *input, I32x4 *out) {
    unsigned i = threadIdx.x;
    out[i] = __builtin_amdgcn_mfma_i32_16x16x32_i8(input[i], input[64+i], I32x4{}, 0, 0, 0);
}
