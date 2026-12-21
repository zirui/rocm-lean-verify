#include <hip/hip_runtime.h>

template<bool Swap> __device__ __forceinline__ void tile(const uint4 *x, uint4 *y) {
    __shared__ uint4 s[128];
    unsigned t = threadIdx.x;
    s[t] = x[Swap ? (t ^ 64) : t];
    __syncthreads();
    y[t] = s[Swap ? (t ^ 64) : (8*(t%16) + t/16)];
}
extern "C" __global__ __launch_bounds__(128) void exchange2(const uint4 *x, uint4 *y) { tile<true>(x, y); }
extern "C" __global__ __launch_bounds__(128) void transpose2(const uint4 *x, uint4 *y) { tile<false>(x, y); }
