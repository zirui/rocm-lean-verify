// Isolated full-wave control: one b128 put and one b128 get. No LDS spill table.
#include <hip/hip_runtime.h>
#include <cstdio>
#include <strings.h>

template<bool Swizzle, bool Gather> __global__ void fragment_banks(uint4 *out) {
    using Packet = unsigned __attribute__((ext_vector_type(4)));
    __shared__ Packet tile[64];
    unsigned l = threadIdx.x, put = l, get = Gather ? 4*(l%16) + l/16 : l;
    if (Swizzle) { put ^= put >> 4; get ^= get >> 4; }
    tile[put] = Packet{l, l+64, l+128, l+192};
    asm volatile("" ::: "memory");
    __syncthreads();
    Packet v = tile[get];
    out[l] = make_uint4(v.x, v.y, v.z, v.w);
}

int main(int argc, char **argv) {
    int n; char pci[32]; hipDeviceProp_t p{};
    if (argc != 2 || hipGetDeviceCount(&n) || n != 1 || hipGetDeviceProperties(&p, 0) ||
        p.major != 9 || p.minor != 5 || hipDeviceGetPCIBusId(pci, sizeof pci, 0) || strcasecmp(argv[1], pci)) return 2;
    uint4 *device, out[64];
    if (hipMalloc(&device, sizeof out) != hipSuccess) return 1;
    for (int mode = 0; mode < 3; ++mode) {
        if (hipMemset(device, 0, sizeof out) != hipSuccess) return 1;
        if (mode == 0) fragment_banks<false,false><<<1,64>>>(device);
        if (mode == 1) fragment_banks<false,true><<<1,64>>>(device);
        if (mode == 2) fragment_banks<true,true><<<1,64>>>(device);
        if (hipGetLastError() || hipMemcpy(out, device, sizeof out, hipMemcpyDeviceToHost)) return 1;
        for (unsigned l = 0; l < 64; ++l) {
            unsigned v = mode ? 4*(l%16)+l/16 : l;
            if (out[l].x != v || out[l].y != v+64 || out[l].z != v+128 || out[l].w != v+192) return 1;
        }
        std::printf("PASS fragment gather=%d swizzle=%d\n", mode != 0, mode == 2);
    }
}
