// Exercise the pinned contiguous FP4 launch; compare the first output tile as raw bytes.
#include "primus_turbo/shuffle.h"
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <strings.h>

#define HIP(x) do { auto e=(x); if (e!=hipSuccess) { std::fprintf(stderr,"%s: %s\n",#x,hipGetErrorString(e)); std::exit(2); } } while(0)

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int count; char bus[32]; HIP(hipGetDeviceCount(&count));
    if (count != 1) return 2;
    HIP(hipDeviceGetPCIBusId(bus,sizeof bus,0));
    if (strcasecmp(bus,argv[1]) || !primus_turbo::is_gfx950()) return 2;
    const size_t n = std::strtoull(argv[2],nullptr,10);
    if (n != 32 && n != (1ULL<<32)+32) return 2;
    const size_t bytes = 16*n;
    size_t free,total; HIP(hipMemGetInfo(&free,&total));
    if (free < 2*bytes+(16ULL<<30)) return 2;
    unsigned char *x,*y; HIP(hipMalloc(&x,bytes)); HIP(hipMalloc(&y,bytes));
    HIP(hipMemset(x,0,bytes)); HIP(hipMemset(y,0xff,bytes));
    unsigned char expected[512], got[512];
    for (int row=0; row<16; ++row) {
        unsigned char input[32];
        for (int col=0; col<32; ++col) {
            input[col]=1+(row*13+col)%250;
            expected[(col/16*16+row)*16+col%16]=input[col];
        }
        HIP(hipMemcpy(x+row*n,input,32,hipMemcpyHostToDevice));
    }
    using T = primus_turbo::dtype::float4x2_e2m1;
    primus_turbo::shuffle_weight((T*)x,(T*)y,16,16,16,n,nullptr);
    HIP(hipGetLastError()); HIP(hipMemcpy(got,y,sizeof got,hipMemcpyDeviceToHost));
    unsigned bad=0; for (int i=0;i<512;++i) bad+=(expected[i]!=got[i]);
    std::printf("BDF=%s M=16 packed_N=%zu first_tile_mismatch=%u/512 y[16]=%u expected=%u\n",
                bus,n,bad,got[16],expected[16]);
    HIP(hipFree(y)); HIP(hipFree(x)); return bad!=0;
}
