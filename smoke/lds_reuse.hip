// Two waves repeatedly exchange slots. Only a scratch ELF's middle barrier
// is replaced with a nop for the negative control (never dispatch that in training).
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#define HIP(c) do { auto e=(c); if (e!=hipSuccess) {std::fprintf(stderr,"%s: %s\n",#c,hipGetErrorString(e)); std::exit(2);} } while(0)

extern "C" __global__ __launch_bounds__(128) void reuse(unsigned *out) {
    __shared__ unsigned slot[128];
    unsigned t=threadIdx.x, count=0;
    auto put=(unsigned)(uintptr_t)&slot[t], get=(unsigned)(uintptr_t)&slot[t^64];
    asm volatile("ds_write_b32 %0, %1\n s_waitcnt lgkmcnt(0)\n s_barrier" :: "v"(put),"v"(1u):"memory");
    #pragma clang loop unroll(disable)
    for (unsigned k=1;k<=32;k++) {
        if (t>=64) asm volatile("s_sleep 8" ::: "memory");
        unsigned got;
        asm volatile("ds_read_b32 %0, %1\n s_waitcnt lgkmcnt(0)\n s_barrier\n"
                     "ds_write_b32 %2, %3\n s_waitcnt lgkmcnt(0)\n s_barrier"
                     : "=&v"(got) : "v"(get), "v"(put),"v"(k+1) : "memory");
        count += got != k;
    }
    out[blockIdx.x*128+t]=count;
}

int main(int argc,char **argv) {
    if(argc!=3) return 2;
    int n; char pci[32]; hipDeviceProp_t p{};
    HIP(hipGetDeviceCount(&n)); HIP(hipDeviceGetPCIBusId(pci,sizeof pci,0)); HIP(hipGetDeviceProperties(&p,0));
    if(n!=1 || std::strcmp(pci,argv[2]) || std::strncmp(p.gcnArchName,"gfx950",6)) return 2;
    hipModule_t mod; hipFunction_t fn;
    HIP(hipModuleLoad(&mod,argv[1])); HIP(hipModuleGetFunction(&fn,mod,"reuse"));
    unsigned *d, h[64*128]; HIP(hipMalloc(&d,sizeof h)); HIP(hipMemset(d,0xff,sizeof h));
    void *args[]={&d}; HIP(hipModuleLaunchKernel(fn,64,1,1,128,1,1,0,nullptr,args,nullptr));
    HIP(hipMemcpy(h,d,sizeof h,hipMemcpyDeviceToHost));
    unsigned misses[2]={}; for(unsigned i=0;i<64*128;i++) {
        if(h[i]>32) return 2;
        misses[i/64%2]+=h[i];
    }
    std::printf("file=%s pci=%s reads=%u stale-or-next(wave0,wave1)=%u,%u\n",argv[1],pci,64*128*32,misses[0],misses[1]);
    return misses[0]+misses[1]!=0;
}
