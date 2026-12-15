// Call the production MXFP8 launcher, including scale preshuffle. All ones => C[i,j] = K.
#include "primus_turbo/gemm.h"
#include <cstdio>
#include <cstdlib>
#include <strings.h>
using namespace primus_turbo;
#define HIP(x) do { auto e=(x); if(e!=hipSuccess) { std::fprintf(stderr,"%s: %s\n",#x,hipGetErrorString(e)); std::exit(2); } } while(0)

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    int count; char bus[32]; HIP(hipGetDeviceCount(&count)); HIP(hipDeviceGetPCIBusId(bus,sizeof bus,0));
    if (count!=1 || strcasecmp(bus,argv[1]) || !is_gfx950()) return 2;
    int m=std::atoi(argv[2]), n=std::atoi(argv[3]), k=std::atoi(argv[4]);
    if (m<=0 || n<=0 || k<384 || m%16 || n%16 || k%128) return 2;
    auto alloc=[](size_t bytes,int value) { void *p; HIP(hipMalloc(&p,bytes)); HIP(hipMemset(p,value,bytes)); return p; };
    size_t ak=size_t(m)*k, bk=size_t(n)*k, ck=size_t(m)*n;
    auto *a=(dtype::float8_e4m3*)alloc(ak,0x38), *b=(dtype::float8_e4m3*)alloc(bk,0x38);
    auto *as=(dtype::float8_e8m0*)alloc(ak/32,127), *bs=(dtype::float8_e8m0*)alloc(bk/32,127);
    auto *c=(dtype::float16*)alloc(ck*2,0xff);
    auto ws=turbo_gemm_mxfp8_workspace_size(m,n,k);
    turbo_gemm_mxfp8_impl(a,b,as,bs,c,m,n,k,alloc(ws,0),ws,nullptr);
    std::vector<dtype::float16> out(ck); HIP(hipMemcpy(out.data(),c,ck*2,hipMemcpyDeviceToHost));
    size_t bad=0, first=ck, last=0;
    for(size_t i=0;i<ck;++i) if(float(out[i])!=k) { if(!bad) first=i; last=i; ++bad; }
    std::printf("M=%d N=%d K=%d mismatch=%zu/%zu first=%zu last=%zu C[0]=%g expected=%d\n",m,n,k,bad,ck,first,last,float(out[0]),k);
    return bad!=0;
}
