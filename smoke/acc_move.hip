// Test retired transfers between the two logical banks. No MFMA is in flight.
#include <hip/hip_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#define HIP(x) do { auto e=(x); if(e!=hipSuccess){std::fprintf(stderr,"%s: %s\n",#x,hipGetErrorString(e));std::exit(2);} } while(0)
struct Values { unsigned v,a,b; };
__global__ void moves(uint64_t mask, Values *out){
    unsigned x=0x71230000u+threadIdx.x, v=0xabc00000u+threadIdx.x, a,b;
    uint64_t saved;
    asm volatile("v_accvgpr_write_b32 a3,-1\n\tv_accvgpr_write_b32 a6,0\n\ts_nop 7\n\t"
        "s_and_saveexec_b64 %3,%5\n\ts_nop 7\n\tv_accvgpr_write_b32 a3,%4\n\ts_nop 7\n\t"
        "v_accvgpr_mov_b32 a6,a3\n\ts_nop 7\n\tv_accvgpr_read_b32 %0,a6\n\t"
        "s_mov_b64 exec,%3\n\ts_nop 7\n\tv_accvgpr_read_b32 %1,a3\n\tv_accvgpr_read_b32 %2,a6"
        : "+&v"(v),"=&v"(a),"=&v"(b),"=&s"(saved) : "v"(x),"s"(mask) : "a3","a6","scc","memory");
    out[threadIdx.x]={v,a,b};
}
int main(){
    int n; HIP(hipGetDeviceCount(&n)); if(n!=1) return 2;
    Values *out,host[64]; HIP(hipMalloc(&out,sizeof(host)));
    for(uint64_t mask : {uint64_t(0),uint64_t(-1),uint64_t(0x8000000000000001ull),uint64_t(0x55aaaa5533cccc33ull)}){
        moves<<<1,64>>>(mask,out); HIP(hipGetLastError()); HIP(hipMemcpy(host,out,sizeof(host),hipMemcpyDeviceToHost));
        for(unsigned i=0;i<64;++i){auto p=host[i]; bool on=mask>>i&1; unsigned x=0x71230000u+i;
            std::printf("%llu\t%u\t%u\t%u\t%u\n",(unsigned long long)mask,i,p.v,p.a,p.b);
            if(p.v!=(on?x:0xabc00000u+i)||p.a!=(on?x:0xffffffffu)||p.b!=(on?x:0)) return 1;
        }
    }
    HIP(hipFree(out));
}
