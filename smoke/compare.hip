// One wave per case. Restrict EXEC inside the asm, capture both masks, then
// restore the original EXEC before any compiler-generated instructions.
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#define HIP(call) do { hipError_t e=(call); if(e!=hipSuccess){std::fprintf(stderr,"%s: %s\n",#call,hipGetErrorString(e));std::exit(2);} } while(0)
struct Input { uint64_t op,mask; struct {uint64_t a,b;} lane[64]; };
struct Masks { uint64_t cmp,exec,cc; };
#define TEST(inst,A,B) asm volatile("s_mov_b64 %0, exec\n\ts_mov_b64 vcc, -1\n\ts_mov_b64 exec, %6\n\ts_nop 3\n\t" inst "\n\ts_nop 3\n\t" GET_MASK "s_mov_b64 %3,vcc\n\ts_mov_b64 %2, exec\n\ts_mov_b64 exec, %0\n\ts_nop 3" : "=&s"(saved),"=&s"(cmp),"=&s"(ex),"=&s"(cc) : "v"(A(pair.a)),"v"(B(pair.b)),"s"(mask) : "vcc","scc","memory")
__global__ void probe(Input const* in, Masks* out){
    auto &row=in[blockIdx.x]; auto mask=row.mask; auto pair=row.lane[threadIdx.x];
    uint64_t saved,cmp,ex,cc;
    switch(row.op){
#include "cases.inc"
    default: return;
    }
    if(threadIdx.x==0) out[blockIdx.x]={cmp,ex,cc};
}
int main(){
    int n; HIP(hipGetDeviceCount(&n)); if(n!=1) return 2;
    std::vector<Input> host; Input item;
    while(std::fread(&item,sizeof(item),1,stdin)==1) host.push_back(item);
    if(host.size()!=NUM_CASES || std::ferror(stdin)) return 2;
    std::vector<Masks> results(host.size()); Input* in; Masks* out;
    HIP(hipMalloc(&in,host.size()*sizeof(Input))); HIP(hipMalloc(&out,host.size()*sizeof(Masks)));
    HIP(hipMemcpy(in,host.data(),host.size()*sizeof(Input),hipMemcpyHostToDevice));
    probe<<<host.size(),64>>>(in,out); HIP(hipGetLastError());
    HIP(hipMemcpy(results.data(),out,host.size()*sizeof(Masks),hipMemcpyDeviceToHost));
    for(size_t i=0;i<host.size();++i){ if(results[i].cc!=(IMPLIED_VCC?results[i].cmp:UINT64_MAX)) return 3; std::printf("%llu\t%llu\t%llu\t%llu\n",(unsigned long long)host[i].op,(unsigned long long)host[i].mask,(unsigned long long)results[i].cmp,(unsigned long long)results[i].exec); }
    HIP(hipFree(out)); HIP(hipFree(in));
}
