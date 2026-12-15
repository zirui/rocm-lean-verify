// One real HipKittens causal forward TU per binary (-DDIM=64 or 128).
// Q=K=0 gives an independently calculable prefix mean and log(prefix length).
#include "primus_turbo/hipkittens/attention.h"
#include <cmath>
#include <cstdio>
#include <strings.h>
using namespace primus_turbo::hipkittens;
#define HIP(x) do { if ((x)!=hipSuccess) return 2; } while (0)
int main(int argc,char **argv) {
    int count; char pci[32]; HIP(hipGetDeviceCount(&count)); HIP(hipDeviceGetPCIBusId(pci,sizeof pci,0));
    if(argc!=2 || count!=1 || strcasecmp(pci,argv[1]) || !primus_turbo::is_gfx950()) return 2;
    constexpr int s=1024, d=DIM;
    using T=hip_bfloat16;
    std::vector<T> v(s*d), result(s*d); std::vector<float> logs(s);
    for(int r=0;r<s;++r) for(int c=0;c<d;++c) v[r*d+c]=T(float(c%7-3 + 2*(r%2)));
    T *q,*k,*val,*out; float *lse;
    for(auto p:{&q,&k,&val,&out}) { HIP(hipMalloc(p,s*d*sizeof(T))); HIP(hipMemset(*p,0,s*d*sizeof(T))); }
    HIP(hipMalloc(&lse,s*sizeof(float))); HIP(hipMemset(lse,255,s*sizeof(float)));
    HIP(hipMemcpy(val,v.data(),s*d*sizeof(T),hipMemcpyHostToDevice));
#if DIM == 64
    auto forward=hk_attn_fwd_d64;
#else
    auto forward=hk_attn_fwd_d128;
#endif
    forward({q,s,1,1,d},{k,s,1,1,d},{val,s,1,1,d},{out,s,1,1,d},{lse,1,1,1,s},
            s,s,1,1,1,-1,1/std::sqrt(float(d)));
    HIP(hipMemcpy(result.data(),out,s*d*sizeof(T),hipMemcpyDeviceToHost));
    HIP(hipMemcpy(logs.data(),lse,s*sizeof(float),hipMemcpyDeviceToHost));
    for(int r=0;r<s;++r) {
        if(!(std::abs(logs[r]-std::log(float(r+1)))<0.001f)) return 1;
        for(int c=0;c<d;++c) {
            float want=float(c%7-3) + 2.f*((r+1)/2)/(r+1);
            if(!(std::abs(float(result[r*d+c])-want)<0.05f)) return 1;
        }
    }
    std::printf("PASS causal D=%d S=%d, checked every output and LSE\n",d,s);
}
