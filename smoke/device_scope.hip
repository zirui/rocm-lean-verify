// Two workgroups per pair; all conflicting accesses atomic even in the relaxed control.
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <vector>
#define HIP(call) do { hipError_t e = (call); if(e != hipSuccess) { std::fprintf(stderr,"%s: %s\n",#call,hipGetErrorString(e)); std::exit(2); } } while (0)

struct Pair { unsigned data, flag, count, observed, ticket[2]; };
template<bool sync> __global__ void trial(Pair *pairs, unsigned swap, bool sampleLate) {
    if (threadIdx.x) return;
    Pair &p = pairs[blockIdx.x / 2];
    unsigned side = (blockIdx.x & 1) ^ swap;
    constexpr int agent = __HIP_MEMORY_SCOPE_AGENT;
    if (!side) {
        __hip_atomic_store(&p.data, 1u, __ATOMIC_RELAXED, agent);
        __hip_atomic_store(&p.flag, 1u, sync ? __ATOMIC_RELEASE : __ATOMIC_RELAXED, agent);
    } else {
        unsigned f = 0;
        for (unsigned i=0; i < (sampleLate ? 256u : 1u) && !f; ++i)
            f = __hip_atomic_load(&p.flag, sync ? __ATOMIC_ACQUIRE : __ATOMIC_RELAXED, agent);
        unsigned x = __hip_atomic_load(&p.data, __ATOMIC_RELAXED, agent);
        p.observed = 2*f+x;
    }
    p.ticket[side] = __hip_atomic_fetch_add(&p.count, 1u, __ATOMIC_RELAXED, agent);
}

int main() {
    int n; HIP(hipGetDeviceCount(&n)); if (n != 1) return 2;
    constexpr unsigned pairs = 512, rounds = 64;
    Pair *gpu; HIP(hipMalloc(&gpu, pairs*sizeof(Pair)));
    std::vector<Pair> host(pairs);
    for (bool sync : {false,true}) {
        unsigned results[4]{}, invalid=0;
        for (unsigned i=0; i<rounds; ++i) {
            HIP(hipMemset(gpu, 0, pairs*sizeof(Pair)));
            if (sync) trial<true><<<pairs*2,64>>>(gpu,i&1,i&2);
            else trial<false><<<pairs*2,64>>>(gpu,i&1,i&2);
            HIP(hipGetLastError()); HIP(hipMemcpy(host.data(),gpu,pairs*sizeof(Pair),hipMemcpyDeviceToHost));
            for (auto p : host) {
                if (p.observed<4) ++results[p.observed]; else ++invalid;
                if (p.count!=2 || p.ticket[0]>1 || p.ticket[1]!=(1-p.ticket[0])) ++invalid;
            }
        }
        std::printf("%s flag/data 00=%u 01=%u 10=%u 11=%u invalid=%u\n",sync?"release/acquire":"relaxed",results[0],results[1],results[2],results[3],invalid);
        if (invalid || (sync && (results[2] || !results[3]))) return 1;
    }
    HIP(hipFree(gpu));
}
