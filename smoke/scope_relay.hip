// Bounds on polling avoid assuming concurrent residency of arbitrary workgroups.
#include <hip/hip_runtime.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
#define HIP(x) do { hipError_t e=(x); if(e!=hipSuccess){std::fprintf(stderr,"%s: %s\n",#x,hipGetErrorString(e));std::exit(2);} } while(0)
struct Cell { unsigned payload, flag, seen, ack; };

template<bool rmw> __global__ void relay(Cell *cells,unsigned rotate){
    if(threadIdx.x) return;
    auto &p=cells[blockIdx.x/3]; constexpr int s=__HIP_MEMORY_SCOPE_AGENT;
    switch((blockIdx.x%3+rotate)%3){
    case 0: __hip_atomic_store(&p.payload,1u,__ATOMIC_RELAXED,s); __hip_atomic_store(&p.flag,1u,__ATOMIC_RELEASE,s); break;
    case 1: for(unsigned i=0;i<256;++i) if(__hip_atomic_load(&p.flag,__ATOMIC_RELAXED,s)==1){
        if(rmw) p.ack=__hip_atomic_fetch_add(&p.flag,1u,__ATOMIC_RELAXED,s);
        else __hip_atomic_store(&p.flag,2u,__ATOMIC_RELAXED,s);
        break;
    } break;
    case 2: for(unsigned i=0;i<256;++i) if(__hip_atomic_load(&p.flag,__ATOMIC_ACQUIRE,s)==2){
        p.seen=1+__hip_atomic_load(&p.payload,__ATOMIC_RELAXED,s); break;
    } break;
    }
}
__global__ void publish(Cell *p){
    if(threadIdx.x) return;
    constexpr int s=__HIP_MEMORY_SCOPE_SYSTEM;
    __hip_atomic_store(&p->payload,1u,__ATOMIC_RELAXED,s);
    __hip_atomic_store(&p->flag,1u,__ATOMIC_RELEASE,s);
    for(unsigned i=0;i<262144;++i) if(__hip_atomic_load(&p->ack,__ATOMIC_ACQUIRE,s)){
        __hip_atomic_store(&p->seen,1u,__ATOMIC_RELAXED,s); break;
    }
}
int main(){
    int n; HIP(hipGetDeviceCount(&n)); if(n!=1) return 2;
    constexpr unsigned N=256, rounds=24;
    Cell *gpu; std::vector<Cell> host(N); HIP(hipMalloc(&gpu,N*sizeof(Cell)));
    for(bool rmw : {false,true}){
        unsigned fresh=0,stale=0,invalid=0;
        for(unsigned i=0;i<rounds;++i){
            HIP(hipMemset(gpu,0,N*sizeof(Cell)));
            if(rmw) relay<true><<<3*N,64>>>(gpu,i%3); else relay<false><<<3*N,64>>>(gpu,i%3);
            HIP(hipGetLastError()); HIP(hipMemcpy(host.data(),gpu,N*sizeof(Cell),hipMemcpyDeviceToHost));
            for(auto p:host){fresh+=p.seen==2; stale+=p.seen==1;
                invalid+=p.seen>2 || (p.seen && p.flag!=2) || (rmw && p.flag==2 && p.ack!=1);}
        }
        std::printf("relay=%s triples=%u acquired-final fresh=%u stale=%u invalid=%u\n",rmw?"add":"overwrite",N*rounds,fresh,stale,invalid);
        if(!fresh || invalid || (rmw && stale)) return 1;
    }
    HIP(hipFree(gpu));
    static_assert(__atomic_always_lock_free(sizeof(unsigned),nullptr));
    Cell *cpu,*alias;
    HIP(hipHostMalloc(&cpu,sizeof(Cell),hipHostMallocMapped|hipHostMallocCoherent));
    HIP(hipHostGetDevicePointer(reinterpret_cast<void**>(&alias),cpu,0));
    unsigned fresh=0,echo=0;
    for(unsigned i=0;i<64;++i){
        *cpu={}; publish<<<1,64>>>(alias); HIP(hipGetLastError());
        auto until=std::chrono::steady_clock::now()+std::chrono::seconds(2);
        while(!__atomic_load_n(&cpu->flag,__ATOMIC_ACQUIRE) && std::chrono::steady_clock::now()<until) {}
        if(!__atomic_load_n(&cpu->flag,__ATOMIC_ACQUIRE)) return 1;
        fresh+=__atomic_load_n(&cpu->payload,__ATOMIC_RELAXED)==1;
        __atomic_store_n(&cpu->ack,1u,__ATOMIC_RELEASE);
        HIP(hipDeviceSynchronize()); echo+=__atomic_load_n(&cpu->seen,__ATOMIC_RELAXED)==1;
    }
    std::printf("system coherent mapped GPU->host payload fresh=%u/64, on-device host ack=%u/64\n",fresh,echo);
    HIP(hipHostFree(cpu)); return fresh==64 && echo>0 ? 0 : 1;
}
