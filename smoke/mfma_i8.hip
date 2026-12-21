// Logical matrix oracle, not a host replay of MFMA accumulator register updates.
#include <hip/hip_runtime.h>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#define HIP(x) do { auto e=(x); if(e!=hipSuccess){std::fprintf(stderr,"%s: %s\n",#x,hipGetErrorString(e));std::exit(2);} } while(0)
using Four = int32_t __attribute__((ext_vector_type(4)));
using Two = int32_t __attribute__((ext_vector_type(2)));
struct Lane { Four a,b,c; };
#define MATH(INST,A,B) asm volatile( \
    "v_accvgpr_write_b32 a0,%6\n\tv_accvgpr_write_b32 a1,%7\n\tv_accvgpr_write_b32 a2,%8\n\tv_accvgpr_write_b32 a3,%9\n\t" \
    ".rept 64\n\ts_nop 0\n\t.endr\n\t" INST " a[4:7],%4,%5,a[0:3]\n\t.rept 64\n\ts_nop 0\n\t.endr\n\t" \
    "v_accvgpr_read_b32 %0,a4\n\tv_accvgpr_read_b32 %1,a5\n\tv_accvgpr_read_b32 %2,a6\n\tv_accvgpr_read_b32 %3,a7" \
    : "=&v"(d0),"=&v"(d1),"=&v"(d2),"=&v"(d3) : "v"(A),"v"(B),"v"(p.c[0]),"v"(p.c[1]),"v"(p.c[2]),"v"(p.c[3]) \
    : "a0","a1","a2","a3","a4","a5","a6","a7","memory")
template<int K> __global__ void mat(const Lane *input, Four *out){
    unsigned i=blockIdx.x*64+threadIdx.x; Lane p=input[i]; int d0,d1,d2,d3;
    if constexpr(K==64) MATH("v_mfma_i32_16x16x64_i8",p.a,p.b);
    else MATH("v_mfma_i32_16x16x32_i8",p.a.xy,p.b.xy);
    out[i]=Four{d0,d1,d2,d3};
}
static int scalarA(int r,int k,int t){return t==0 || k==t-1 ? ((91*r+57*k+13*r*k+7)&255)-128 : 0;}
static int scalarB(int k,int n){return ((103*n+29*k+9*k*n+113)&255)-128;}
static int initial(int r,int n){return 997*r-533*n-211;}
template<int K> int test(){
    int N=(K+1)*64; std::vector<Lane> in(N); std::vector<Four> host(N);
    for(int t=0;t<=K;++t) for(int l=0;l<64;++l){auto &p=in[64*t+l];
        for(int j=0;j<K/16;++j){uint32_t a=0,b=0;
            for(int z=0;z<4;++z){int k=(l/16)*(K/4)+4*j+z; a|=uint32_t(uint8_t(scalarA(l%16,k,t)))<<(8*z); b|=uint32_t(uint8_t(scalarB(k,l%16)))<<(8*z);}
            p.a[j]=a;p.b[j]=b;
        }
        for(int z=0;z<4;++z)p.c[z]=initial(4*(l/16)+z,l%16);
    }
    Lane *input; Four *out; HIP(hipMalloc(&input,N*sizeof(Lane)));HIP(hipMalloc(&out,N*sizeof(Four)));
    HIP(hipMemcpy(input,in.data(),N*sizeof(Lane),hipMemcpyHostToDevice));
    mat<K><<<K+1,64>>>(input,out);HIP(hipGetLastError());HIP(hipMemcpy(host.data(),out,N*sizeof(Four),hipMemcpyDeviceToHost));
    HIP(hipFree(input));HIP(hipFree(out));
    for(int t=0;t<=K;++t) for(int l=0;l<64;++l) for(int z=0;z<4;++z){int r=4*(l/16)+z,n=l%16;
        int v=initial(r,n);for(int k=0;k<K;++k)v+=scalarA(r,k,t)*scalarB(k,n);
        if(host[64*t+l][z]!=v){std::fprintf(stderr,"K=%d trial=%d output[%d,%d] observed=%d expected=%d\n",K,t,r,n,host[64*t+l][z],v);return 1;}
    }
    char file[32];std::snprintf(file,sizeof file,"result%d.bin",K);auto f=std::fopen(file,"wb");
    if(!f || std::fwrite(host.data(),sizeof(Four),N,f)!=size_t(N) || std::fclose(f))return 2;
    std::printf("K=%d: %d complete matrices, %d output dwords match\n",K,K+1,N*4);return 0;
}
int main(){int n;HIP(hipGetDeviceCount(&n));if(n!=1)return 2;int a=test<32>(),b=test<64>();return a||b;}
