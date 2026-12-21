// Dispatch the selected E5M2 -> fp16 Primus code object directly. Data varies
// by row and K epoch so consuming the wrong LDS generation can change a dot.
#include <hip/hip_runtime.h>
#include <hip/hip_fp16.h>
#include <cstdio>
#include <cstring>
#include <vector>
#define HIP(c) do { auto e=(c); if(e!=hipSuccess){std::fprintf(stderr,"%s: %s\n",#c,hipGetErrorString(e)); return 2;} } while(0)

int main(int argc,char **argv) {
    const bool rounding=argc==5 && !std::strcmp(argv[4],"rounding");
    const bool swap=argc==5 && !std::strcmp(argv[4],"b-swap");
    const bool probe=argc==5 && !std::strcmp(argv[4],"first-refill");
    const bool accswap=argc==5 && !std::strcmp(argv[4],"acc-swap");
    const bool grid=argc==5 && !std::strcmp(argv[4],"grid");
    if(argc!=4 && !rounding && !swap && !probe && !accswap && !grid) return 2; // ELF, symbol, expected PCI BDF
    int count; char pci[32]; hipDeviceProp_t prop{};
    HIP(hipGetDeviceCount(&count)); HIP(hipDeviceGetPCIBusId(pci,sizeof pci,0)); HIP(hipGetDeviceProperties(&prop,0));
    if(count!=1 || std::strcmp(pci,argv[3]) || std::strncmp(prop.gcnArchName,"gfx950",6)) return 2;
    hipModule_t mod; hipFunction_t fn;
    HIP(hipModuleLoad(&mod,argv[1])); HIP(hipModuleGetFunction(&fn,mod,argv[2]));
    unsigned total=0;
    for(unsigned k : {384u,512u,640u,1024u}) for(unsigned m : {256u,272u}) {
        unsigned n=m;
        auto sign=[](unsigned row,unsigned tile,unsigned salt) {
            unsigned h=(row*0x9e3779b9u + tile*0x85ebca6bu + salt)*0x27d4eb2du;
            return ((h^(h>>13))>>17)&1 ? -1 : 1;
        };
        std::vector<unsigned char> a(m*k),b(n*k);
        // Signed E5M2 values with exact integer coefficients in eighths.
        const unsigned char palette[]={0,48,52,54,56,58,60,61,62,63,64};
        const int coeff[]={0,1,2,3,4,6,8,10,12,14,16};
        std::vector<int> ca,cb;
        if(grid) {
            unsigned seed=12345; auto fill=[&](auto &bytes, auto &integers) {
                integers.resize(bytes.size());
                for(unsigned j=0;j<bytes.size();++j) {
                    seed=1664525u*seed+1013904223u; unsigned ix=(seed>>8)%11;
                    bytes[j]=palette[ix] | ((seed>>24)&128); integers[j]=(seed>>31)?-coeff[ix]:coeff[ix];
                }
            }; fill(a,ca); fill(b,cb);
        } else if(probe) {
            // The target wave reads A[row,0]=0 from the slot refilled with A[row,256]=1.
            // B's two corresponding values are both 1: only stale-generation A adds a second 1.
            for(unsigned r=0;r<m;r+=256) a[r*k+256]=0x3c;
            b[64*k]=b[64*k+256]=0x3c;
        } else if(rounding) {
            // Exact dyadic dots: ties near ±1, subnormal/zero ties, max and overflow.
            const unsigned char rows[8][5]={{60,60},{60,66},{188,188},{0,0,12},{0,0,18},
                                             {0,0,140},{0,0,0,92,208},{0,0,0,92,204}};
            const unsigned char col[]={60,16,8,92,60};
            for(unsigned r=0;r<m;r++) std::memcpy(&a[r*k],rows[r%8],5);
            for(unsigned r=0;r<n;r++) std::memcpy(&b[r*k],col,5);
        } else {
            for(unsigned j=0;j<a.size();j++) a[j]=sign(j/k,j%k/128,37)<0 ? 0xbc : 0x3c;
            for(unsigned j=0;j<b.size();j++) b[j]=sign(j/k,j%k/128,7)<0 ? 0xbc : 0x3c;
        }
        void *ad,*bd,*as,*bs,*cd;
        // Scalar MUBUF offsets are outside the raw resource range check. Back
        // complete input tiles even when only a partial output tile is stored.
        a.resize(((m+255)/256)*256*k); b.resize(((n+255)/256)*256*k);
        HIP(hipMalloc(&ad,a.size())); HIP(hipMalloc(&bd,b.size()));
        // The production launcher widens each E8M0 scale to a uint32_t before dispatch.
        std::vector<uint32_t> scale(a.size()/32,127);
        HIP(hipMalloc(&as,4*scale.size())); HIP(hipMalloc(&bs,4*scale.size()));
        std::vector<__half> y(m*n+16); HIP(hipMalloc(&cd,2*y.size()));
        HIP(hipMemcpy(ad,a.data(),a.size(),hipMemcpyHostToDevice)); HIP(hipMemcpy(bd,b.data(),b.size(),hipMemcpyHostToDevice));
        HIP(hipMemcpy(as,scale.data(),4*scale.size(),hipMemcpyHostToDevice));
        HIP(hipMemcpy(bs,scale.data(),4*scale.size(),hipMemcpyHostToDevice)); HIP(hipMemset(cd,0xff,2*y.size()));
        void *args[]={&ad,&bd,&as,&bs,&cd,&m,&n,&k};
        HIP(hipModuleLaunchKernel(fn,(m+255)/256,(n+255)/256,1,256,1,1,0,nullptr,args,nullptr));
        HIP(hipMemcpy(y.data(),cd,2*y.size(),hipMemcpyDeviceToHost));
        unsigned wrong=0, changed=0, doubled=0;
        for(unsigned i=0;i<m*n;i++) {
            if(grid) {
                int sum=0; for(unsigned t=0;t<k;t++) sum+=ca[(i/n)*k+t]*cb[(i%n)*k+t];
                __half ref=(__half)(sum/64.0f); wrong+=(float)y[i]!=(float)ref;
            } else if(probe) {
                const bool target=(i/n)%256==0 && i%n==64;
                wrong+=(float)y[i]!=(target?1:0); doubled+=target && (float)y[i]==2;
            } else if(rounding) {
                const uint16_t ref[]={0x3c00,0x3c02,0xbc00,0,2,0x8000,0x7bff,0x7c00};
                uint16_t bits; std::memcpy(&bits,&y[i],2);
                if(bits!=ref[i/n%8] && wrong++==0) std::printf("row=%u expected=%04x got=%04x\n",i/n,ref[i/n%8],bits);
            } else {
                unsigned r=i/n,c=i%n; int dot=0, ref=0;
                for(unsigned t=0;t<k/128;t++) {
                    int av=128*sign(r,t,37); dot+=av*sign(c,t,7);
                    bool tile=r%256<128 && c%256<128 && r%64<16 && c%64<16;
                    bool moved=tile && ((swap && t+3<k/128) || (accswap && r%4==0));
                    unsigned bc=c+(moved?16:0); ref+=av*(bc<n?sign(bc,t,7):0);
                }
                wrong+=(float)y[i]!=ref; changed+=(float)y[i]!=dot;
            }
        }
        for(unsigned i=m*n;i<y.size();i++) { unsigned short u; std::memcpy(&u,&y[i],2); if(u!=65535) return 2; }
        if(probe) std::printf("first-refill C[0,64]=%g doubled=%u/%u ",(float)y[64],doubled,(m+255)/256);
        std::printf("pci=%s M=N=%u K=%u incorrect=%u/%u",pci,m,k,wrong,m*n);
        if(swap || accswap) std::printf(" changed_from_dot=%u",changed);
        std::puts(" tail=intact"); total+=wrong;
        HIP(hipFree(ad)); HIP(hipFree(bd)); HIP(hipFree(as)); HIP(hipFree(bs)); HIP(hipFree(cd));
    }
    return total!=0;
}
