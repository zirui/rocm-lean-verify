// Same reduce_row call as the no-scale JAX tensorwise FFI. Never supply a short buffer.
#include "primus_turbo/reduce.h"
#include <cstdio>
#include <strings.h>
using namespace primus_turbo;
#define HIP(x) do { if ((x) != hipSuccess) return 2; } while (0)

int main(int argc, char **argv) {
    int count; char bus[32]; HIP(hipGetDeviceCount(&count)); HIP(hipDeviceGetPCIBusId(bus,sizeof bus,0));
    if (argc!=2 || count!=1 || strcasecmp(bus,argv[1]) || !is_gfx950()) return 2;
    float *x,*y; void *workspace;
    HIP(hipMalloc(&x,131088*sizeof(float))); HIP(hipMalloc(&y,sizeof(float))); HIP(hipMalloc(&workspace,256));
    bool rejected=false;
    for (int n : {8192,16384,131072,131088}) {
        std::vector<float> input(n,1.0f); input.back()=-17.0f;
        HIP(hipMemcpy(x,input.data(),n*sizeof(float),hipMemcpyHostToDevice));
        auto need=get_reduce_row_workspace_sizes<float>(1,n);
        for (auto bytes : {need, (need+127)/128*128}) {
            HIP(hipMemset(y,0,sizeof(float)));
            try {
                reduce_row<float,float,float>(PrimusTurboReduceOp::REDUCE_ABS_MAX,x,y,1,n,bytes,workspace,nullptr);
            } catch (const std::runtime_error &e) {
                rejected=true;
                std::printf("n=%d need=%ld supplied=%ld REJECT %s\n",n,need,bytes,e.what()); continue;
            }
            float result; HIP(hipMemcpy(&result,y,sizeof(float),hipMemcpyDeviceToHost));
            std::printf("n=%d need=%ld supplied=%ld absmax=%g\n",n,need,bytes,result);
            if (result!=17) return 1;
        }
    }
    return rejected ? 1 : 0;
}
