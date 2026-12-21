// One full tile of the real Primus-Turbo Bytes16 transpose, loaded from the scanned ELF.
#include <hip/hip_runtime.h>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <strings.h>
#define HIP(call) do { auto e = (call); if (e != hipSuccess) { std::fprintf(stderr, "%s: %s\n", #call, hipGetErrorString(e)); return 1; } } while (0)

int main(int argc, char **argv) {
    if (argc != 4 && argc != 6) return 2; // ELF, symbol, PCI BDF, optional M N ≤ 16
    int count; char pci[32]; hipDeviceProp_t p{};
    HIP(hipGetDeviceCount(&count));
    HIP(hipDeviceGetPCIBusId(pci, sizeof pci, 0)); HIP(hipGetDeviceProperties(&p, 0));
    std::printf("devices=%d PCI=%s arch=%s name=%s\n", count, pci, p.gcnArchName, p.name);
    if (count != 1 || strcasecmp(argv[3], pci) || std::strncmp(p.gcnArchName, "gfx950", 6)) return 2;
    std::array<uint32_t, 1024> x{}, y{};
    for (unsigned i = 0; i < x.size(); ++i) x[i] = 12345 + i;
    void *a, *b; HIP(hipMalloc(&a, sizeof x)); HIP(hipMalloc(&b, sizeof y));
    HIP(hipMemcpy(a, x.data(), sizeof x, hipMemcpyHostToDevice)); HIP(hipMemset(b, 0, sizeof y));
    hipModule_t mod; hipFunction_t fn;
    HIP(hipModuleLoad(&mod, argv[1])); HIP(hipModuleGetFunction(&fn, mod, argv[2]));
    int m = argc == 6 ? std::atoi(argv[4]) : 16, n = argc == 6 ? std::atoi(argv[5]) : 16;
    if (m < 1 || m > 16 || n < 1 || n > 16) return 2;
    int64_t batch = 1;
    void *args[] = {&a, &b, &m, &n, &batch};
    HIP(hipModuleLaunchKernel(fn, 1,1,1, 256,1,1, 0, nullptr, args, nullptr));
    HIP(hipMemcpy(y.data(), b, sizeof y, hipMemcpyDeviceToHost));
    unsigned wrong = 0;
    for (unsigned j = 0; j < y.size(); ++j) {
        int t = j/4;
        uint32_t ref = t < m*n ? x[4*((t%m)*n+t/m)+j%4] : 0;
        if (y[j] != ref && wrong++ == 0)
            std::fprintf(stderr, "mismatch output packet %d word %u: expected %u got %u\n", t, j%4, ref, y[j]);
    }
    std::printf("%s shape=%dx%d incorrect dwords=%u (payload + tail)\n", wrong ? "FAIL" : "PASS", m,n,wrong);
    return wrong != 0;
}
