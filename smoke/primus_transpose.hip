// One full tile of the real Primus-Turbo Bytes16 transpose, loaded from the scanned ELF.
#include <hip/hip_runtime.h>
#include <array>
#include <cstdio>
#include <cstring>
#include <strings.h>
#define HIP(call) do { auto e = (call); if (e != hipSuccess) { std::fprintf(stderr, "%s: %s\n", #call, hipGetErrorString(e)); return 1; } } while (0)

int main(int argc, char **argv) {
    if (argc != 4) return 2; // ELF, entry symbol, expected PCI BDF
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
    int m = 16, n = 16; int64_t batch = 1;
    void *args[] = {&a, &b, &m, &n, &batch};
    HIP(hipModuleLaunchKernel(fn, 1,1,1, 256,1,1, 0, nullptr, args, nullptr));
    HIP(hipMemcpy(y.data(), b, sizeof y, hipMemcpyDeviceToHost));
    for (int r = 0; r < 16; ++r) for (int c = 0; c < 16; ++c) for (int k = 0; k < 4; ++k)
        if (y[4*(16*c+r)+k] != x[4*(16*r+c)+k]) return 1;
    std::puts("PASS: 256 transposed packets, all four words");
}
