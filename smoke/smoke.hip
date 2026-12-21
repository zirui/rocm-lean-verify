#include <hip/hip_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

struct alignas(16) Packet { uint32_t words[4]; };
static_assert(sizeof(Packet) == 16);
#include "plans.hpp"

#define HIP(call) do { hipError_t e = (call); if (e != hipSuccess) { \
    std::fprintf(stderr, "%s: %s\n", #call, hipGetErrorString(e)); std::exit(1); } } while (0)

// The CPU oracle works from the output contract, not the generated address tables.
template<class T = Packet, class Launch, class Source>
static void check(const char *name, unsigned lanes, Launch launch, Source source) {
    std::vector<T> input(lanes + 2), expected(lanes + 2), got(lanes + 2);
    T *x, *y;
    const size_t bytes = input.size() * sizeof(T);
    HIP(hipMalloc(&x, bytes));
    HIP(hipMalloc(&y, bytes));
    for (uint32_t seed : {0U, 0x9e3779b9U}) {
        for (unsigned i = 0; i < input.size(); ++i)
            for (unsigned j = 0; j < sizeof(T)/sizeof(uint32_t); ++j)
                input[i].words[j] = (4*i+j)*0x85ebca6bU ^ seed;
        std::memset(expected.data(), 0xa5, bytes);
        for (unsigned i = 0; i < lanes; ++i) expected[1+i] = input[1+source(i)];
        got = expected;
        for (unsigned i = 1; i <= lanes; ++i)
            for (auto& word : got[i].words) word = ~word;
        HIP(hipMemcpy(x, input.data(), bytes, hipMemcpyHostToDevice));
        HIP(hipMemcpy(y, got.data(), bytes, hipMemcpyHostToDevice));
        launch(x+1, y+1);
        HIP(hipGetLastError());
        HIP(hipDeviceSynchronize());
        HIP(hipMemcpy(got.data(), y, bytes, hipMemcpyDeviceToHost));
        for (unsigned i = 0; i < got.size(); ++i)
            if (std::memcmp(&got[i], &expected[i], sizeof(T)) != 0) {
                std::fprintf(stderr, "%s seed=%u output mismatch at guarded vector %u\n", name, seed, i);
                std::exit(1);
            }
        HIP(hipMemcpy(got.data(), x, bytes, hipMemcpyDeviceToHost));
        if (std::memcmp(got.data(), input.data(), bytes) != 0) {
            std::fprintf(stderr, "%s modified input or input guards\n", name); std::exit(1);
        }
    }
    HIP(hipFree(x)); HIP(hipFree(y));
    std::printf("PASS %s lanes=%u bytes=%zu seeds=2 bitwise+guards+input\n", name, lanes, sizeof(T)*lanes);
}

int main(int argc, char **argv) {
    int count;
    HIP(hipGetDeviceCount(&count));
    if (count != 1) { std::fprintf(stderr, "Require exactly one visible MI355X\n"); return 2; }
    hipDeviceProp_t prop{};
    HIP(hipGetDeviceProperties(&prop, 0));
    char bus[32];
    HIP(hipDeviceGetPCIBusId(bus, sizeof(bus), 0));
    int runtime, driver;
    HIP(hipRuntimeGetVersion(&runtime)); HIP(hipDriverGetVersion(&driver));
    std::printf("device=%s arch=%s pci=%s hip_runtime=%d hip_driver=%d\n",
                prop.name, prop.gcnArchName, bus, runtime, driver);
    if (!std::strstr(prop.name, "MI355X") || std::strcspn(prop.gcnArchName, ":") != 6 ||
        std::strncmp(prop.gcnArchName, "gfx950", 6) || prop.warpSize != 64) return 2;
    static_assert(exchange_lanes == 128 && fragment_lanes == 64);
    check("exchange", exchange_lanes,
          [](Packet *x, Packet *y) { exchange<<<1, exchange_lanes>>>(x, y); },
          [](unsigned i) { return i; });
    check("fragment", fragment_lanes,
          [](Packet *x, Packet *y) { fragment<<<1, fragment_lanes>>>(x, y); },
          [](unsigned i) { return 4*(i%16) + i/16; });
    if (argc == 3) {
        // Dispatch the very same ELF file checked by Lean, not a recompiled kernel.
        hipModule_t module;
        hipFunction_t fn;
        HIP(hipModuleLoad(&module, argv[1]));
        const char *entry = argv[2];
        HIP(hipModuleGetFunction(&fn, module, entry));
        auto launch = [&](unsigned lanes, void *x, void *y) {
            void *buffer[] = {x, y};
            static_assert(sizeof(buffer) == 16);
            size_t size = sizeof(buffer);
            void *config[] = {HIP_LAUNCH_PARAM_BUFFER_POINTER, buffer,
                              HIP_LAUNCH_PARAM_BUFFER_SIZE, &size, HIP_LAUNCH_PARAM_END};
            HIP(hipModuleLaunchKernel(fn, 1, 1, 1, lanes, 1, 1, 0, nullptr, nullptr, config));
        };
        if (!std::strcmp(entry, "tile")) {
            struct Word { uint32_t words[1]; };
            check<Word>("tile", 64, [&](Word *x, Word *y) { launch(64,x,y); },
                        [](unsigned i) { return 32*(i/32) + (i+16)%32; });
        } else if (!std::strcmp(entry, "transpose2")) {
            check(entry, 128, [&](Packet *x, Packet *y) { launch(128,x,y); },
                  [](unsigned i) { return 8*(i%16) + i/16; });
        } else if (!std::strcmp(entry, "exchange2") || !std::strcmp(entry, "_Z8exchangePK6PacketPS_")) {
            check("exchange-object", 128, [&](Packet *x, Packet *y) { launch(128,x,y); },
                  [](unsigned i) { return i; });
        } else if (!std::strcmp(entry, "mfma")) {
            int8_t *x; int32_t *y;
            HIP(hipMalloc(&x, 1056)); HIP(hipMalloc(&y, 1056));
            for (unsigned seed : {17U, 31U}) {
                uint32_t rng = seed;
                auto next = [&]() { rng = rng*1664525U+1013904223U; return int(rng >> 24)-128; };
                int8_t a[16][32], b[32][16];
                std::vector<int8_t> packed(1056, 91), back(1056);
                for (int r=0; r<16; ++r) for (int k=0; k<32; ++k) {
                    int byte = 16 + (k/8*16+r)*8 + k%8;
                    packed[byte] = a[r][k] = next();
                    packed[512+byte] = b[k][r] = next();
                }
                std::vector<int32_t> expected(264, 0x51515151), got = expected;
                for (int r=0; r<16; ++r) for (int c=0; c<16; ++c) {
                    int sum = 0; for (int k=0; k<32; ++k) sum += int(a[r][k])*int(b[k][c]);
                    int j = 4 + (r/4*16+c)*4 + r%4;
                    expected[j] = sum; got[j] = ~sum;
                }
                HIP(hipMemcpy(x, packed.data(), 1056, hipMemcpyHostToDevice));
                HIP(hipMemcpy(y, got.data(), 1056, hipMemcpyHostToDevice));
                launch(64, x+16, y+4); HIP(hipDeviceSynchronize());
                HIP(hipMemcpy(got.data(), y, 1056, hipMemcpyDeviceToHost));
                HIP(hipMemcpy(back.data(), x, 1056, hipMemcpyDeviceToHost));
                if (expected != got || packed != back) { std::fprintf(stderr,"MFMA mismatch seed=%u\n",seed); return 1; }
            }
            HIP(hipFree(x)); HIP(hipFree(y));
            std::puts("PASS mfma 16x16x32 INT8 seeds=2 bitwise+guards+input");
        } else return 2;
        HIP(hipModuleUnload(module));
    }
}
