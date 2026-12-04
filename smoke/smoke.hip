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
template<class Launch, class Source>
static void check(const char *name, unsigned lanes, Launch launch, Source source) {
    std::vector<Packet> input(lanes + 2), expected(lanes + 2), got(lanes + 2);
    Packet *x, *y;
    const size_t bytes = input.size() * sizeof(Packet);
    HIP(hipMalloc(&x, bytes));
    HIP(hipMalloc(&y, bytes));
    for (uint32_t seed : {0U, 0x9e3779b9U}) {
        for (unsigned i = 0; i < input.size(); ++i)
            for (unsigned j = 0; j < 4; ++j)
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
            if (std::memcmp(&got[i], &expected[i], sizeof(Packet)) != 0) {
                std::fprintf(stderr, "%s seed=%u output mismatch at guarded vector %u\n", name, seed, i);
                std::exit(1);
            }
        HIP(hipMemcpy(got.data(), x, bytes, hipMemcpyDeviceToHost));
        if (std::memcmp(got.data(), input.data(), bytes) != 0) {
            std::fprintf(stderr, "%s modified input or input guards\n", name); std::exit(1);
        }
    }
    HIP(hipFree(x)); HIP(hipFree(y));
    std::printf("PASS %s lanes=%u bytes=%u seeds=2 bitwise+guards+input\n", name, lanes, 16*lanes);
}

int main() {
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
}
