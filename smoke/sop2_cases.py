"""Emit a single-wave-per-case hardware oracle for regular-SGPR SOP2 arithmetic.
AMD XML supplies names and operand widths, not result values or flags.
"""
import hashlib
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

xml = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(xml).hexdigest() == 'bb2a96f3db5c67d7c9b90e34559045c272f3536acdb03d16bc455f2f5b0a1597'
print(r'''#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#define HIP(x) do { hipError_t e=(x); if(e!=hipSuccess){std::fprintf(stderr,"%s: %s\n",#x,hipGetErrorString(e));std::exit(2);} } while(0)
struct Args { uint64_t a,b; };
struct Out { uint64_t bits; unsigned flag; };
__global__ void alu(const Args* pairs, Out* dst, unsigned count) {
    if(threadIdx.x) return;
    unsigned i=blockIdx.x, op=i/(2*count), carry=i%2;
    Args p=pairs[i/2%count]; uint32_t flag; uint64_t value;
    switch(op) {''')
for ins in ET.fromstring(xml).findall('.//Instructions/Instruction'):
    for enc in ins.findall('InstructionEncodings/InstructionEncoding'):
        if enc.findtext('EncodingName') != 'ENC_SOP2':
            continue
        op = int(enc.findtext('Opcode'))
        if op in (41,43):  # fork and exception return, never dispatch as arithmetic
            continue
        widths = {v.findtext('FieldName'):max(32,int(v.findtext('OperandSize'))) for v in enc.findall('Operands/Operand')}
        name = ins.findtext('InstructionName').lower()
        print(f'''    case {op}: {{ uint{widths['SDST']}_t z;
        asm volatile("s_cmp_lg_u32 %4, 0\\n\\t{name} %0,%2,%3\\n\\ts_cselect_b32 %1,1,0"
            : "=&s"(z), "=s"(flag) : "s"(uint{widths['SSRC0']}_t(p.a)), "s"(uint{widths['SSRC1']}_t(p.b)), "s"(carry) : "scc");
        value=z; break; }}''')
print(r'''    default: return;
    }
    dst[i]={value,flag};
}
int main(){int n; HIP(hipGetDeviceCount(&n)); if(n!=1) return 2;
    const Args cases[]={{0,0},{1,1},{0x7fffffff,1},{0x80000000,1},{0xffffffffffffffffULL,1},
      {0,0xffffffff},{0x123456789abcdef0ULL,0xdeadbeef98765432ULL},{0x8000000000000000ULL,63},
      {0x123456789abcdef0ULL,0x00040004},{0x99aabbccddeeff00ULL,0x00100018},{0xffffffff,0xffffffff}};
    constexpr unsigned N=sizeof(cases)/sizeof(Args), total=N*2*53;
    Args *a;Out *out, host[total]; HIP(hipMalloc(&a,sizeof(cases))); HIP(hipMalloc(&out,sizeof(host)));
    HIP(hipMemcpy(a,cases,sizeof(cases),hipMemcpyHostToDevice)); alu<<<total,64>>>(a,out,N); HIP(hipGetLastError());
    HIP(hipMemcpy(host,out,sizeof(host),hipMemcpyDeviceToHost));
    for(unsigned i=0;i<total;++i){auto p=cases[i/2%N]; auto op=i/(2*N); if(op==41||op==43)continue;
      std::printf("%u\t%llu\t%llu\t%u\t%llu\t%u\n",op,(unsigned long long)p.a,(unsigned long long)p.b,i%2,(unsigned long long)host[i].bits,host[i].flag);}
    HIP(hipFree(out));HIP(hipFree(a));
}''')
