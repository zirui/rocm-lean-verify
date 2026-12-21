"""One real Primus AdamW entry: full tile and one-element tail, plus frame.
Run in an isolated single-gfx950 container with the pinned flux_fused_adamw.py on PYTHONPATH.
"""
from pathlib import Path
import sys
import torch
from flux_fused_adamw import BLOCK, _adamw_mt_kernel

assert torch.cuda.device_count() == 1 and torch.cuda.get_device_properties(0).gcnArchName.startswith('gfx950')
n = BLOCK + 1
p, g, m, v = [(torch.arange(n+7, device='cuda', dtype=torch.float32) % 13 + k) / 8 for k in (2, 3, 1, 4)]
edge = sys.argv[-1:] == ['--fma']
beta1,beta2 = (1.-2**-24,1.-2**-24) if edge else (0.5,0.75)
if edge:
    assert len(sys.argv)==3, 'supply the original or control ELF before --fma'
    grad = torch.tensor([2*(1+2**-23),-2*(1+2**-23),2**-125,2**-125+2**-148],dtype=torch.float32,device='cuda')
    g[:n] = grad.repeat((n+3)//4)[:n]; m[:n]=0; v[:n]=0
p0, g0, m0, v0 = [t.cpu().double() for t in (p, g, m, v)]

tensor = lambda x, dtype: torch.tensor(x, dtype=dtype, device='cuda')
tabs = [tensor([x.data_ptr()], torch.int64) for x in (p, g, m, v)]
args = [tensor([0,0], torch.int32), tensor([0], torch.int32), tensor([n], torch.int64), *tabs,
        tensor([2.], torch.float32), 0.125, 0.03125, beta1, beta2, 0.125, 0.125, 1.]
if len(sys.argv)==1:
    entry = _adamw_mt_kernel[(2,)](*args, HAS_SCALE=True, BLOCK=BLOCK)
    Path('adamw.hsaco').write_bytes(entry.asm['hsaco'])
else:
    # Retain the real Triton launcher signature; substitute only the audited
    # binary before _init_handles loads it. This path requires a fresh process.
    entry = _adamw_mt_kernel.warmup(*args, HAS_SCALE=True, BLOCK=BLOCK, grid=(2,))
    assert entry.module is None and entry.kernel == Path('adamw.hsaco').read_bytes()
    entry.kernel = Path(sys.argv[1]).read_bytes()
    entry[(2,1,1)](*args, True, BLOCK)
    torch.cuda.synchronize()
    print('p[1024], guard[1025]:',p[1024:1026].tolist(),flush=True)
step_g = g0[:n]/2
if edge:
    # Fused vs split cancellation, then an exact min-subnormal midpoint and the next input above it.
    for dst,ref in [(m,[0x33800001,-1283457023,0,1]),(v,[0x33800002,0x33800002,0,0])]:
        bits=dst[:n].cpu().view(torch.int32); want=torch.tensor(ref,dtype=torch.int32).repeat((n+3)//4)[:n]
        print('moment bits:',[hex(int(x)&0xffffffff) for x in bits[:4]],'wrong=',int((bits!=want).sum()),flush=True)
        assert torch.equal(bits,want)
m0[:n] = beta1*m0[:n] + (1-beta1)*step_g
v0[:n] = beta2*v0[:n] + (1-beta2)*step_g.square()
p0[:n] = p0[:n]*(1-0.03125) - 0.125*m0[:n]/(v0[:n].sqrt()+0.125)
for actual, ref in zip((p,g,m,v), (p0,g0,m0,v0)):
    observed = actual.cpu().double()
    torch.testing.assert_close(observed, ref, rtol=0, atol=2e-7)
    assert torch.equal(observed[n:], ref[n:])
assert torch.equal(g.cpu().double(), g0)
print(f'PASS _adamw_mt_kernel: {n} updates, unchanged grad and seven guards per buffer; device observation only')
