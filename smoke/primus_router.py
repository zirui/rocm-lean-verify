"""Dispatch the Primus-Turbo grouped router with its operator's launch arguments.
All 64 possible physical destinations are allocated, including padded expert IDs.
"""
from pathlib import Path
import sys
import torch
from fused_router_kernel import fused_scaling_group_sum_routing_kernel as route

assert torch.cuda.device_count()==1 and torch.cuda.get_device_properties(0).gcnArchName.startswith('gfx950')
for e in (64, 33):
    k = 6
    for case in ('strict', 'tie', 'underflow'):
        x = torch.arange(e, device='cuda', dtype=torch.float32)/16-2
        if case != 'strict': x.fill_(0 if case=='tie' else -200)
        scores = torch.full((64,), -7., device='cuda'); raw=scores[:k].clone()
        ids = torch.full((k,), -1, dtype=torch.int64, device='cuda')
        probs = torch.zeros(64, device='cuda'); mask=probs.int()
        probs[e:]=-7; mask[e:]=-7
        entry = route[(1,)](x,scores,ids,raw,probs,mask,1,e,1,k,1,64,8,2,0,1.2)
        Path(f'router-{e}.hsaco').write_bytes(entry.asm['hsaco'])
        idx=ids.tolist(); tail=[j for j in range(e,64) if mask[j].item()!=-7]
        if case=='strict': assert idx==list(range(e-1,e-k-1,-1)) and not tail
        if case=='tie': assert len(set(idx))==k and all(0<=j<e for j in idx) and not tail
        if case=='underflow' and e==33 and '--control' not in sys.argv:
            assert idx==[32,33,35,34,38,39] and tail==[33,34,35,38,39]
        else:
            assert len(set(idx))==k and all(0<=j<e for j in idx) and not tail
        print(f'E={e} {case} ids={idx} touched_mask_guard={tail}', flush=True)
