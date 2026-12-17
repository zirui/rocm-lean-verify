"""Single-key MFMA attention: permuting the invalid (-1) slots cannot change O or LSE."""
import torch
from primus_turbo.triton.attention.sparse_mla import sparse_mla_fwd_triton

assert torch.cuda.device_count() == 1 and 'MI355X' in torch.cuda.get_device_name()
q = torch.zeros((1, 32, 576), device='cuda', dtype=torch.bfloat16)
kv = torch.zeros_like(q[:, :1])
q[..., :512] = -16
kv[..., :512] = 1
passed = True
for slot in (0, 63):
    ids = torch.full((1, 64), -1, device='cuda', dtype=torch.int32)
    ids[0, slot] = 0
    out, lse = sparse_mla_fwd_triton(q, kv, ids, scale=1/64)
    values, stats = (out == 1).sum().item(), (lse == -128).sum().item()
    passed &= values == out.numel() and stats == lse.numel()
    print('slot', slot, 'outputs equal one', values, '/', out.numel(), 'lse equal -128', stats, '/', lse.numel(),
          'first', out.flatten()[0].item(), lse.flatten()[0].item(), flush=True)
raise SystemExit(0 if passed else 1)
