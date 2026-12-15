"""Safe prefix-sum oracle: never pass the resulting offsets to another kernel."""
import sys
import torch

if torch.cuda.device_count() != 1 or 'MI355X' not in torch.cuda.get_device_name():
    raise SystemExit('expected one isolated MI355X')
if len(sys.argv) == 2:
    torch.ops.load_library(sys.argv[1])  # optional isolated build of the pinned binding
    offsets = torch.ops.rlv_offsets.compute
else:
    from primus_turbo.pytorch.kernels.grouped_gemm.grouped_gemm_utils import group_offs_from_lens as offsets

base = torch.tensor([2,7,0,9,3,8], dtype=torch.int64, device='cuda')
for lengths in [base[::2].contiguous(), base[::2]]:
    expected = [0, *lengths.cpu().cumsum(0).tolist()]
    actual = offsets(lengths).cpu().tolist()
    print('stride', lengths.stride(), 'expected', expected, 'actual', actual, flush=True)
    if actual != expected: sys.exit(1)
