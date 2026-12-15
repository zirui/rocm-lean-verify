"""Test numerical output and replay on the PyTorch current stream, after ordinary warm-up."""
import sys
import torch

if torch.cuda.device_count() != 1 or 'MI355X' not in torch.cuda.get_device_name():
    raise SystemExit('expected one isolated MI355X')
torch.ops.load_library(sys.argv[1])  # isolated build of the pinned hk_attn_fwd_d64 tensor binding
s, d = 256, 64
q = torch.zeros((s,1,1,d),device='cuda',dtype=torch.bfloat16)
k,v,o = q.clone(), torch.ones_like(q), torch.empty_like(q)
lse = torch.empty((1,1,1,s),device='cuda',dtype=torch.float32)
args = (q,k,v,o,lse,s,s,1,1,1,-1,d**-0.5)
run = torch.ops.rlv_hk.fwd
run(*args)
torch.cuda.synchronize()
assert torch.equal(o,v)
print('warm-up: all outputs equal one', flush=True)
stream, graph = torch.cuda.Stream(), torch.cuda.CUDAGraph()
with torch.cuda.graph(graph, stream=stream):
    o.zero_()
    run(*args)
graph.replay()
torch.cuda.synchronize()
print('replay: correct elements', int((o==1).sum()), '/', o.numel(),flush=True)
assert torch.equal(o,v), 'captured forward must recompute attention after zero_'
