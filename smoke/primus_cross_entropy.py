"""One supported logit per row: both permutations must have zero loss and gradient."""
import torch
from primus_turbo.pytorch.ops.cross_entropy import cross_entropy

assert torch.cuda.device_count() == 1 and 'MI355X' in torch.cuda.get_device_name()
passed = True
for dtype in (torch.float32, torch.bfloat16):
    for label in (0, 32768):
        x = torch.full((1, 32769), -torch.inf, device='cuda', dtype=dtype)
        x[0, label] = 0
        y = torch.tensor([label], device=x.device)
        x.requires_grad_()
        loss = cross_entropy(x, y)
        grad, = torch.autograd.grad(loss.sum(), x)
        oracle = torch.nn.functional.cross_entropy(x.float(), y)
        ref, = torch.autograd.grad(oracle, x)
        assert oracle.item() == 0 and ref.count_nonzero().item() == 0
        match = loss.item() == 0 and torch.equal(grad, ref)
        passed &= match
        print(dtype, label, 'loss', loss.item(), 'nonfinite_grad', (~grad.isfinite()).sum().item(),
              'matches', match, flush=True)
raise SystemExit(0 if passed else 1)
