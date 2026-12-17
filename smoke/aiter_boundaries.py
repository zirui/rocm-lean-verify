"""Numerical checks against AITER's Python wrappers on one isolated MI355X."""
import importlib.util
import torch
from aiter.ops.triton.softmax import softmax
from aiter.ops.triton.normalization import norm
from aiter.ops.triton.topk import topk

assert torch.cuda.device_count() == 1 and 'MI355X' in torch.cuda.get_device_name()
torch.set_default_device('cuda')
passed = True
has_ce = importlib.util.find_spec('aiter.ops.triton.cross_entropy') is not None
if has_ce:
    from aiter.ops.triton.cross_entropy import cross_entropy_forward
for label in (0, 16384):
    x = torch.full((1, 16385), -torch.inf)
    x[0, label] = 0
    probs = softmax(x)
    ok = torch.equal(probs, torch.softmax(x, dim=-1))
    print('softmax', label, 'nonfinite', (~probs.isfinite()).sum().item(), 'match', ok)
    passed &= ok
    if has_ce:
        loss, grad = cross_entropy_forward(x.view(1, 1, -1), torch.tensor([[label]]), 0., False, None, -100)
        ok = loss.item() == 0 and grad.count_nonzero().item() == 0
        print('cross_entropy', label, 'loss', loss.item(), 'nonfinite_grad', (~grad.isfinite()).sum().item(), 'match', ok)
        passed &= ok

# Zero normalized input isolates bias. Odd backing elements are not part of the bias.
x = torch.zeros(2, 64)
w = torch.ones(64)
view = torch.tensor([1., -1.] * 64)[::2]
for bias in (view.contiguous(), view):
    for add in (False, True):
        for quant in (False, True):
            out = torch.empty_like(x, dtype=torch.int8 if quant else x.dtype)
            if quant:
                scale = torch.empty(2)
                if add:
                    norm.layernorm2d_fwd_with_add_dynamicquant(out, x, x, torch.empty_like(x), scale, w, bias)
                else:
                    norm.layernorm2d_fwd_with_dynamicquant(out, x, scale, w, bias)
                ok_scale = torch.allclose(scale, torch.full_like(scale, 1/127))
            elif add:
                norm.layernorm2d_fwd_with_add(out, x, x, torch.empty_like(x), w, bias, 1e-5)
            else:
                out = norm.layer_norm(x, w, bias)
            wrong = (out != (127 if quant else 1)).sum().item()
            ok = wrong == 0 and (not quant or ok_scale)
            print('layernorm', 'add', add, 'quant', quant, 'bias_stride', bias.stride(0), 'wrong', wrong, 'match', ok)
            passed &= ok

x = torch.arange(256, dtype=torch.float32).view(1, -1)
for k in (128, 129):
    try:
        vals, ids = topk(x, k)
    except Exception as exc:
        cause = exc
        while cause.__cause__ is not None:
            cause = cause.__cause__
        if 'power of 2' not in str(cause).lower():
            raise
        print('topk', k, type(cause).__name__, str(cause))
        passed = False
    else:
        ref = x.topk(k)
        ok = torch.equal(vals, ref.values) and torch.equal(ids, ref.indices)
        print('topk', k, 'match', ok)
        passed &= ok
raise SystemExit(0 if passed else 1)
