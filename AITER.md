# AITER gfx950 audit: seven affected Triton kernels, three root causes

On MI355X, six kernels produced wrong numerical results and one legal top-k request failed to compile. This is a lower bound for the checked revision, **not** a defect rate across AITER. No changes to AITER, the Lean model, or the verifier's authorization rules were needed.

## Device findings

The local checkout is [ROCm/aiter `af5c8882`](https://github.com/ROCm/aiter/tree/af5c8882dd6a7042ff4cd27562d5ae8d028cc949); the checkout on CRS login 007 is [an older `d6de7769`](https://github.com/ROCm/aiter/tree/d6de77692f62e411375cf2ea0ec17792141d0540). We used separate source trees and Triton caches and invoked each revision's wrappers, not an installed wheel's kernels. All seven findings reproduce on the local revision. Six reproduce on the CRS revision; it lacks the tested Triton cross-entropy operator.

| Affected kernel(s) | Legal input and expected output | Original vs control |
|---|---|---|
| `_softmax_kernel_online`, `_ce_local_softmax_stats_kernel` (2) | FP32 row of width 16,385, one zero at the target and all other logits `-inf`. Softmax is exactly one-hot; CE loss and all gradients are zero. Moving the sole finite element cannot change the distribution except by the same permutation. | At column 0 both pass. At column 16,384 the first 16,384-wide tile is empty: `-inf - (-inf)` poisons the running denominator. Softmax has **16,385 nonfinite outputs**; CE has **NaN loss and 16,385 nonfinite gradients**. Scratch fix: use zero as the subtraction origin *only* when the running maximum is `-inf`; keep the true maximum in the carried state. Both permutations then pass. The downstream CE loss/grad consumer is not counted as a third bug. |
| `_layernorm_kernel`, `_fused_add_layernorm_kernel`, `_quant_layernorm_kernel`, `_quant_fused_add_layernorm_kernel` (4) | `x=zeros(2,64)`, weights one, residual zero where applicable. Bias is a length-64 view of `[1,-1,1,-1,…]` with stride 2: **every logical bias is +1**. Output must be +1, or +127 with per-row scale `1/127` for int8 quantization. | Each original kernel gives **64 wrong elements out of 128**. Each loads `b_ptr + col` without the bias stride. Passing the identical values contiguously restores all four; so does materializing the bias at the API boundary in the scratch control. All inputs and reads in this probe are within allocated storage. No claim about independent weight-stride or backward defects. |
| `_topk_kernel` via the one-stage `topk` dispatcher (1) | One contiguous FP32 row `0..255`; both `k=128` and `k=129` are valid. Values and indices must match `torch.topk`. | 128 passes. For 129, `_pick_block` starts at 129 and doubles to 258. Triton rejects `tl.arange(0, 258)` because its length is not a power of two. Rounding `k` up to the next power of two before sizing the block makes 129 pass. **Dispatch/compilation failure**, not a wrong result from an executed kernel. |

[Reproducer](smoke/aiter_boundaries.py) · [original runs on both revisions](tests/captures/mi355x/aiter/trials.log) · [local revision with scratch controls](tests/captures/mi355x/aiter/control.log) · [source and compiled-object hashes](tests/captures/mi355x/aiter/digests). To repeat, use the pinned AITER Triton modules, ROCm PyTorch/Triton, and one isolated MI355X: `python -u smoke/aiter_boundaries.py`. Exit 1 with the listed comparisons on the originals; exit 0 on the control. Tests use exact-value oracles except for `allclose` on the int8 scale. These are device counterexamples, **not** Lean proofs.

## Reusing one bias-read contract on two compiled entries

The [CPU replay](tests/check_bias_layout.py) takes the archived, unmodified plain and fused-add FP32 LayerNorm HSACOs from the probe above, verifies their original digests, then uses `v5-entry` to bind their descriptors and executable bytes. The [same window decoder](examples/ReadOffset.lean) and [same logical contract](tests/BiasLayout.lean) apply to both. The required byte offset of bias column `i` is `4*i*stride`, independent of the code. All instructions from the final tile's shift up to and including the bias load are consumed; no register address result is supplied by the test.

| Entry, `BLOCK_SIZE=64` | Entry-relative window | Reviewed valid-column mask / final bias SRD | Lean result |
|---|---|---|---|
| `_layernorm_kernel` | `[0x9cc,0xa00)` | `s[18:19]` / `s[8:11]` | stride 1: 64/64 addresses correct; stride 2: only column 0 correct |
| `_fused_add_layernorm_kernel` | `[0xbd4,0xc08)` | `s[10:11]` / `s[12:15]` | identical, with no decoder or contract change |

This is a **conditional address theorem**, not an entry-to-exit LayerNorm proof. For the width-64 launch the reviewed live-ins are `v2 = logical column` and a true valid-column bit for the active lane; the final SRD denotes the bias base with valid raw dword accesses. The preceding column/mask setup, reaching this window, host materialization of a strided view, waits and output arithmetic are not proved. A contiguous scratch copy uses stride 1 **at the kernel boundary**; its ELF is unchanged. The earlier device probe observed 64/128 wrong *values*, not 126: different addresses can hold equal values. The second build tests reuse across variants with different register allocation, not across unrelated operator families or previously unknown defects.

Run `python3 tests/check_bias_layout.py` with pyelftools and Lean 4.24.0 (`LEAN_BIN` optional); no ROCm or GPU required. The test also changes the shift in the imported words and substitutes an unsupported branch, checking for a changed offset and `none`, respectively. It never dispatches a modified binary.

## Cross-family holdout: Top-K input addressing

The same CPU replay now includes the original one-stage `_topk_kernel_M_256_K_128_BLOCK_256` (one contiguous FP32 row, `pid=0`). Its first input load should read `X[i]` at byte offset `4*i` for `0 ≤ i < 256`. This is the previously passing `k=128` dispatch, **not** the `k=129` compilation failure. We froze `ReadOffset.lean` (SHA-256 `fd7f90ef406f6b6d0ab9b39b83787b2d12412c2e87783afd04f4335d94c8f767`) and bound the actual cache ELF with the same `v5-entry` importer. Entry PC is `0x1700`; offsets below are entry-relative.

| Window | Instructions | Result with frozen rules |
|---|---|---|
| `[0x134,0x144)` | `v_add_lshl_u32 v1, v2, s8, 2`; `buffer_load_dword v4, v1, s[0:3], 0 offen` | **Unsupported at `+0x134`** (`0xd1fe0001 0x02081102`). `topk_window` proves `replay = none` for any input column. No address verdict. |
| `[0x13c,0x144)` (diagnostic only) | Just the load | `topk_load` proves that the decoded SRD group starts at `s0` and the offset is the supplied `v1`, whatever its value. This does **not** establish that `v1 = 4*i`. |

The logical contiguous-layout contract transfers; the complete address derivation does not. Unlike LayerNorm's shift of one vector column, this build adds a scalar row offset before shifting. Supporting that ISA form alone would still leave a live-in obligation: establish that `v2` is the column and `s8` the row offset (zero for this launch), plus the identity/configuration of the X descriptor. We did not seed the expected byte offset, add a Top-K rule, or change GPU state. Re-run `python3 tests/check_bias_layout.py` to check both holdout statements and both LayerNorm regressions.

### From v5 preload to the first Top-K input read

The frozen-window result above is retained as a regression. `topk_input` in [BiasLayout.lean](tests/BiasLayout.lean) now composes the existing [wave ingress replay](RocmLeanVerify/Ingress.lean) with the **unchanged** load decoder. Ingress adds two CDNA4 forms: `s_and_b32 sD,sX,literal` and `v_add_lshl_u32 vD,vA,sB,inline_shift` (32-bit result, no modifiers). Neither rule refers to Top-K, an entry PC, or a particular register number.

On the descriptor-checked firmware preload path, the [CPU test](tests/check_bias_layout.py) binds every instruction in `[+0x100,+0x144)` of the same ELF. Start with X at the explicit aligned address `0x100001000`, FP32 row stride 256, workgroup ID 0, and local x in `v0`; no column, byte offset, or SRD is supplied. The executed `readfirstlane`, scalar/vector masks and OR form `v2`; the scalar multiply forms `s8`; the fused add/shift supplies `v1` to the actual buffer load. Lean establishes for **every** wave `w < 4` and lane `l < 64` that the modeled read address is `X + 4*(64*w+l)`, with the decoded SRD control `0x27000` and room for the dword in the descriptor. This assumes the v5 preload ABI, full EXEC, ordinary interpretation of that descriptor, and a backed input row. It does not cover the software fallback entry, load retirement, sorting, or output stores.

CPU controls distinguish add-then-shift from shifting only the column: in a hypothetical second row, column 1 gives offset `4*257`; changing the shift from 2 to 3 gives `8*257`; an unsupported modifier returns `none`. Neither the controls nor a new kernel were dispatched. `python3 tests/check_bias_layout.py` also replays the original LayerNorm and frozen Top-K results.

## What the broader binary scan established

* Enumerated **all 1,723 tracked `hsa/gfx950/*.co` files** in the local revision (Git pathspec includes subdirectories). The scan used a local data-only inventory mode of `smoke/import_elf.py` (not required by the numerical reproducer): 1,714 raw ELFs and nine gfx950 images extracted from Clang offload bundles. [Per-object path, digest, status and entry fingerprints](tests/captures/mi355x/aiter/gfx950.tsv.gz).
* **56 objects bound, 87 entries** (86 distinct entry+descriptor hashes). **1,667 objects returned `unsupported: entry size`**. Independent `.dynsym` inspection found a descriptor-linked zero-sized function symbol in every rejected object. This is a limitation of a reader that requires a known function extent, not 1,667 defective GPU kernels. No guessed entry lengths or AITER-specific parser exceptions were introduced.
* The shipped native objects and the dynamically compiled Triton kernels are **different populations**. No exhaustive dispatch of those objects or of all Triton specializations was attempted. The numeric checks targeted reduction boundaries, layout assumptions and launch shapes; an inventory pass cannot certify those properties.

The GPU runs used one card on allocated node 039 via login 007, isolated by render node and device UUID, using image `725f5efc888c`. Shared experiment directory: `/shared_nfs/zirui/experiments/rlv-aiter-dw98lO` (includes scratch source diff and caches). [Final GPU and training state](tests/captures/mi355x/aiter/final.log): device 7 idle, devices 0–5 busy, same FLUX container, zero restarts and continued training. No pause/resume was required.
