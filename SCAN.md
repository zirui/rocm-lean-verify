# Primus-Turbo discovery scan: MI355X, 2026-12-15

See also the [broader corpus scan and three additional findings](CORPUS.md).

**One confirmed incorrect-result defect, one unresolved performance candidate, two performance candidates deprioritized.** Tested `c64aea793f2cfcaed1bd2d43b4bc3c5afc757be0`, native HIP 7.2.26015 / clang `7b800a194662`, node 218 GPU 7 (`0003:00:04.0`). No Primus-Turbo working-tree edits. Scope is the gfx950 specializations and dispatches below, not the whole repo. [Captured evidence](tests/captures/mi355x/holdout/); full source copies, ELFs, disassembly and ROCgdb logs: `/shared_nfs/zirui/experiments/lds-holdout-vHV0Ud/`.

## Confirmed: Turbo MXFP8 silently produces wrong answers at the 4 GiB operand boundary

Follow-up: [machine-bound SRD capacity certificates](DESCRIPTOR.md) for both production encodings, the independent tile contract, and an unknown-encoding control.

**Reachability.** The MX_BLOCKWISE Turbo selector and Torch entry accept NT with `M,N % 16 == 0`, `K % 128 == 0`, `K >= 384`; there is no 4 GiB operand restriction. Tested the actual C++ launcher, including its two scale-preshuffle dispatches, with contiguous E4M3 inputs, E8M0 scales and FP16 output. This does not imply other backends or current FLUX training use that path.

**Cause.** In [`turbo_gemm_mxfp8_kernel.h`](https://github.com/AMD-AGI/Primus-Turbo/blob/c64aea793f2cfcaed1bd2d43b4bc3c5afc757be0/csrc/kernels/gemm/turbo/turbo_gemm_mxfp8_kernel.h#L548-L555), the remaining byte spans become `uint32_t` SRD lengths. At `pid_m=0`, `524288 * 8192 = 2^32` bytes becomes **0**, not the 2 MiB required for the first 256 rows. At `524304` rows the length is 131072 bytes, enough for only 16 rows. [Lean arithmetic witness](examples/RawExtent.lean). On the actual ELF at entry `+0x364`, `buffer_load_dwordx4 v8, s[0:3], s24 offen lds`, ROCgdb observed `s2=0` (byte count) with full EXEC in the failing dispatch. This was found by reviewing the producer's buffer descriptor and testing a range boundary, **not** automatically by the LDS bank predictor.

| Operand varied, K=8192 | Other dimension | All-one oracle: wrong FP16 elements / total | First output |
|---|---:|---:|---:|
| M=524272 | N=16 | 0 / 8,388,352 | 8192 |
| M=524288 | N=16 | **4096 / 8,388,608** (entire first 256 rows) | **0** |
| M=524304 | N=16 | **3840 / 8,388,864** (rows 16–255) | 8192 |
| N=524272 | M=16 | 0 / 8,388,352 | 8192 |
| N=524288 | M=16 | **4096 / 8,388,608** | **0** |

**Causal control:** in a scratch source copy only, evaluate A's span in `uint64_t`, then saturate to `UINT32_MAX` before constructing its descriptor. All three M cases pass unchanged. Recommended upstream: guard/fallback for unrepresentable operands now, or bound/rebase each descriptor to its actual accessed window and prove all relative offsets representable. The A-only control is not a general fix for B, scales or every K.

## LDS discovery and triage

The [candidate list](tests/captures/mi355x/holdout/candidates.txt) predates the new counter runs. Rather than trusting a speculative static address expression or adding kernel fingerprints, [sample_lds.py](examples/sample_lds.py) reads **actual EXEC and the address VGPR plus encoded byte displacement**, before a breakpointed DS instruction. It inventories the entry and by default samples the first eight `ds_{read,write}_b128` sites. `LDS_OFFSETS=all` selects every b128 site without a per-build PC list; a comma-separated offset list still overrides the selection. Other DS encodings and unhit sites are unknown, inactive lanes are null. Replay only complete aligned 64-lane samples with [WaveCost.lean](examples/WaveCost.lean). This is **dynamic sampling**, not a proof of other waves, paths, aliases or timing. Debugger and profiler/timing runs are separate.

| Corpus / selected entry | Static inventory | Selected sites → actual samples | Hardware result / decision |
|---|---|---|---|
| `transpose_2d.cu` / Bytes16, sampler development | 8 entries / 76 DS; selected entry 3 DS | 3/3, model `0,0,4` | See timing below. |
| `turbo_gemm.cu` / E4M3×E4M3→FP16, held out from sampler development | 9 entries / 1536 DS; selected entry 192 DS (128 b128) | First 8/8 b128 reads reached, model 0 on all | `256×256×512`: 0 conflicts / 768 LDS instructions; `4096³`: 0 / 1,572,864. Both numerical checks passed. No bank rewrite justified. |
| `quantization_mxfp6_gfx950.cu` / BF16 dual identity pack | 16 entries / 1520 DS; selected entry 76 DS (12 b128) | Requested all 12; 4 writes predict 0, 4 reads (`+0x810..+0x828`) predict **12 per sampled wave**, 4 reads not reached | Whole dispatch has **3584** conflicts at `32×32`, `64×128`, `96×160`; **14336** at `288×288`. Confirmed conflicts somewhere in the dispatch, **not attribution** to those four PCs: 64 other static reads are `ds_read_u16`. Candidate, not a performance bug or speedup claim. |

**MXFP6 correctness control:** both dimensions must be positive multiples of 32. Used the scanned BF16 identity dual-pack ELF with random BF16 inputs on full, partial, mixed and multi-tile shapes above. Compared *both directions*, packed bytes and scales, to Primus-Turbo's independent CPU `quantize_mxfp6_ref(x)` / `ref(x.T)`. Included in-tile padding, excluded only the two never-consumed guard K tiles. All passed. An arbitrary odd-width tail is not an in-contract counterexample. No claim for fused prologues, exceptional numeric inputs or all writers.

**Transpose larger-shape control:** actual unmodified +4 and scratch +2 ELFs from [previous scan](VALIDATION.md#lds-bank-model-on-production-code), identical nonuniform input, every output word checked. Medians of ten samples of twenty dispatches (two warmup batches, alternating A/B order, HIP events **without profiler**, batch=1).

| M×N, 16-byte elements | `SQ_LDS_BANK_CONFLICT` +4 → +2 | `SQ_INSTS_LDS` each | µs/dispatch +4 → +2 |
|---|---:|---:|---:|
| 1024×4096 | 262144 → 0 | 196608 | 29.438 → 29.314 |
| 4096×4096 | 1048576 → 0 | 786432 | 119.702 → 119.574 |

Both timing ranges overlap; **no material speedup demonstrated** despite eliminating the conflicts. Not enough evidence to declare it HBM-bound. These are large test shapes, not frequencies observed in training. A separate archived MI355X rank-0 trace (78,965 kernel events) had no symbol match for these three entries; generic `kernel_gemm_*` names cannot be reliably mapped back to them. Current six-card FLUX was neither stopped nor profiled. Thus there is no demonstrated training hotspot here.

## Reproduction

Use the pinned source checkout (`PT`), verifier root (`R`), and a new output directory. Build on Linux with `B=/opt/rocm/llvm/bin`; for GPU steps first isolate exactly one authorized idle MI355X (`ROCR_VISIBLE_DEVICES` and matching `BDF`). Build standalone ELFs with `hipcc -std=c++17 -O2 --offload-arch=gfx950 --genco -I"$PT/csrc/include" <unit.cu> -o unit.bundle` and unbundle as in [VALIDATION.md](VALIDATION.md). `scan_lds.sh ELF` inventories each unbundled ELF. For GEMM debugger offsets inspect the embedded ELF actually launched: `llvm-objcopy --dump-section .hip_fatbin=runner.bundle gemm`, unbundle, then `llvm-objdump -d runner.hsaco`.

```bash
hipcc -std=c++17 -O2 --offload-arch=gfx950 -I"$PT/csrc/include" "$R/smoke/primus_gemm.hip" "$PT/csrc/kernels/gemm/turbo_gemm.cu" -o gemm
./gemm "$BDF" 524272 16 8192    # passes; next two intentionally return 1
./gemm "$BDF" 524288 16 8192
./gemm "$BDF" 524304 16 8192
# For the B control swap M and N. The largest controls use several GiB, one GPU.

# CPU tensor reference: matching Primus test module + torch; package import needs ROCm.
python "$R/smoke/primus_shapes.py" reference "$PT/tests/pytorch/ref/quantization_ref.py"
# Native host Python with NumPy and libamdhip64.so: no Torch dependency on launch.
python3 "$R/smoke/primus_shapes.py" quant "$BDF" quant.hsaco
python3 "$R/smoke/primus_shapes.py" time "$BDF" transpose.hsaco pad2.hsaco
# Repeat `counters` mode one ELF per output directory to distinguish identical kernel names.
rocprofv3 -d prof-original --output-format csv --pmc SQ_LDS_BANK_CONFLICT SQ_INSTS_LDS -- python3 "$R/smoke/primus_shapes.py" counters "$BDF" transpose.hsaco

# Set ENTRY to the mangled E4M3×E4M3→FP16 symbol from runner.hsaco.
rocgdb -nx -batch -ex 'set breakpoint pending on' -ex "tbreak $ENTRY" -ex run \
  -ex "source $R/examples/sample_lds.py" -ex continue --args ./gemm "$BDF" 256 256 512
# CPU-only replay under the pinned 4.24 Linux Lean and a fresh check.sh proof directory.
"$LEAN_BIN" "$R/examples/RawExtent.lean"
LEAN_PATH="$CPU" python3 "$R/tests/wave_controls.py"
```
