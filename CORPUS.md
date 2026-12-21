# Primus-Turbo gfx950 corpus scan

[Non-JAX whole-tree follow-up](NONJAX.md): source and ELF manifests, measured `tile-entry` eligibility, and two additional numerical counterexamples (cross entropy and sparse MLA).

**Result:** three new reproducible contract violations, in addition to the [previous MXFP8 4 GiB defect](SCAN.md). The broad scan is an **inventory**, not a proof of 1,828 kernels. The independent oracles and single-change controls below, not a count of instructions or failed pytest cases, establish the new findings.

Target: [Primus-Turbo `c64aea793f2c`](https://github.com/AMD-AGI/Primus-Turbo/tree/c64aea793f2cfcaed1bd2d43b4bc3c5afc757be0), MI355X, Crusoe 218, 2026-12-15. Native compiler: ROCm 7.2.0; supplementary builds: `725f5efc888c` ROCm development image. Only GPUs 6/7 were used, with a single visible device per process. The six-card FLUX job was not interrupted. All build patches/controls used scratch copies, not the Primus working tree.

A subsequent [FP4 shuffle proof and MI355X counterexample](COPY.md) uses one of these inventory ELFs to check input-to-output provenance. It is separate from the three contract findings below.

## Confirmed findings

| Finding | Evidence against an independent expectation | Suggested upstream action |
|---|---|---|
| **Grouped GEMM offsets ignore the stride of a group-length tensor.** The [Python helper](https://github.com/AMD-AGI/Primus-Turbo/blob/c64aea793f2c/primus_turbo/pytorch/kernels/grouped_gemm/grouped_gemm_utils.py#L40-L46) accepts a GPU tensor; the [binding](https://github.com/AMD-AGI/Primus-Turbo/blob/c64aea793f2c/csrc/pytorch/grouped_gemm/utils/grouped_gemm_utils.cpp#L15-L27) passes its data pointer and length, not its stride. | For `[2,7,0,9,3,8][::2]`, prefixing logical `[2,0,3]` should give `[0,2,2,5]`; the GPU returned **`[0,2,9,9]`**. `.contiguous()` on the identical values restores the expected result. Reproduced with the image helper and the freshly compiled pinned binding + kernel. No downstream GEMM was dispatched with those offsets. | Make the lengths contiguous, support striding, or explicitly reject unsupported layouts at the public boundary. |
| **A sufficient, aligned reduce workspace is rejected.** The [multi-round row reduction](https://github.com/AMD-AGI/Primus-Turbo/blob/c64aea793f2c/csrc/kernels/reduce/reduce.cu#L31-L38) tests `need >= supplied`. The [no-scale tensorwise JAX caller](https://github.com/AMD-AGI/Primus-Turbo/blob/c64aea793f2c/csrc/jax/quantization/quantization.cpp#L135-L150) deliberately rounds `supplied` up to 128 bytes. | For `n=16384` float elements (absmax 17), **16 supplied bytes pass; 128 are rejected**. At `131072` exact and aligned agree and pass. At `131088`, 136 pass and 256 are rejected. Flipping the comparison alone makes every case return 17. Exercised the same native launcher/arguments, **not** an end-to-end JAX invocation. Never submitted a short allocation. | Test `supplied >= need`; add a multi-pass test where required and aligned sizes differ. |
| **HipKittens D64 attention forward loses work during PyTorch graph replay on a non-default stream.** The [binding](https://github.com/AMD-AGI/Primus-Turbo/blob/c64aea793f2c/csrc/pytorch/attention/hk_attn.cpp#L51-L58) doesn't forward the current stream; [the launch](https://github.com/AMD-AGI/Primus-Turbo/blob/c64aea793f2c/csrc/kernels/attention/hipkittens/hk_attn_fwd_d64_gfx950.cu#L1110-L1116) omits it. | Warm-up with zero Q/K and all-one V: every output is one. Capture `o.zero_(); forward(...)`, replay and synchronize: **0/16,384** elements are one. In the control, passing the current HIP stream to the two D64 launch alternatives, with the same PyTorch call and data, restores **16,384/16,384**. Fresh upstream sources and a private test schema; not a failure of ordinary default-stream attention. | Propagate PyTorch's current device stream through the launcher. Audit the other launches separately; this graph reproducer only establishes D64 forward. |

These were found by inspecting contracts and checking on hardware, **not autonomously inferred by Lean**. The offsets example is a wrong-writer layout issue even though this tiny kernel has no LDS traffic. The graph example shows a second limit: correct single-kernel addresses cannot establish inter-stream ordering.

**Separate toolchain finding:** three additional JAX `.cpp` files with literal device definitions built. The fourth, `csrc/jax/quantization/quantization.cpp`, rejected `AnyBuffer::typed_data<__half/hip_bfloat16>` at line 148 with jaxlib **0.8.2** headers (`unsupported FFI data type`). A scratch replacement using the already type-dispatched `untyped_data()` built with the same compiler. This is a build-compatibility observation; the modified unit is *not* counted as a successful build of the pinned source.

## Coverage and evidence

- **Native source:** enumerated all 73 tracked `.cu`/`.hip` units in `csrc/kernels`; 20 name-targeted gfx942/gfx1250 files were outside scope. **53/53** remaining units produced an inspectable gfx950 ELF. Of these, 46 emitted entries matching the project/CK naming filter. Host dispatch wrappers, library helpers and zero-entry units are listed rather than padded into that number. Across those TUs: **1,828 entry occurrences, 291,992 in-entry `ds_*` sites, 50,867 single-address b128 read/write sites**. Counts exclude other symbol bodies and the linked rocSHMEM runtime; they are not deduplicated across TUs. The four supplementary JAX units are a separate denominator.
- **Linked-artifact cross-check:** the independently existing checkout library and the binary distributed in the experiment image contained **1,438 and 1,845** gfx950 kernel descriptors, respectively. Scanned both, but neither is a fresh build of this commit; do **not** add these counts to the native coverage.
- **JIT artifacts:** scanned **831 cached ELFs, 683 distinct SHA-256s**. Of the 761 Triton/Gluon cache records, 705 had a first IR source location under the pinned project's Python tree; 56 were framework-generated or unattributed. Another 70 unique ELF blobs came from the FlyDSL cache. A compiled/autotuned specialization is not necessarily selected in production. No claim to exhaust the possible JIT shape space.
- **Runtime suites:** 582 case attempts including reruns. Counting the **last recorded outcome per test ID** gives **470 passed, 87 skipped, 4 failed** (561 IDs). These include host checks, not just GPU kernels. FlyDSL **0.2.4** in the base image lacked compiler APIs; targeted reruns using the project's admitted **0.3.4.1** passed, including RoPE. Remaining failures: one missing deoscillation op, two quantization cases with a schema mismatch, and one MoE-permute padded-row zero assertion. The Python checkout was pinned but used the image's native `_C`; the MoE result is **unresolved**, not a confirmed pinned-kernel bug. No distributed execution or new training-throughput claim.
- **Generic sampler on a new family:** for D64/D128 HipKittens causal forward, `S=1024`, checked all outputs against a CPU prefix mean and all LSEs against `log(row+1)`. Requested *all* 32/64 b128 sites in the selected entries. **24/48 reached**, respectively; all 72 full-wave samples replayed to zero model excess, the other 24 sites remained `unknown`. Default first-eight selection alone missed the executed path for D64. Separate counter runs measured **0 conflicts / 6,528 and 13,056 LDS instructions**, respectively. This concordance is per dispatch, not a silicon proof for every PC. No bank rewrite justified.

[Evidence directory](tests/captures/mi355x/corpus/): `native.tsv` records each source hash, selected ELF hash, build route and counts. `kd` includes all descriptors; the selected-entry columns match `primus_turbo` or `ck_tile` in the symbol, excluding CK `flush_cache`. `jit-all.tsv.gz` and `jit-summary.tsv` include per-object hashes/counts and attribution; `pytest.tsv` is per suite/attempt, **not** the deduplicated total. `attention-waves.jsonl.gz` includes all reached and unreached samples, `attention.tsv` their Lean results, and `attention-*.csv` the unmodified profiler outputs (ignore copy/fill helpers). Failure/control observations are in `reduce-*.log`, `offsets.log` and `hk-*.log`. Full build and test logs, binaries and generated inputs: `/shared_nfs/zirui/experiments/lds-corpus-NfZtES/`.

## Reproduce

Use a fresh output directory, `R` = verifier root, `PT` = absolute pinned checkout including CK `78ae3835` and HipKittens `a288366e`. On Linux, `smoke/corpus_unit.sh` takes one relative TU path and applies `examples/scan_lds.sh` to the unbundled gfx950 ELF. Give each TU its own directory. CK templates may take several minutes; do not count timeout stubs. Example:

```bash
mkdir quant-build; (cd quant-build; PT="$PT" bash "$R/smoke/corpus_unit.sh" csrc/kernels/quantization/quantization_mxfp4.cu)
```

The six communication TUs were built with rocSHMEM enabled, separately from the no-SHMEM direct compile. DeepEP needs PyTorch's normal `hipify_python.hipify` on a scratch `csrc` tree first (including launch syntax in `launch.cuh`). Compile the resulting `.hip`, or the original ODC `.cu`, using `hipcc -std=c++20 -O2 --offload-arch=gfx950 -fgpu-rdc -fPIC -I$PT/csrc -I$PT/csrc/include -I/opt/openmpi/include -c`, then `hipcc --offload-arch=gfx950 -fgpu-rdc -shared host.o "$ROCM_PATH/lib/librocshmem.a" -o unit.so`. Extract the gfx950 image at the offset/size reported by `roc-obj-ls`. No multi-rank kernel launch is required for disassembly. JIT capture used a fresh `TRITON_CACHE_DIR`; FlyDSL stored MLIR containing the gfx950 ELF in a zlib-compressed pickle byte field (read the data field, do not execute the pickle). Suite names are in `pytest.tsv`: `strat-` selects the first collected parameterization per test function, capped at 12; `fly-` retries selected IDs with the supported wheel; `gluon` selects seven gfx950 attention cases.

For hardware reproducers use **only an isolated authorized MI355X** and set `BDF` to its actual PCI address. The first two fresh-binding probes return nonzero on the pinned defect:

```bash
# ROCm PyTorch SDK; use a scratch cwd, keep PT read-only.
export PT
bash "$R/smoke/corpus_bindings.sh" offsets
python "$R/smoke/primus_offsets.py" "$PWD/offsets.so"
bash "$R/smoke/corpus_bindings.sh" attention
python "$R/smoke/primus_hk_stream.py" "$PWD/hk-original.so"   # expected failure
python "$R/smoke/primus_hk_stream.py" "$PWD/hk-control.so"    # expected pass

hipcc -O2 --offload-arch=gfx950 -I"$PT/csrc/include" "$R/smoke/primus_reduce.hip" "$PT/csrc/kernels/reduce/reduce.cu" -o reduce
./reduce "$BDF"  # expected nonzero; for the control change only >= to <= in the workspace guard
for d in 64 128; do
  hipcc -O2 -std=c++20 --offload-arch=gfx950 -DDIM=$d -DKITTENS_CDNA4 \
    -I"$PT/csrc/include" -I"$PT/3rdparty/hipkittens/include" "$R/smoke/primus_attention.hip" \
    "$PT/csrc/kernels/attention/hipkittens/hk_attn_fwd_d${d}_gfx950.cu" -o attn$d
  ./attn$d "$BDF"
done
```

For the debugger, profiler and CPU-only `WaveCost.lean` replay procedure see [SCAN.md](SCAN.md#reproduction). No new model, dependency or permissive authorization path was added to the Lean verifier for this corpus scan.
