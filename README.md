# rocm-lean-verify

[Primus-Turbo correctness findings](FINDINGS.md): nine MI355X cases with triggering inputs, observed results and controls.

[AITER correctness findings](AITER.md): seven affected Triton kernels on MI355X, plus a separate inventory of the shipped gfx950 code objects.

A Lean 4 verifier with two distinct proof targets on AMD GPUs:

- **Code object:** check gfx950 ELF entry words for a wave64 global transfer, a two-wave LDS exchange, or a single-wave signed INT8 MFMA tile. The device tests dispatch the same ELF that was checked. These are narrow instruction profiles, not a general AMDGPU interpreter.
- **Plan:** check which writer supplied an LDS read and whether its write completed before the read. Plans can be built-in Lean values or bounded JSON; a plan certificate alone does not verify compiled code.

[Measured CDNA4 semantic surface and replay commands](ISA.md) (syntax coverage is not semantic coverage).

[Open TODOs: shared CDNA4 instruction and memory model](ROADMAP.md#shared-cdna4-instruction-and-memory-model-todos), with [Primus-Turbo/AITER production acceptance](ROADMAP.md#production-acceptance-protocol).

[General verifier roadmap and acceptance gates](ROADMAP.md), including the [contract design TODOs and cross-family coverage](ROADMAP.md#contract-design-todos-cross-family-coverage): shared gfx950 instruction semantics, independent tensor obligations and held-out production sites. The CPU replays are `python3 tests/check_bias_layout.py` (strided views) and `python3 tests/check_reduction.py` (masked reductions, a bounded attention row, and packed MXFP4 values). Both require Lean 4.24.0 and pyelftools.

**Two-wave entry-to-exit check:** `bash check.sh NEW_DIR tests/fixtures/tile-basic.gfx950.co --tile-entry transpose2 examples/TransposeRoute.lean` (pinned Linux `LEAN_BIN`). The trusted route spec names an input permutation, gather permutation and independent expected output. Unlike the table-driven exchange profile, the bytecode is not matched against a kernel fingerprint. The accepted protocol is one full-EXEC `(128,1,1)` workgroup moving aligned 16-byte packets through one LDS handoff. See [what was proved and run](VALIDATION.md#entry-to-exit-masks-and-reuse).

**Production K-loop:** [Primus-Turbo E5M2 partial waits](VALIDATION.md#production-k-loop-partial-waits). The original first refill is unsafe in the model; delaying one reader reproduces the predicted wrong dot on MI355X. There is a separate exit register-readiness obligation. The [bounded full-entry verification](VALIDATION.md#bounded-full-entry-certificate) targets the repaired ELF, not the original or every floating-point input. `bash check.sh CPU_DIR` builds and audits the reusable rules. `bash tests/check_gemm_routes.sh CPU_DIR NEW_DIR 4` separately generates and kernel-checks the costly dispatch certificates. The last argument is the **CPU** concurrency limit (1–4); neither command dispatches a GPU.

**Optimizer and router holdouts:** the [Primus AdamW case](VALIDATION.md#adamw-dispatch-and-update) links full/tail memory effects and normal-path update accuracy for a pinned caller. The [grouped router case](VALIDATION.md#grouped-router-holdout) instead returns a concrete refutation: padded experts can win a tie at zero. Passing gate mechanics do not mean every candidate kernel is correct.

## LDS plans

Two in-bounds reads can fetch packets from different
writers. In the `fragment` transpose, output lane 1 needs source packet 4. Reading
its own lane's packet 1 instead is aligned and in bounds, but wrong.

[`examples/Plans.lean`](examples/Plans.lean) defines two transfers as Lean data: a
cross-wave exchange that preserves packet order and a 16 × 4 packet transpose.
Each plan has byte offsets and an operation list. Its output specification depends
only on the output lane. [`examples/Checks.lean`](examples/Checks.lean) proves
`Correct` for each plan against its independent specification and proves that the
wrong gather fails it. These are proofs about those values, not a parser or verifier
for arbitrary HIP kernels.

In [`RocmLeanVerify.lean`](RocmLeanVerify.lean), `Owned` requires aligned, in-bounds,
nonoverlapping writes. `Storage` also matches each read to a writer at that address
with the required payload. Neither requires every byte to be written; `dense_output`
proves coverage separately for the examples' output layout.

For one completed workgroup trace, `Ready` uses a matching zero wait to order
completion before consumer issue in the same wave. `Published` adds a barrier before
the read to establish that order across waves. These results assume in-wave order,
that a zero wait drains its counter class, and that all waves arrive at a barrier
before any leaves.

## Reproduce the checks

Run `lake build` here. To `import RocmLeanVerify` from a neighboring project,
add this to its `lakefile.toml`:

```toml
[[require]]
name = "rocm-lean-verify"
path = "../rocm-lean-verify"
```

[`check.sh`](check.sh) checks the proofs and audits their axioms with the pinned
official Linux x86-64 [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0)
binary. Each script needs an output directory that does not yet exist.

```bash
export LEAN_BIN=/path/to/lean-4.24.0-linux/bin/lean
bash check.sh "$PWD/cpu-result"
```

Optional smoke, with `hipcc` and exactly one authorized, isolated MI355X visible to HIP:

```bash
export HIPCC="$(command -v hipcc)"
bash smoke/run.sh "$PWD/gpu-result"
```

## Verify a real code object

On Linux with the pinned `LEAN_BIN` and Python `pyelftools` installed:

```bash
obj=tests/fixtures/tile.gfx950.co
bash check.sh cpu-tile "$obj"                       # no GPU or HIP needed
python3 tests/object_controls.py "$obj"             # CPU-only binary mutations
bash smoke/run.sh gpu-tile "$obj"                   # one isolated MI355X; needs hipcc
bash check.sh another-result other.co ENTRY MY_SPEC.lean
```

`MY_SPEC.lean` is a **reviewed, trusted** file defining `source : Fin 64 → Nat` independently of the candidate. Do not take Lean code from the candidate. The default entry and specification are `tile` and [`TileSpec.lean`](examples/TileSpec.lean). To rebuild the fixture from [`smoke/tile.hip`](smoke/tile.hip) with the ROCm toolchain (`clang-offload-bundler` in its LLVM bin directory):

```bash
hipcc -O2 --genco --offload-arch=gfx950 smoke/tile.hip -o tile.bundle
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx950 \
  --input=tile.bundle --output=tile.co
bash check.sh rebuilt-result tile.co
```

**Global transfer profile.** [`Gfx950.lean`](RocmLeanVerify/Gfx950.lean) decodes a kernarg load, a variable sequence of 32-bit immediate XOR/shift instructions on v0/v1, then a fixed waited global load/store and end sequence. Undefined register reads, unrecognized words, or trailing instructions do not match. [`object_checked` and `object_result`](examples/Transfer.lean) prove that all 64 lanes access the specified, aligned, in-bounds input word and their own output word. For arbitrary input and initial word memory, after all lanes' stores retire in **any** order, output word `i` equals the original input at `source i`, and words outside the tile are unchanged. The smoke kernel swaps two fragments per row; it is not a GEMM or a floating-point theorem.

**Trust boundary.** The importer trusts `pyelftools` and a well-formed ROCm-linked ELF (not a security validator). It checks the target profile, reads the named symbols from loadable segments, rejects relocations, checks the 64-byte descriptor profile and resolves its entry back to the code symbol. The hardware interpretation of the supported encodings, loader and dispatch ABI are trusted; see the [AMD ISA documentation](https://gpuopen.com/amd-isa-documentation/) and [AMDGPU ABI](https://llvm.org/docs/AMDGPUUsage.html). The model assumes one `(64,1,1)` workgroup, all lanes active, v0 = local x, s[0:1] = kernarg, two disjoint aligned buffers of at least 256 bytes without base-address wrap or outside interference, and ordinary waited reads/retired stores. This is a final-memory theorem for that fragment, **not** a general GPU progress or scheduling theorem. Compiler output outside the fragment must not be reported as a wrong kernel.

## Cross-wave and MFMA profiles

```bash
for p in exchange mfma; do
  bash check.sh "cpu-$p" "tests/fixtures/$p.gfx950.co" "--$p"
  bash smoke/run.sh "gpu-$p" "tests/fixtures/$p.gfx950.co" "--$p"  # optional
done
python3 tests/profile_controls.py
```

| One workgroup | What Lean checks | Hardware interpretation to review |
|---|---|---|
| `exchange`, 128 lanes | [Encoding blocks, table addresses and events](examples/ExchangeProfile.lean); [publication, packet dataflow and output/frame](examples/ExchangeResult.lean). Three GETPC/add/carry displacements must resolve to the imported read-only table columns. Check every register operand, table offset after masking, both spill pairs and dense output layout. Replay register/spill dataflow on either side of the barrier, scattering LDS packets in arbitrary writer order. | Dispatch packet and kernarg pointers in s[0:1]/s[2:3], packed local IDs, dimensions `(128,1,1)` and zero reserved dispatch bits, non-wrapping aligned 2048-byte buffers, 18432 bytes of LDS. Waits drain the named operations, the barrier synchronizes both waves, and ordered same-lane DS operations to the private slot forward its value (notably the first spill/reload has **no** intervening LGKM zero wait). |
| `mfma`, 64 lanes | [Encoding, registers and B offset](examples/MfmaProfile.lean); [inverse fragment mapping and integer result](examples/MfmaResult.lean). For all packed signed-byte inputs every stored word at `4*(16*(row/4)+col)+row%4` represents the mathematical 32-term dot product; its magnitude is ≤524288, so there is no signed i32 overflow. Frame beyond the 256 output words is preserved. | Two independent aligned 1024-byte buffers, full wave, little-endian packed inputs; `v_mfma_i32_16x16x32_i8`, zero accumulator and modifiers, four i32s per lane, and the encoded dependency delay. The assumed MFMA lane/byte routing is in `slot`; the math spec does **not** assume a correct whole GEMM. |

To rebuild these inputs, use the same `hipcc --genco` and unbundling commands as for `tile`, substituting `smoke/mfma.hip` or the `smoke.hip` snapshot from `bash check.sh NEW_DIR` (which places `plans.hpp` beside it). A different compiler can legitimately produce an unsupported instruction sequence.

These proof profiles bind a complete supported encoding sequence, then apply **reviewed block semantics**. They do not prove an arbitrary LLVM lowering or derive the block summaries from a separately verified AMD ISA. Alternate equivalent encodings may be unsupported. `fragment` remains plan-only. See [VALIDATION.md](VALIDATION.md) for the independent device oracles and binary controls.

**Progress and reuse.** [`Packets.lean`](RocmLeanVerify/Packets.lean) separates ordering on completed traces from progress. For a finite uniform straight-line event list and fixed participants, each wave tracks a PC and two outstanding counts. If a count is nonzero a retire step exists; otherwise a wave at the minimum PC can take its next instruction (all peers have reached/passed it if it is a barrier). Each one-wave step strictly reduces the group sum of `2*remaining + VM + LDS`. Thus a nonterminal group cannot be stuck or take unboundedly many counted steps. Transfer to hardware requires scheduling/retirement fairness: indefinite idle ticks are not steps. `premature_reuse` constructs a two-wave execution in which an old read is still pending when the other wave overwrites; `retired_before_reuse` proves that draining the read and crossing a barrier prevents it. This is not a liveness proof for divergent waves.

## Bounded plan input and verdicts

`bash check.sh NEW_DIR candidate.json --plan-exchange` (or `--plan-fragment`) checks a **data-only** candidate against the operator-selected frozen spec. JSON has exactly `rows` (128 or 64 `[source,put,get]` byte-offset triples) and `body` (at most 64 strings: `load`, `put`, `get`, `store`, `waitVM`, `waitLDS`, `barrier`). Positive certificates prove `Correct candidate expected`; this path never dispatches the candidate. [`tests/plan_controls.py`](tests/plan_controls.py) constructs valid reversed-slot layouts, wrong sources and unsupported operations.

| Gate result | Meaning |
|---|---|
| 0, `CPU.sha256` | Certificate compiled by pinned Lean and axiom audit passed. |
| 20, `unsupported` | Encoding, ABI, or plan grammar outside this profile. For code mismatches `pc` is the ELF address of the first differing **encoding word**, which can be an operand word. |
| 21, `refuted` | Computed mismatch with the selected contract (lane, access PC/offsets where applicable), not necessarily a failure of every conceivable equivalent contract. A diagnostic is not a positive proof certificate. |
| 22, `unknown` | No certificate established; do not infer an incorrect kernel. |
| 124, `timeout`; other tool failures | No authorization. Inspect the failed stage rather than interpreting it as a counterexample. |

## LDS extraction and trust boundary

The library extracts storage and ordering checks from [Evox's gfx950 task at `3211639`](https://github.com/zirui/evox/blob/321163989ad16bcc5f23778711dd3d654c679530/tasks/gfx950_gemm/task.md).
The smoke reruns the proofs. A [trusted emitter](smoke/Emit.lean) takes the same
plans and their proofs and generates HIP. [Observed bitwise results](VALIDATION.md)
are not a proof of machine-code equivalence or floating-point correctness.

## Global-copy provenance

[The FP4 shuffle case](COPY.md) checks which input dword supplies each output dword, not just whether both addresses fit. Lean replays the active lane's compiled load/store window under reviewed live-ins. It distinguishes an in-bounds wrong row on a wide packed tensor; the original production launcher and a source-stride control were tested on MI355X. The finite proofs replay on CPU in `check.sh`.

## Raw-buffer descriptor capacity

[`Descriptor.check`](RocmLeanVerify/Descriptor.lean) replays a bound scalar machine-code slice to extract the byte length used by a gfx950 raw-buffer load. Check an independent half-open interval: return covered, the first missing byte, or unknown. The [MXFP8 example and node-019 controls](DESCRIPTOR.md) distinguish a truncating 4 GiB multiply from a saturating implementation on the actual ELFs; neither outcome certifies the whole kernel. A [generic straight-line window checker](DESCRIPTOR.md#across-entries-straight-line-srd-windows) extracts the SRD slice without an entry fingerprint; E5M2 GEMM refutes the tile extent at 4 GiB, while two rebased MXFP6 quantization entries cover their specified windows.

## Advisory LDS bank analysis (not an authorization gate)

[`b128Excess`](RocmLeanVerify/Lds.lean) takes **64 aligned 16-byte slot indices** for a single DS read/write. It implements the [TileCert CDNA4 half-wave model](https://github.com/djsaunde/tilecert/blob/9d410a0/TileCert/Hardware/AmdLdsModel.lean) for b128 only; no TileCert dependency. Do not use it for masked waves, other widths, atomics or timing. `Checks.lean` proves that swizzling both sides of `fragment` preserves its original transpose contract and that a write-only swizzle fails. **Zero model excess is not a hardware guarantee**: see the [MI355X counterexamples](VALIDATION.md#lds-bank-model-on-production-code).

```bash
bash check.sh cpu                               # LEAN_BIN as above, fresh directory
LEAN_PATH="$PWD/cpu" "$LEAN_BIN" --run examples/LdsReport.lean
bash check.sh cpu-ex tests/fixtures/exchange.gfx950.co --exchange
LEAN_PATH="$PWD/cpu-ex" "$LEAN_BIN" examples/ExchangeLds.lean
OBJDUMP=/opt/rocm/llvm/bin/llvm-objdump bash examples/scan_lds.sh transpose.hsaco cpu
```

`scan_lds.sh ELF` inventories static `ds_*` sites via LLVM, not executions. The optional `cpu` argument evaluates a narrow performance profile: the Primus-Turbo Bytes16 transpose with `(M,N,batch)=(16,16,1)` and a `(256,1,1)` block. The importer checks a normalized fingerprint of the complete entry and extracts the two layout literals, rather than guessing addresses from a mnemonic or recognizing a file name. A changed register/opcode or missing symbol is unsupported (20); the other entries are inventory only. Neither this report nor its hardware smoke proves Primus kernel correctness. The separate exchange report uses its existing ELF certificate and prints each actual spill/stage site and wave.

A [follow-up discovery scan](SCAN.md) uses live wave addresses without new kernel fingerprints. It records a **4 GiB raw-buffer extent correctness defect** in Primus-Turbo MXFP8 GEMM, an MXFP6 bank-conflict candidate, and a transpose rewrite whose counter improvement did not translate into a material latency win.

[Non-JAX kernel census and verifier coverage](NONJAX.md): every first-party source file is accounted for; actual ELF binding, whole-entry eligibility, and numerical findings have separate denominators. Includes cross-entropy and sparse-MLA empty-tile counterexamples and controls.

[Corpus scan and new defects](CORPUS.md): all 53 in-scope native Primus-Turbo translation units, Triton/Gluon/FlyDSL artifacts, and controlled MI355X reproducers for strided group offsets, aligned reduce workspace and a lost HipKittens graph launch. Static inventory, live wave samples, numerical checks and proofs have separate coverage counts.

## TODO

- Broaden the machine semantics beyond reviewed block profiles: derive the address and sync summaries from smaller instruction rules, track EXEC/divergence, nonzero waits and multiple workgroups; justify any new ABI/target independently.
- Connect concrete hardware fairness and visibility assumptions to the abstract progress and phase model; extend retirement to overlapping software-pipelined buffers and differing wave roles.
- Extend the integer microtile to a K-loop/epilogue or a floating-point kernel with an explicit rounding/error contract. No full production GEMM or attention theorem yet.
