# rocm-lean-verify

A Lean 4 verifier with two distinct proof targets on AMD GPUs:

- **Code object:** check a narrow gfx950 wave64 global-to-global transfer fragment against an independent word-index specification. The proof consumes the actual entry's instruction words. The device test dispatches that same ELF.
- **Plan:** check which writer supplied an LDS read and whether its write completed before the read. These proofs are about explicit Lean plans, not compiled LDS machine code.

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

**What the proof says.** [`Gfx950.lean`](RocmLeanVerify/Gfx950.lean) decodes a kernarg load, a variable sequence of 32-bit immediate XOR/shift instructions on v0/v1, then a fixed waited global load/store and end sequence. Undefined register reads, unrecognized words, or trailing instructions do not match. [`object_checked` and `object_result`](examples/Transfer.lean) prove that all 64 lanes access the specified, aligned, in-bounds input word and their own output word. For arbitrary input and initial word memory, after all lanes' stores retire in **any** order, output word `i` equals the original input at `source i`, and words outside the tile are unchanged. The smoke kernel swaps two fragments per row; it is not a GEMM or a floating-point theorem.

**Trust boundary.** The importer trusts `pyelftools` and a well-formed ROCm-linked ELF (not a security validator). It checks the target profile, reads the named symbols from loadable segments, rejects relocations, checks the 64-byte descriptor profile and resolves its entry back to the code symbol. The hardware interpretation of the supported encodings, loader and dispatch ABI are trusted; see the [AMD ISA documentation](https://gpuopen.com/amd-isa-documentation/) and [AMDGPU ABI](https://llvm.org/docs/AMDGPUUsage.html). The model assumes one `(64,1,1)` workgroup, all lanes active, v0 = local x, s[0:1] = kernarg, two disjoint aligned buffers of at least 256 bytes without base-address wrap or outside interference, and ordinary waited reads/retired stores. This is a final-memory theorem for that fragment, **not** a general GPU progress or scheduling theorem. Compiler output outside the fragment must not be reported as a wrong kernel.

## LDS extraction and trust boundary

The library extracts storage and ordering checks from [Evox's gfx950 task at `3211639`](https://github.com/zirui/evox/blob/321163989ad16bcc5f23778711dd3d654c679530/tasks/gfx950_gemm/task.md).
The smoke reruns the proofs. A [trusted emitter](smoke/Emit.lean) takes the same
plans and their proofs and generates HIP. [Observed bitwise results](VALIDATION.md)
are not a proof of machine-code equivalence or floating-point correctness.

## TODO

1. **Cross-wave code objects:** decode the actual LDS exchange's pointer arithmetic, table loads, vector/DS operations and waits. Prove that its byte effects and read-from relation refine `Storage`/`Published`, rather than matching a barrier mnemonic.
2. **Execution and progress:** model active masks, per-wave outstanding events, visibility, barrier participation and store retirement. Distinguish completed-run results from absence of deadlock; state fairness assumptions. Add a two-epoch overwrite-before-retirement counterexample.
3. **Usable diagnostics and ABI coverage:** separate unsupported code/ABI from a supported semantic counterexample (lane, PC, expected and observed address), timeout and tool failure. Extend only profiles with a reviewed ABI and positive/negative fixtures. Accept bounded LDS plans as data, not Lean code.
4. **Numerical kernels:** first prove one MFMA fragment's lane/register layout, then tile accumulation and an explicit arithmetic contract (bitwise or bounded error). Multi-workgroup, tails and floating-point correctness are not currently covered.
