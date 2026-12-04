# rocm-lean-verify

A Lean 4 library for checking which writer supplied a GPU read and whether its write
completed before the read. Two in-bounds reads can fetch packets from different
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

## Extraction review and trust boundary

The library extracts storage and ordering checks from [Evox's gfx950 task at `3211639`](https://github.com/zirui/evox/blob/321163989ad16bcc5f23778711dd3d654c679530/tasks/gfx950_gemm/task.md).
The smoke reruns the proofs. A [trusted emitter](smoke/Emit.lean) takes the same
plans and their proofs and generates HIP. [Observed bitwise results](VALIDATION.md)
are not a proof of machine-code equivalence or floating-point correctness.

## TODO

Not implemented here:

- Accept a bounded external plan as data against a frozen, task-owned spec. Report
  proved, refuted (with a witness), unknown, unsupported, timeout and tool failure separately.
- Track participating waves and buffer retirement across epochs. Prove reads finish
  before reuse; reject a plan that overwrites the buffer too early.
- Validate the actual emitted gfx950 code object against the plan's addresses and
  ordering for the supported transfers. A hash or a matching mnemonic is not enough.
