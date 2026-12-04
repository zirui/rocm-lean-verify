# rocm-lean-verify

A standalone Lean 4 library for two questions about a staged GPU transfer: **which writer supplied this read?** and **under which wait and barrier laws must the write have completed?** An answer is a theorem about an explicit plan, not a pass/fail result inferred from a GPU run.

## Use the library

`lake build` builds `RocmLeanVerify` with the toolchain in `lean-toolchain` (Lean 4.24.0); there are no external Lean packages. In a downstream Lake project, add this repository as a dependency at your reviewed revision, then `import RocmLeanVerify`. For example, given a neighboring checkout, use `[[require]]`, `name = "rocm-lean-verify"`, `path = "../rocm-lean-verify"` in `lakefile.toml`.

```lean
import RocmLeanVerify
open RocmLeanVerify

-- Two 8-byte writes in a 64-byte allocation, with a 4-byte alignment requirement.
-- The sole reader asks for payload 11, at byte 12 (the second writer).
example : Storage 64 8 4 (P := 2) (R := 1) (fun i => 12*i.val) (fun _ => 12)
    (fun i => i.val+10) (fun _ => 11) := by decide
```

| Result in [`RocmLeanVerify.lean`](RocmLeanVerify.lean) | Meaning |
|---|---|
| `Owned`, `byte_owner` | Half-open intervals of a positive width in one allocation are aligned, in bounds and pairwise disjoint. Any common byte implies equal writers. Unwritten bytes and empty maps are allowed, but width and alignment must be positive even for an empty map. |
| `Storage`, `storage_read_bounds`, `producer_payload` | Every read matches a writer's vector start **and** an independently required symbolic payload. Reads inherit access bounds/alignment; any writer at that start supplied the required payload. Readers may repeat. |
| `Ready`, `ready_before_consume` | A matching zero wait strictly between an issuing operation and its consumer forces completion before consumer issue **in that wave**, under `Execution`. |
| `Published`, `published_before_consume` | A producer-side drain followed by a uniform full-workgroup rendezvous before a read gives completion-before-issue across the two waves. `lockstep` witnesses consistency, not actual hardware timing. |

These schedule predicates take **positions** in an actual event list. The core is parameterized by counter class and wave type, and distinguishes control return from effect completion. It assumes a finite uniform trace, in-wave issue order, return/completion after issue, class-specific zero drains and full barrier arrival before any wave returns. It does not infer that a HIP program satisfies those laws.

## Two checked transfers

[`examples/Plans.lean`](examples/Plans.lean) defines the plans, the separate output contracts and `Correct p spec`. Each source and LDS address is a **byte** offset. Each participating lane moves a single 16-byte packet, to its own dense output position. The proposition requires a nonempty block and checks all input accesses, staged ownership and exact read provenance, and the four data operations and three ordering edges in the actual body. `published_payload` joins a read's writer and expected source to publication order; `dense_output` gives a unique output owner for every byte.

| Plan | Required output | How the plan implements it |
|---|---|---|
| `exchange`, 128 lanes | Identical packets in identical order | Each wave loads the opposite half, stages at its own lane and gathers from the other wave. |
| `fragment`, 64 lanes | Transpose a 16-row × 4-column matrix **of packets** into 4 × 16 | HEIR's B producer writes row-major packets; consumer lane `l` gathers row `l % 16`, column `l / 16`. Only one wave and one physical B tile are taken from HEIR; this is not a GEMM. |

[`examples/Checks.lean`](examples/Checks.lean) proves the two `Correct` propositions about **those values**. Eight negative controls prove their *negations*: overrun at lane 127, unaligned lane 0, overlapping writers 0 and 1, wrong in-bounds source for reader 0, wrong in-bounds transposed gather for reader 1, missing/wrong VM wait and missing barrier. The last three are counterexamples to the specified protocol, **not** observed hardware races. Additional empty-domain tests admit a legal empty storage map, reject zero width or alignment independently, and reject every zero-lane executable plan. A failed proof attempt, unsupported program, stale/wrong tool, timeout or tool error is *not* a checked counterexample and never qualifies a GPU run.

The [MI355X validation record](VALIDATION.md) reports the two observed hardware results, the identity-gate rejection, software and artifact pins.

## Reproduce the checks

Use an operator-controlled official Linux x86-64 [Lean v4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) installation. The stricter release gate (unlike ordinary `lake build`) checks the actual `bin/lean` SHA-256 `8fadc3ed92cc9decb94c96ee9c0876e91e03a3a5e69138f32114f02789e2766c` and commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. Give each command a **new**, private directory under an existing parent.

```bash
export LEAN_BIN=/path/to/lean-4.24.0-linux/bin/lean
bash check.sh "$PWD/cpu-result"
(cd cpu-result && sha256sum -c CPU.sha256)
```

This starts from source snapshots with fresh imports, treats Lean warnings as errors, and audits the 22 release declarations explicitly named in [`examples/Audit.lean`](examples/Audit.lean), including both required plan bindings, the rejection theorems and the proof-bearing `lockstep`. This list is independent of the sources defining the proofs. Only `propext` and `Quot.sound` are allowed. All proofs are kernel checked; there is no solver, `sorry`, `native_decide`, or third-party checker. The gate then emits `plans.hpp` through a function that takes both the actual plan and a proof of `Correct` for its specified output contract. Its evaluator is a *trusted code generator*, not an additional proof rule.

**Optional hardware smoke.** In an approved HIP development userland with a matching host driver, `hipcc`, coreutils, bash, the pinned Lean installation and **exactly one authorized, isolated MI355X** visible to HIP:

```bash
export HIPCC="$(command -v hipcc)"
bash smoke/run.sh "$PWD/gpu-result"
(cd gpu-result && sha256sum -c CPU.sha256 && sha256sum -c GPU.sha256)
```

The smoke repeats the CPU gate before compilation; it never accepts an existing `plans.hpp` or dispatches a rejected plan. [`smoke/Emit.lean`](smoke/Emit.lean) emits per-lane triples `(source, putAt, getAt)` and HIP statements for the plan's operation list. The HIP bridge scales the checked byte offsets by `sizeof(Packet) = 16` to index packet arrays, launches one block with exactly the proved lane count, and uses distinct aligned `hipMalloc` buffers with a one-packet guard at each end. [`smoke/smoke.hip`](smoke/smoke.hip) compares every resulting bit to an independent host oracle, over two indexed input patterns; it poisons each output word with its expected complement, checks guards and verifies the input bytes are unchanged. This is not a benchmark. Archive both manifests, `observations.log`, the generated source/header, binary, and the externally measured container image digest and device authorization for a hardware attestation. The final `GPU.sha256` is published only after successful device checks and observations. Compilation alone is not a GPU observation.

## Extraction review and trust boundary

Source: [zirui/evox `tasks/gfx950_gemm` at `321163989ad16bcc5f23778711dd3d654c679530`](https://github.com/zirui/evox/tree/321163989ad16bcc5f23778711dd3d654c679530/tasks/gfx950_gemm). The original MIT notice is retained in [LICENSE](LICENSE). No Evox checkout, Python judge, HEIR backend, or ROCm package is needed by the Lean library.

- **Extract:** `Layout.lean:256–282` checks aligned, disjoint whole-vector writers and read/payload pairing. `Layout.lean:103–138` and `:191–250` distinguish unique owners from full output coverage. Here alignment is separate from width, writer/reader counts may differ, and byte ownership and unique producer payload follow for arbitrary finite maps.
- **Extract with assumptions:** `Schedule.lean:52–102` (drain classes, `Ready`, `Execution`) and `:111–125` (publication). This library factors out A/B names, GEMM order, epochs and MFMA, retaining just the one-workgroup trace laws needed for the stated edges. It does **not** prove retirement or multi-epoch reuse.
- **Keep the independent binding:** `judge.py:223–232, 308–378, 467–545` binds the selected spec, actual addresses and actual body; `:81–91` audits named axioms. Our release gate specializes that discipline to two Lean-defined transfers. `reference_plan.json:17,20,24` supplies the concrete HEIR access maps in `fragment`. Software declarations, including specs and emitter code, are trusted source; do not execute untrusted Lean files as data.
- **Leave upstream:** HEIR's schema/AST, wave-mask predicates, global GEMM launch arithmetic, K partitions, packing/MFMA target tables, barrier retirement, BF16 numerics, module integration, scoring, image provisioning and cluster controls. They belong to its `task.md` contract. Its previous hardware evidence is not evidence for this package.

**Nonclaims:** no compiler-correctness or emitted-ISA proof; no proof of absolute pointer validity, inter-block races, deadlock freedom, partial participation, cache behavior, floating point, or all ROCm programs. The Lean installation/stdlib and host used to check the snapshot, lowering to C++, compiler/driver, buffer ABI, per-operation bit-preserving transfer semantics and visibility at kernel completion are trusted. Hashes identify artifacts; they are not signatures or proofs. Passing hardware observations cannot authorize an unsupported plan or strengthen the theorems.
