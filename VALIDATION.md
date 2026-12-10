# MI355X validation

## gfx950 code object — 2026-12-10 UTC

On Crusoe login 007 / compute 179, GPU 7 (`0003:00:04.0`, `/dev/dri/renderD184`) showed zero use/VRAM and no mapped workload PID in repeated snapshots. Only its render device and `/dev/kfd` were passed to the test container. HIP reported exactly one AMD Instinct MI355X, `gfx950:sramecc+:xnack-`. No other workload was stopped. HIP 7.15.26333, AMD clang 23.0.0git `8f497e0992fb7513f7f78a6f6b6f1056c375e961`, image ID `725f5efc888c852740ad08ac6c6b1f7048b9a74b16cb40d0f5b746c5e6efe0d4`.

The [4368-byte fixture](tests/fixtures/tile.gfx950.co) was compiled from `smoke/tile.hip` and unbundled as described in the README. The imported `tile` symbol was 48 bytes / nine instructions. Pinned Linux Lean 4.24.0 checked the actual words, independent two-row spec, and final-memory theorem. The 25-declaration audit passed; `object_result` uses `propext` and `Quot.sound`. The harness loaded the copied ELF with `hipModuleLoad`, dispatched one wave and compared output, input and guards for both seeds. `exchange` and `fragment` remain **plan proofs plus smoke**, not ISA proofs.

```text
PASS exchange lanes=128 bytes=2048 seeds=2 bitwise+guards+input
PASS fragment lanes=64 bytes=1024 seeds=2 bitwise+guards+input
PASS tile lanes=64 bytes=256 seeds=2 bitwise+guards+input
```

| Artifact | SHA-256 |
|---|---|
| `kernel.co` (imported and dispatched; committed fixture) | `067c97f2c43bc792acf97212d90079d37f6a171f94a5027e07e46d78dcfe0a11` |
| `CPU.sha256` | `b354828c0adca4f27f81290c152aca4fcb69025392d37b4dc55e6388fef52c0b` |
| `GPU.sha256` | `447ea327f7100309b93ffda86fe5f38264893ec3ba5c6a5c1735224c50680577` |
| `observations.log` | `4a82a62bb2648ed1b2557634c99c7dcb394c7b3280901e4fd7c92cfaada7027c` |

`lake build` and the CPU-only legacy gate passed separately. The [CPU controls](tests/object_controls.py) changed only machine bytes: XOR 16 → 8 was a supported but wrong mapping (lane 0 would read word 8 instead of 16); VM wait → nop and store data v1 → v0 were unsupported sequences. All three failed the proof gate before header/manifest publication; **no mutant was dispatched**. The XOR-8 ELF passed the unchanged verifier against a second independently supplied spec. These checks do not validate every interpretation of the ISA or every ELF loader behavior.

## Historical: plan validation — 2026-12-04 UTC

**Result:** both checked plans passed a fresh hardware smoke. A clean copy of the release's proof sources, checker, emitter and HIP harness ran `lake build`, then `bash smoke/run.sh /tmp/observed`. The gate built fresh proof objects, audited 22 named declarations, and only then generated `plans.hpp`, compiled for `gfx950` and launched the two kernels. This report and its README link were added after the run; no tested code changed.

| Kernel | Output contract | Observed |
|---|---|---|
| `exchange` | Identity through a cross-wave staged exchange | 128 lanes × 16 bytes; both seeds passed |
| `fragment` | Transpose 16 × 4 packets to 4 × 16 | 64 lanes × 16 bytes; both seeds passed |

```text
PASS exchange lanes=128 bytes=2048 seeds=2 bitwise+guards+input
PASS fragment lanes=64 bytes=1024 seeds=2 bitwise+guards+input
```

The harness checked 384 packets (**6,144 output payload bytes**) across four one-block launches, plus the output guards and the original input including its guards. Launch counts follow from the executed two-seed loop, not a profiler. Independent inspection of the generated 192 address triples confirmed alignment, bounds, unique staged ownership and the required `read → writer → source` for every output. All 128 exchange reads used the other wave's writer; 60 of 64 fragment outputs moved from their original positions. No mutant was dispatched.

**Target and software:** one physical AMD Instinct MI355X; wave64, `gfx950:sramecc+:xnack-`. The unmodified HIP API reported the board name and runtime/driver version `71626385`. The compiler was HIP 7.16.26385, AMD clang 24.0.0git `d6f6cb691863e9258034ab48c1dfce21689d5606`. The Linux/amd64 userland was `rocm/primus@sha256:79629b5e5ba4fcfef1d49cfd9dc5247681243437e7fd1db815279870f41c1b3c` (registry content digest, not a publisher signature). Its HIP SDK is under `/opt/venv/lib/python3.12/site-packages/_rocm_sdk_devel`; it was used only for the compiler and runtime. A read-only official Lean 4.24.0 distribution supplied the checked binary identified in the [reproduction instructions](README.md#reproduce-the-checks).

| Positive-run artifact | SHA-256 |
|---|---|
| Plan data and independent specifications, `examples/Plans.lean` | `b7e208a3e9e6e77593b21eeedb14d0bccfc162e282ce3ccb74c556b1870251ab` |
| Binding and rejection proofs, `examples/Checks.lean` | `322266a9aee2e33ebfc5592202ee532e2a25f40a7ff186db502e44b33b21b035` |
| `CPU.sha256` (sources, proof objects, checker identity, audit and generated header) | `20a0d7016d9c8a54c9a7d5ec0d5b9edf430903117d60712b45e97084cbefc338` |
| Generated `plans.hpp` | `dd34c6b78d49ec344868d3fd2ceddbfc40eac823f7973341909400ad5d5c7492` |
| Linked executable | `bfcd3bae14771c3e76d36f2bb5be7321ad66e6c88adb99aba55e7a71ab92d73a` |
| `observations.log` | `c78a45d50af3607a89826f641b0fab647845fedde4bc53dea71c24b444a67a30` |
| Completed `GPU.sha256` | `84c1e14cf7b8e7942c3478086e5f19e012c4ac6f46857a4f93cab99764ff8463` |

**Fail-closed controls.** In separate CPU snapshots, replacing `exchange_checked` with a same-typed axiom failed the allowlist, and deleting `missing_barrier_rejected` failed the explicit audit. A wrong but aligned exchange source failed its binding proof; an unknown operation failed elaboration. No control produced a header, reached the compiler or authorized a case. These failures are distinct from the 11 *proved negations* in `Checks.lean`. Separately, on the same board a HIP 7.2.4 userland reported `AMD Radeon Graphics`; the unmodified validator returned 2 **before any project dispatch**, retaining diagnostics but no `GPU.sha256`. That is an identity-gate rejection, not a GPU pass or a numerical counterexample.

These observations qualify this input set, these two plans and this software/device pairing only. They do not prove preservation of the Lean semantics by HIP/LLVM, machine-level wait/barrier ordering, or correctness for arbitrary inputs or future runs.
