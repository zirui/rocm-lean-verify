# MI355X validation

## Two-wave exchange, MFMA and progress — 2026-12-10 UTC

All three final runs went through login 007 to Crusoe compute 179, job 401888, MI355X GPU 7 (`0003:00:04.0`, `renderD184`), using the isolated device, compiler image and Lean binary described below. Before each launch we checked GPU utilization, VRAM and mapped KFD PIDs. A nonzero utilization snapshot stopped one attempted follow-up before dispatch; a later idle check succeeded. GPUs 0–5 were in use and not exposed to the test container.

| Audited ELF (SHA-256) | Device observation, two seeds each | `GPU.sha256` digest |
|---|---|---|
| `exchange.gfx950.co` `d9ce7c0776910e929b28b52c49877e3306b097202f918b42f43d1f95394e5876` | 128 lanes × 16 bytes; dense identity, guards and input intact | `a5f8b50e17407ea477529acafae36f3eddf31fa140221d3aa4bd658a7725a58b` |
| `mfma.gfx950.co` `fe01b333359c529f794d7fbd9bda7c9d5e22884a4d09dd8844f56b3731dc6a23` | 16×16×32 signed INT8; all **512 observed i32 results** over two launches matched CPU triple-loop GEMM; guards and input intact | `f6a08b230433c2a3bfb82838ab68c8fa72c95ea742d1f03f20b72f63c51e7e5f` |
| `tile.gfx950.co` `067c97f2c43bc792acf97212d90079d37f6a171f94a5027e07e46d78dcfe0a11` | 64 lanes × 4 bytes; original swizzle regression | `f754c92e5425ae32035f824228939617497cc494355fcc160cfafbc5fdf2e0de` |

`hipModuleLoad` read the copied, hashed ELF for each object run. The legacy HIP `exchange` and `fragment` smoke also passed alongside each. The exchange and MFMA gates each audited 32 declarations, tile 30; the axiom allowlist was **not** widened. `lake build` for the base, packet and diagnostic modules and a fresh legacy gate passed. The original exchange entry is 316 bytes with a separate 1536-byte table; recompiling the current harness gave a different whole-file hash but *identical imported entry words, addresses and table*, and the rebuilt ELF passed the proof. The MFMA entry is 64 bytes. The older `16x16x16i8` intrinsic failed gfx950 instruction selection; all reported MFMA results use the supported `16x16x32_i8` form instead.

**Discriminating controls, CPU only:** changing exchange lane 0's aligned source from 1024 to 1008 refuted its plan binding (PC 9068); changing B's load offset 512→504 refuted the MFMA operand binding (PC 5660). Replacing the barrier, changing MFMA modifiers or storing a different register tuple was *unsupported*, not a numerical counterexample. Both JSON tasks accepted alternate reversed-slot plans, rejected wrong sources with a lane witness and rejected an unknown op. The original tile mutation suite passed. In separate disposable checker copies, a shortened real timeout returned 124, an unestablished certificate returned 22, and a mismatched checker executable returned 1; none produced an authorization manifest. No negative control ran on hardware.

**Proof versus evidence:** the progress/reuse results quantify over the abstract fixed-participant model, not observed timings. `exchange_final` uses reviewed block effects and complete uniform executions; `exact_integer` uses the stated signed-byte MFMA lane routing, not a measured tolerance. Lane/register layouts can be cross-checked against [AMD's matrix instruction calculator](https://github.com/ROCm/amd_matrix_instruction_calculator/tree/94b1f16bf3a2c7089f0f3ec0b3eb303396a18776) for the same CDNA3 instruction form; the actual gfx950 check above is independent device evidence, not a proof of CDNA3/CDNA4 equivalence.

## Initial gfx950 transfer code object — 2026-12-10 UTC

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
