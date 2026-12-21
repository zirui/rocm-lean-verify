# Checking a gfx950 raw-buffer extent

Does the length **actually installed in the SRD** cover an independently specified interval? [`Descriptor.check`](RocmLeanVerify/Descriptor.lean) takes scalar live-ins, a bound list of instruction words, and `(start, byteCount)` relative to the descriptor base. It returns `none` (unknown), `some (length, none)` (covered), or `some (length, some byte)` (refuted). `covered` proves that a covered interval contains only byte indices below the length; `witness` proves the reported byte belongs to the required interval but not the descriptor. Empty intervals and nonzero starts are supported. Bounds use `Nat`; scalar machine arithmetic uses 32-bit words.

## First A descriptor in Primus-Turbo MXFP8 GEMM

The [example binder](examples/check_mxfp8_extent.py) checks one **capacity obligation**, not an entire GEMM. At the first A `buffer_load_dwordx4 ... lds`, for E4M3×E4M3→FP16, `pid_m=0`, `N=16`, the required A tile is `[0, min(M,256) * K)` bytes: contiguous rows, one byte per element. This specification does not read the candidate's descriptor or any profiler output.

1. The ELF importer checks the gfx950 profile, reads the named function and `.kd` from loadable segments, rejects relocations, and resolves the descriptor entry pointer. The binder pins the **whole entry and dispatch descriptor** by SHA-256, excluding only the checked relative entry pointer and one opcode byte with two explicitly allowed multiply encodings. The fingerprint chooses instruction offsets, **not a length or a verdict**. Any unreviewed change to the context, operand registers, or consuming load is `unknown`.
2. Lean decodes the actual reaching definitions of the SRD: scalar subtraction, low/high multiply, and (in the control) unsigned compare and conditional select. It checks the raw config literal and its destination, reads the SRD group from the consuming MUBUF encoding and uses that group's `base+2` SGPR. The original slice keeps the low product; the corrected slice selects it only when the high product is zero, otherwise `0xffffffff`. No caller-supplied length, source-level `fixed` flag, or observed `s2` participates.
3. A probe proposes the length and verdict. **Before reporting pass or refutation**, the tool kernel-checks `site_result : result = some (length, missing)` with `by decide +kernel`. A fresh output directory holds the copied ELF, its hash in the generated source, the load PC, selected offsets/words and `Certificate.lean`. Replaying the certificate alone checks the slice; to recheck the binding, run the binder on the ELF. `0` = covered, `21` = refuted with first missing byte, `22` = unknown/no certificate. Bad CLI input or tool failure is not a verdict.

**Trust boundary:** the ELF reader, two reviewed reaching-definition slices and their live-in interpretation are trusted. In these entries the initial kernarg load supplies `s48=M`, `s50=K`; `s22` is the selected row origin. The check is conditional on reaching the load at `s22=0` and on a raw, zero-stride byte buffer with the expected A base. It does not prove workgroup scheduling, base-pointer provenance, backing allocation size, effective lane offsets, other descriptors, or correctness of the entire fixed kernel. Unmodeled instructions may be left out of a slice **only by a binder that establishes they cannot affect the result**; handing the decoder arbitrary selected words does not establish that.

## MI355X evidence (Crusoe 019)

Tested the actual embedded ELFs of `gemm` and the A-only saturation control from the [holdout experiment](SCAN.md), not reconstructed assembly. Both use Primus-Turbo `c64aea793f2c`, ROCm 7.2, K=8192. The independent window is 2,097,152 bytes in all six cases. Hardware oracle: compare every FP16 element to 8192 for all-one operands and scales.

| M | Original: decoded bytes / verdict | Control: decoded bytes / verdict | Wrong output elements: original / control |
|---:|---|---|---:|
| 524272 | 4294836224 / pass | 4294836224 / pass | 0 / 0 |
| 524288 | 0 / refuted, byte **0** | 4294967295 / pass | **4096** / 0 |
| 524304 | 131072 / refuted, byte **131072** (first byte of row 16) | 4294967295 / pass | **3840** / 0 |

At M=524288, ROCgdb broke on `s22 == 0`, **not** on the expected descriptor value. At PC `0x5f64` (original) and `0x5f70` (control), `s2` was respectively `0` and `0xffffffff`; `s3=0x20000`, `s48=524288`, `s50=8192` and full EXEC in both. Only physical GPU 7 (`0003:00:04.0`) was used. [Saved certificates and observations](tests/captures/mi355x/descriptor/); full binaries, builds and logs: `/shared_nfs/zirui/experiments/srd019-6ca57p/`.

**Discriminating CPU controls:** replacing just the original low-product opcode with the allowed high-product opcode gives length **1** and refutes at byte **1** at the wrap. An unknown producer opcode and redirecting the load to another SRD both return 22, without a certificate. No mutated ELF is dispatched. [Generic tests](tests/Descriptor.lean) also use a different SRD group (`s[8:11]`), unknown live-ins and nonzero/empty intervals.

## Replay

On Linux with the pinned Lean binary and pyelftools, use an output directory that does not exist:

```bash
bash check.sh cpu
export LEAN_PATH="$PWD/cpu"  # LEAN_BIN is the same pinned executable used by check.sh
"$LEAN_BIN" tests/Descriptor.lean
# Replay the captured slices without a GPU or access to the original ELFs:
"$LEAN_BIN" tests/captures/mi355x/descriptor/Before.lean
"$LEAN_BIN" tests/captures/mi355x/descriptor/After.lean
# Re-extract and check the binding to the actual code objects:
python3 examples/check_mxfp8_extent.py bad.hsaco   524288 8192 result-before  # exit 21
python3 examples/check_mxfp8_extent.py fixed.hsaco 524288 8192 result-after   # exit 0
"$LEAN_BIN" result-after/Certificate.lean
LLVM_OBJDUMP=/opt/rocm/llvm/bin/llvm-objdump python3 tests/descriptor_controls.py bad.hsaco fixed.hsaco
```

For the measured executables, copy `gemm` / `gemm-control` from the holdout directory, or rebuild `smoke/primus_gemm.hip` and the scratch control per [SCAN.md](SCAN.md#reproduction). Unbundle the **embedded** object of each host binary (here `x=bad` or `fixed`):

```bash
B=/opt/rocm/llvm/bin
"$B/llvm-objcopy" --dump-section .hip_fatbin="$x.bundle" "$x" "$x.copy"
"$B/clang-offload-bundler" --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx950 --input="$x.bundle" --output="$x.hsaco"
```

An equivalent but differently compiled entry may return `unknown` from the fingerprint binder; do not relax the binding to get a pass. The capacity checker itself does not authorize a GPU dispatch.

## Across entries: straight-line SRD windows

[`check_srd_window.py`](examples/check_srd_window.py) takes an ELF, symbol, fresh output directory, entry-relative instruction offset, required byte start/count and `SGPR=value` live-ins. From the offset it finds the **first buffer instruction**, takes the actual consumer's SRD and walks backwards over ordinary SGPR writes to find its length and raw config. There are no kernel names, producer offsets or entry hashes in the algorithm. It checks contiguous LLVM-disassembled words against the imported entry bytes; a gap, branch, unknown opcode, unsupported reaching definition or missing input is `unknown` (22), not a pass. Exit 0/21 requires Lean to check the emitted equality. The existing fingerprint binder remains useful for its reviewed saturating control.

**What is still manual:** review the window start, the meaning of its live-ins, and the tile specification for the particular build. The claim assumes execution runs straight through that window, with no pending writes to its live-ins, and a zero-stride raw descriptor with the intended base. It is not a CFG, effective-address, allocation, or dispatch proof. A certificate for a different caller-supplied interval or register assignment says nothing about the intended tile. Do not transfer these offsets/arguments to another build without review.

**Experiment (same pinned Primus source):** Three production entries with an independent obligation each, one site per entry, three shapes per site: **7 covered, 2 refuted, 0 unknown**. One separately compiled saturation control: **1 unknown** at the boundary (`s_cselect_b32` is outside the generic slicer). These are selected capacity cases, not a blind corpus-wide accuracy estimate.

| Selected first input SRD | Independent obligation relative to tile base | Result in below / equal / above **total operand** 4 GiB cases |
|---|---|---|
| E5M2×E5M2→FP16 GEMM, first A tile | `N=16, K=8192`, row origin 0; 256 rows of one-byte A: `[0,2097152)` | `M=524272/524288/524304`: covered / first missing byte 0 / first missing byte 131072 |
| BF16 dual MXFP6 BiasGelu, col sum enabled | Full 64×128 patch at block `(1,0)`; last row starts at `2*63*N`, needs `2*128` bytes | `M=131072, N=16352/16384/16416`: all covered |
| BF16 dual MXFP6 BiasGeluBackward, col sum enabled | Same origin in **block** units, width 64 instead of 128: last row needs `2*64` bytes | Same shapes: all covered (input SRD only, not aux) |

For quantization the last row is the furthest required row; the positive strides make coverage of its last byte sufficient for the *capacity* of every earlier row. The first full patch in this workgroup is rebased, so a 4 GiB **tensor** does not require a 4 GiB **SRD**. We did not run these covered cases on the GPU. For GEMM, we dispatched the actual E5M2 launcher on node 019 GPU 7 only: **0 / 4096 / 3840** FP16 outputs differed from 8192. Saturating A's descriptor alone restored **0 / 0 / 0**. This extends the known defect to another specialization, not another root cause. [Three replayable boundary certificates and six device results](tests/captures/mi355x/srd-window/).

**Replay:** use the Linux environment above, `LLVM_OBJDUMP=/opt/rocm/llvm/bin/llvm-objdump` (export it). On CRS, `original.hsaco`, `control.hsaco`, the E5M2 runner/source and all nine certificates are under `/shared_nfs/zirui/experiments/extent-holdout-BKMGLz`; `quant.hsaco` is under `/shared_nfs/zirui/experiments/lds-holdout-vHV0Ud`. The E5M2 runner uses `float8_e5m2` and byte `0x3c` for one instead of `float8_e4m3` and `0x38` in [the launcher test](smoke/primus_gemm.hip); otherwise build, unbundle and run as in [SCAN.md](SCAN.md#reproduction).

```bash
G=_ZN12primus_turbo5turbo51turbo_gemm_mxfp8_256x256x128_16x16x128_4wave_kernelINS_13float8_e5m2_tES2_6__halffEEvPKT_PKT0_PKjSB_PT1_jjj
Q=_ZN12primus_turbo12_GLOBAL__N_121quantize_mxfp6_kernelI12hip_bfloat16Lb1ELb1E
for m in 524272 524288 524304; do
  python3 examples/check_srd_window.py original.hsaco "$G" "g$m" 0x2a0 0 2097152 48=$m 22=0 50=8192  # 0, 21, 21
done
for spec in '128 1 0x7c' '64 2 0x78'; do
  set -- $spec; entry=${Q}Li${1}ELNS_13MXFP6PrologueE${2}ELb1EEEvPKT_S6_S6_PhS7_S7_S7_Pfiiii
  for n in 16352 16384 16416; do
    python3 examples/check_srd_window.py quant.hsaco "$entry" "q$1-$n" "$3" $((2*63*n)) $((2*$1)) 9=$n 2=1
  done
done
for cert in tests/captures/mi355x/srd-window/*.lean; do "$LEAN_BIN" "$cert" || exit 1; done
```

In these quantization windows `s9=N` comes from the second word of the kernarg load at `0x40`, and `s2=workgroup_id_x=1`. In the GEMM window `s48=M, s22=pid_m=0, s50=K`. These are input interpretations, **not** caller-supplied descriptor lengths. CPU controls in `tests/descriptor_controls.py` replace a low multiply by a high multiply (witness changes), overwrite an SGPR pair, insert a branch, or start mid-instruction (no certificate).
