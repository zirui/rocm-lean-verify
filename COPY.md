# A wrong, in-bounds source in the production FP4 shuffle

**Finding.** For a contiguous packed FP4 weight of shape `(16, 2^32+32)` **bytes** and layout `[16,16]`, the first shuffled tile reads rows with stride 32 rather than `2^32+32`. Both candidate and required addresses are inside the input. Lean identifies the first wrong lane/dword from the compiled load/store window; a separate MI355X run confirms the wrong output of the unmodified C++ launcher. This is a different kernel and cause from the MXFP8 SRD capacity defect. It is a large, unusual but admitted shape, not a claim about common training shapes.

The pinned [Torch binding](https://github.com/AMD-AGI/Primus-Turbo/blob/c64aea793f2c/csrc/pytorch/shuffle/shuffle.cpp#L50-L85) makes the weight contiguous, uses `int64_t` dimensions, and requires M divisible by 16 and packed N divisible by 32. The [device kernel](https://github.com/AMD-AGI/Primus-Turbo/blob/c64aea793f2c/csrc/kernels/shuffle/shuffle.cu#L94-L122) narrows N to `int K_packed` **before** multiplying by the row number. Widening the row number alone cannot recover the lost bits. **Upstream action:** reject/fallback for shapes whose device index intermediates are not representable, or widen the full tile/index path. The one-expression control below is not a complete repair: tile counts and destination arithmetic also need review.

## What Lean checks

[`Copy.replay`](RocmLeanVerify/Copy.lean) consumes a contiguous instruction window and numeric SGPR/VGPR live-ins for one active lane. It replays a small set of gfx950 address instructions at machine widths. Each `global_load_dwordx4` tags its four destination registers with their respective source addresses. A `global_store_dwordx4` must store tagged words: it emits four `(output address, input address)` pairs, including the encoded displacement. Overwriting a register removes its previous value. Unsupported encodings, undefined operands, or a store without provenance are **unknown**, not an incorrect kernel. The decoder has no tile sizes or kernel names.

[`FP4Shuffle.lean`](examples/FP4Shuffle.lean) specifies the inverse permutation: interpret packed output as `[M/16, N/32, 2, 16, 16 bytes]`, and map each output word back to its row and column in `[M,N bytes]`. This specification takes **only a destination and the shape**, not a candidate lane, source pointer, or result. `wrong_iff` connects the absence of a mismatch to satisfaction of that spec for every emitted move. Output coverage is a separate obligation.

| Exact kernel-checked case | Result |
|---|---|
| `16×32`, all 16 active lanes of the only tile | Every moved dword has the specified source; `small_coverage` proves each row's exact eight destinations across both halves. |
| `32×96`, row 13 within tile `(1,2)` | Both vector transfers have the specified source. Not a proof of every tile of every shape. |
| `16×(2^32+32)`, all 16 active lanes of tile zero | First offending lane **1**: `y+16` gets `x+32`, spec requires `x+4294967328`. No allocation or GPU needed to find the witness. |
| Change second load's displacement from 16 to 0, ordinary `16×32` | Lane 0 now stores the wrong source at `y+256`, still aligned and in bounds. Unknown instruction, missing end, or a store from untagged registers instead returns `none`. Mutations are CPU only. |

**Binding/trust boundary.** The original ELF is from `c64aea793f2c` built for gfx950, ROCm 7.2. The corpus object and the executable's embedded object have different file hashes but identical entry and descriptor bytes. `import_elf.py ... copy-window 0xcc` reads from the resolved entry to its end, not a user-selected list of producer instructions. The [captured module](tests/captures/mi355x/copy/CopyWords.lean) records the entry+descriptor hash and the 33 actual words. Compare it before reusing this build's ABI assumptions. The offset must be a reviewed instruction boundary; word alignment alone does not establish that.

The prefix and EXEC are **not** interpreted by Lean. At `entry+0xcc`, `s[0:1]` and `s[2:3]` supply the input/output bases after the modeled wait; `s6` is the low dword of packed N; `v10`, `v12`, `v13` are row within tile, tile-row quotient, and tile-column remainder. For tile zero in both device tests the prefix tests a device tile count of 1; local x 0–15 execute with quotient/remainder zero. The proof instantiates disjoint aligned virtual bases. It assumes ordinary completed loads/stores with immutable input; it does not prove scheduling, load readiness, the prefix/ABI, or final memory for arbitrary launches. A `pass` for the wrong live-ins is not evidence about a real dispatch.

## Independent device control and replay

Crusoe 019, physical GPU 7 only, `0003:00:04.0`. The [smoke runner](smoke/primus_fp4_shuffle.hip) allocates **both full buffers**, sets distinguishable row/column bytes, calls the native launcher, and checks all 512 bytes of tile zero. The wide run uses just over 128 GiB combined. This was not an end-to-end PyTorch invocation. [Device logs](tests/captures/mi355x/copy/):

| Packed N | Original wrong bytes | Source-stride-only control | Observed `y[16]` original / expected |
|---:|---:|---:|---:|
| 32 | 0/512 | 0/512 | 14 / 14 |
| 4294967328 | **480/512** | **0/512** | 0 / 14 |

In a scratch copy only, change `...row_in_block) * K_packed + kb * 32` to `...row_in_block) * N + kb * 32` in `src`. Only tile zero was compared. No speed or full-output claim. Archived ELFs, builds and logs: `/shared_nfs/zirui/experiments/lane-map-vEhus0/` (`unit.hsaco` corpus, `runner.hsaco` actually launched).

```bash
# CPU only: pinned Linux Lean as in README; checks captured words and audits axioms.
bash check.sh cpu
# Recheck binding on either original ELF (pyelftools):
entry=_ZN12primus_turbo31shuffle_fp4_weight_16x16_kernelEPhS0_ll
python3 smoke/import_elf.py runner.hsaco "$entry" copy-window 0xcc > extracted.lean
diff tests/captures/mi355x/copy/CopyWords.lean extracted.lean
# Optional device confirmation. PT=pinned checkout; expose one authorized idle MI355X.
hipcc -std=c++17 -O2 --offload-arch=gfx950 -I"$PT/csrc/include" smoke/primus_fp4_shuffle.hip "$PT/csrc/kernels/shuffle/shuffle.cu" -o runner
./runner "$BDF" 32
./runner "$BDF" 4294967328  # exit 1 on the pinned defect; 2 for setup errors
```
