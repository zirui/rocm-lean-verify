"""Bind reviewed reduction sites in the archived AITER originals and controls to Lean."""
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

os.chdir(Path(__file__).resolve().parents[1])
lean = os.environ.get('LEAN_BIN', 'lean')
manifest = Path('tests/captures/mi355x/aiter/digests').read_text().splitlines()
# init, -inf scalar literal (if used), max3, score subtractions + old-max subtraction,
# maximum carry move, final rescale ldexp, mass FMAC/move/backedge. Positions are
# instruction boundaries reviewed on the pinned entries, not a word-pattern scan.
sites = [
    ('ce', 'local', 0x284, None, 0x704, [0x70c,0x710,0x730,0x778,0x77c,0x7e0,0x7e4,0x850,0x854,0x874,0x8b4,0x934,0x990,0x994,0xa00,0xa04,0xa70], 0xa94,0xaf4,0xb64),
    ('ce', 'control', 0x284, 0x294, 0x710, [0x724,0x734,0x748,0x790,0x7a0,0x7f8,0x808,0x868,0x878,0x8d0,0x8e0,0x948,0x958,0x9b0,0x9c0,0xa20,0xa40], 0xaa0,0xb10,0xb80),
    ('soft', 'local', 0x2c8, None, 0xae0, [*range(0xae8,0xb68,4),0xe68], 0x1280,0x1314,0x1340),
    ('soft', 'control', 0x2c8, 0x2d4, 0xae8, [*range(0xafc,0xb80,4)], 0x1298,0x1324,0x1350),
]
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    os.environ['LEAN_PATH'] = tmp
    data = []
    for label, build, init, lit, peak, subs, carry, scale, acc in sites:
        name = '_ce_local_softmax_stats_kernel' if label == 'ce' else '_softmax_kernel_online'
        obj = Path('tests/fixtures/aiter') / build / (name + '.hsaco')
        sha = hashlib.sha256(obj.read_bytes()).hexdigest()
        if not any(r.startswith(f'{sha}  {build}/cache/') and r.endswith('/'+obj.name) for r in manifest):
            sys.exit(f'unrecorded {obj}')
        pc, hexcode, _ = subprocess.check_output([sys.executable,'smoke/import_elf.py',obj,
            name+'_BLOCK_SIZE_16384','v5-entry'], text=True).split()
        code = bytes.fromhex(hexcode)
        def words(pos, n):
            return list(struct.unpack_from(f'<{n}I', code, pos))
        end = words(acc,3)
        header = acc + 12 + 4*((end[-1] & 0xffff) - 65536)
        if not (init+12 <= header < peak < subs[0] and subs == sorted(set(subs))
                and subs[-1] < carry < acc and (lit is None or lit+8 <= header)):
            sys.exit(f'{obj}: invalid loop boundary or slice order')
        fields = [words(init,3), words(lit,2) if lit else [], words(peak,(subs[0]-peak)//4),
                  [words(i,1)[0] for i in subs], words(carry,1), words(scale,2), end]
        data.append(f'def {label}_{build} : List (List Nat) := {fields}')
        print(f'{label}/{build}: entry {int(pc):#x}, max +{peak:#x}, {len(subs)} sub sites, mass +{acc:#x}', flush=True)
    obj = Path('tests/fixtures/primus/dequant_mxfp4.hsaco')
    if hashlib.sha256(obj.read_bytes()).hexdigest() != '8016ec28aa3f77282243f96ca88df74ceb6baed86e8919ed8fd5a11bae3749a8':
        sys.exit('unexpected Primus MXFP4 object')
    entry = '_ZN12primus_turbo23dequantize_mxfp4_kernelIfLb1EEEvPKhPT_llliiS2_lliii'
    for label, symbol, offsets in [('dequant',entry,(0x134,0x13c)),
                                   ('colwise',entry.replace('Lb1E','Lb0E'),(0x124,0x134))]:
        pc, code, _ = subprocess.check_output([sys.executable,'smoke/import_elf.py',obj,symbol,'entry-bytes'],text=True).split()
        pairs = [w for off in offsets for w in struct.unpack_from('<2I',bytes.fromhex(code),off)]
        data.append(f'def {label} : List Nat := {pairs}')
        print(f'{label}: entry {int(pc):#x}, conversion sites {offsets[0]:#x},{offsets[1]:#x}', flush=True)
    src = out / 'ReductionWords.lean'
    src.write_text('\n'.join(data)+'\n')
    subprocess.run([lean,f'--root={out}','-o',out/'ReductionWords.olean',src], check=True)
    for module in ('MaskedMax','StridedView','ReductionSites'):
        subprocess.run([lean,'-o',out/(module+'.olean'),f'examples/{module}.lean'], check=True)
    for case in ('AttentionRow','PackedValues'):
        subprocess.run([lean,f'tests/{case}.lean'], check=True)
