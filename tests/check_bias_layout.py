"""CPU replay of frozen gfx950 layout sites (Lean 4.24, pyelftools)."""
import csv
import gzip
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
os.chdir(root)
lean = os.environ.get('LEAN_BIN', 'lean')
manifest = Path('tests/captures/mi355x/aiter/digests').read_text().splitlines()
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    os.environ['LEAN_PATH'] = tmp
    (out / 'RocmLeanVerify').mkdir()
    for mod in ['RocmLeanVerify/Gfx950','RocmLeanVerify','RocmLeanVerify/Packets','RocmLeanVerify/Workgroup','RocmLeanVerify/Memory','RocmLeanVerify/Retirement','RocmLeanVerify/TimingProjection',
                'RocmLeanVerify/VMWindow', 'RocmLeanVerify/Offset', 'RocmLeanVerify/Scalar', 'RocmLeanVerify/Compare','RocmLeanVerify/PackedOp', 'RocmLeanVerify/Rounding', 'RocmLeanVerify/MatrixI8','RocmLeanVerify/Ingress',
                'RocmLeanVerify/LoadUse', 'RocmLeanVerify/WaveStore','RocmLeanVerify/Fused',
                'RocmLeanVerify/Packed','RocmLeanVerify/VMStore', 'examples/StridedView', 'examples/ReadOffset']:
        name = mod.removeprefix('examples/')
        subprocess.run([lean, '-o', out / (name + '.olean'), mod + '.lean'], check=True)
    definitions = []
    with gzip.open('tests/captures/mi355x/isa_decode.tsv.gz','rt') as f:
        widths = {(r['image'], r['entry'], int(r['pc'])): 4*int(r['dwords']) for r in csv.DictReader(f,delimiter='\t')}
    for label, kernel, suffix, start, end in [
        ('plain', '_layernorm_kernel', '_BLOCK_SIZE_64', 0x9cc, 0xa00),
        ('fused', '_fused_add_layernorm_kernel', '_BLOCK_SIZE_64', 0xbd4, 0xc08),
        ('quantNorm', '_quant_layernorm_kernel', '_DTYPE_MAX_127_IS_SMOOTH_0_BLOCK_SIZE_64', 0x910, 0x948),
        ('topk', '_topk_kernel', '_M_256_K_128_BLOCK_256', 0x134, 0x144),
        ('older', '_topk_kernel', '_M_256_K_128_BLOCK_256', 0x134, 0x144),
        ('residual', 'rmsnorm_fwd_residual_kernel', '', 0x158, 0x160),
        ('halfFrame', 'rmsnorm_fwd_residual_kernel', '', 0x1e8, 0x1ec),
        ('layerFrame', '_fused_add_layernorm_kernel', '', 0x138, 0x13c),
        ('swiglu', 'swiglu_fwd_kernel', '', 0x150, 0x158),
        ('rms', 'normalization_fwd', '', 0x80, 0x88),
    ]:
        family = ('primus/frame' if label=='halfFrame' else 'primus' if label in ('swiglu','rms','residual')
                  else 'aiter/crs' if label in ('older','layerFrame') else 'aiter')
        obj = Path('tests/fixtures') / family / (kernel + '.hsaco')
        digest = hashlib.sha256(obj.read_bytes()).hexdigest()
        if family.startswith('primus'):
            hashes = {'halfFrame': 'a6eb5867d5efdbee16fe04bf3baae10c95a4b77153fe182daae3cbd20b269b9b',
                      'residual': '5917a8bd97f31f9215aa88481ac9738d134d996e83f876be4216a21fe3ea220e',
                      'swiglu': '3030f2ee0325acb8de09fdb237fbbaa5b1b322fdbd19cc6d72528fdef4158a24',
                      'rms': 'fb71e72185c3e6cec5564558a5d26bc27d570a3879d1845d745ad082c5cd03cf'}
            if digest != hashes[label]:
                sys.exit(f'{obj}: not the preselected holdout')
        elif not any(row.startswith(digest + ('  crs/cache/' if family=='aiter/crs' else '  local/cache/')) and row.endswith('/' + obj.name) for row in manifest):
            sys.exit(f'{obj}: not the recorded original ELF')
        symbol = '_ZN12primus_turbo27rmsnorm_fwd_two_scan_kernelIfLi1EEEvPKT_S3_PS1_lf' if label == 'rms' else kernel + suffix
        data = subprocess.check_output([sys.executable, 'smoke/import_elf.py', obj, symbol,
                                        'entry-bytes' if label == 'rms' else 'v5-entry'], text=True)
        pc, code, descriptor = data.split()
        code = bytes.fromhex(code)
        if label in ('topk','older','residual','halfFrame','layerFrame'):
            # v5-entry omits the 8-byte relative PC from the descriptor dump.
            if struct.unpack_from('<H', bytes.fromhex(descriptor), 50)[0] != 14:
                sys.exit('expected 14 preloaded dwords; workgroup X must be in s16')
        if label == 'rms':
            # Descriptor (minus relative PC): wave64, kernarg in s[0:1], group X only, local X in v0.
            if descriptor != '400000000000000028010000000000000000000000000000000000000000000000000000020000000101af00840000000800000000000000':
                sys.exit('unexpected RMSNorm launch descriptor')
        # All contiguous rows, from the independent LLVM boundary inventory; no skipped words.
        if label in ('halfFrame','residual') and ((struct.unpack_from('<I',bytes.fromhex(descriptor),40)[0] >> 12) & 0xff) != 0xf0:
            sys.exit('expected nearest-even and preserve-denorm mode')
        regions = {'halfFrame': [(0x100,start,'Setup'),(start,len(code),'Tail')],
                   'layerFrame': [(0x100,start,'Setup'),(start,len(code),'Tail')],
                   'topk': [(0x100,0x13c,'Setup'),(end,0x19c,'Uses')],
                   'older': [(0x100,0x13c,'Setup'),(end,0x198,'Uses')],
                   'rms': [(0,start,'Setup'),(end,0xa8,'Uses')], 'residual': [(0x100,start,'Setup'),(start,0x214,'Issued'),(0x214,0x274,'Writeback'),(0x274,len(code),'Suffix')]}.get(label,[])
        for pos,limit,section in regions:
            rows = []
            while pos < limit:
                size = widths[str(obj),symbol,int(pc)+pos]
                rows.append([w for w, in struct.iter_unpack('<I',code[pos:pos+size])]); pos += size
            if pos != limit:
                sys.exit(f'{obj}: {limit:#x} is not an instruction boundary')
            definitions.append(f'def {label}{section} : List (List Nat) := {rows}')
        words = struct.iter_unpack('<I', code[start:end])
        definitions.append(f'def {label} : List Nat := [{", ".join(hex(w) for w, in words)}]')
        bound_start = regions[0][0] if regions else start
        bound_end = max(end,regions[-1][1]) if regions else end
        print(f'{label}: {digest} entry {int(pc):#x} window [{bound_start:#x},{bound_end:#x})', flush=True)
    (out / 'BiasWords.lean').write_text('\n'.join(definitions) + '\n')
    subprocess.run([lean, f'--root={out}', '-o', out / 'BiasWords.olean', out / 'BiasWords.lean'], check=True)
    # Actual dispatched SOP2 triplets: seed SCC, execute opcode on s8/s10 into s4,
    # capture SCC with a select. Hash pin avoids inferring boundaries on unknown code.
    hist = Path('tests/captures/mi355x/sop2')
    obj = hist/'sop2.hsaco'
    if hashlib.sha256(obj.read_bytes()).hexdigest() != 'efb9ddcbe43f8cdea5d8c7eacf77b35f97c6aec364becbe645a38f2a61da4f5a':
        sys.exit('unexpected SOP2 probe')
    _, code, _ = subprocess.check_output([sys.executable,'smoke/import_elf.py',obj,'_Z3aluPK4ArgsP3Outj','entry-bytes'],text=True).split()
    words = [w for w, in struct.iter_unpack('<I',bytes.fromhex(code))]
    triples = sorted((y,x,z) for x,y,z in zip(words,words[1:],words[2:]) if x==0xbf078003 and z==0x85008081)
    assert [y for y,_,_ in triples] == [0x80040a08 + (op<<23) for op in range(53) if op not in (41,43)]
    src = out/'Sop2Words.lean'
    src.write_text(f'def probes : List (List Nat) := {[[x,y,z] for y,x,z in triples]}\n')
    subprocess.run([lean,f'--root={out}','-o',out/'Sop2Words.olean',src],check=True)
    subprocess.run([lean,'--run','tests/Sop2Replay.lean',hist/'results.tsv'],check=True)
    with (out/'half.tsv').open('w') as f:
        subprocess.run([sys.executable,'tests/half_oracle.py'],stdout=f,check=True)
    subprocess.run([lean,'--run','tests/HalfReplay.lean',out/'half.tsv'],check=True)
    for case in ('BiasLayout','ReadVersions','MaskProjection','Fetch','ConsumerValue','ResidualStores'):
        subprocess.run([lean,'-j1','-M2048','-DwarningAsError=true',f'tests/{case}.lean'],check=True)
