"""Check SRD capacity on one straight-line gfx950 path, conditional on reviewed live-ins."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys


def certify(out, model, pc, start):
    probe = out/'Probe.lean'
    probe.write_text(model + '''def main : IO Unit := match result with
  | none => IO.println "unknown"
  | some (n,w) => IO.println s!"{n} {requiredBytes} {(w.map toString).getD "-"}"
''')
    flags = [os.environ['LEAN_BIN'], '-j1', '-M2048', '-DwarningAsError=true']
    value = subprocess.check_output([*flags, '--run', probe], text=True).strip()
    if value == 'unknown':
        print('unknown: undecoded slice or missing live-in')
        return 22
    length, count, witness = value.split()
    missing = 'none' if witness == '-' else f'some {int(witness)}'
    cert = out/'Pending.lean'
    cert.write_text(model + f'theorem site_result : result = some ({int(length)}, {missing}) := by decide +kernel\n')
    subprocess.run([*flags, cert], check=True)
    cert.rename(out/'Certificate.lean')
    print(f'{"pass" if witness == "-" else "refuted"} pc={pc:#x} length={length} required=[{start},{start+int(count)})'
          + ('' if witness == '-' else f' first_missing={witness}'))
    return 0 if witness == '-' else 21


# Trust LLVM for instruction boundaries and the operand syntax of these opcodes.
# Only the listed vector operations have no ordinary SGPR output.
VECTOR = set('v_add_u32_e32 v_and_b32_e32 v_lshlrev_b32_e32 v_or_b32_e32 v_lshrrev_b32_e32 '
             'v_add_lshl_u32 v_and_or_b32 v_bfe_u32 v_bitop3_b32 v_lshl_or_b32 v_mul_lo_u32'.split())
ARITH = {'s_sub_i32', 's_mul_i32', 's_mul_hi_u32', 's_lshl_b32'}
WRITES = ARITH | {'s_mov_b32', 's_mov_b64', 'v_readfirstlane_b32', 'v_mad_u64_u32'}


def slice_words(rows):
    site, op, args, load = rows[-1]
    if op != 'buffer_load_dwordx4' or len(load) != 2 or load[0] != 0xe05d1000:
        raise ValueError('unsupported buffer consumer')
    base = ((load[1] >> 16) & 31) * 4
    needed = {base+2, base+3}
    config = None
    producers = []
    for pc, op, args, words in reversed(rows[:-1]):
        if op in VECTOR:
            continue
        if op not in WRITES:
            raise ValueError(f'unsupported {op} at {pc:#x}')
        # MAD also writes a scalar carry pair (second operand).
        dest = args.split(',')[1 if op == 'v_mad_u64_u32' else 0].strip()
        if dest == 'm0':
            continue
        m = re.fullmatch(r's(?:(\d+)|\[(\d+):(\d+)\])', dest)
        if not m:
            raise ValueError('unrecognized destination: ' + dest)
        lo = int(m[1] or m[2]); hi = int(m[1] or m[3])
        if not needed.intersection(range(lo, hi+1)):
            continue
        if config is None and lo <= base+3 <= hi:
            if lo != hi or op != 's_mov_b32' or len(words) != 2:
                raise ValueError('unsupported raw config producer')
            config = (pc, words)
            needed.remove(lo)
        elif lo == hi and len(words) == 1 and op in ARITH:
            needed.remove(lo)
            needed.update(r for r in (words[0] & 255, words[0] >> 8 & 255) if r < 102)
            producers.append((pc, words))
        else:
            raise ValueError(f'unsupported reaching definition at {pc:#x}')
    if config is None or not producers:
        raise ValueError('missing local SRD definition')
    # length() expects a terminal config. Moving it past a dependent use or
    # reusing its register earlier in the length slice is not supported.
    if any(pc > config[0] for pc, _ in producers) or base+3 in needed:
        raise ValueError('interleaved config')
    return [*reversed(producers), config, (site, load)], needed


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('elf', type=Path); p.add_argument('entry'); p.add_argument('out', type=Path)
    p.add_argument('offset', type=lambda s: int(s,0), help='start of reviewed straight-line window, relative to entry')
    p.add_argument('start', type=int); p.add_argument('count', type=int, help='independent required interval in bytes')
    p.add_argument('inputs', nargs='*', help='live-ins at window start: SGPR-number=value')
    a = p.parse_args()
    try:
        regs = dict(map(int, pair.split('=')) for pair in a.inputs)
    except ValueError:
        p.error('expected SGPR-number=value')
    if len(regs) != len(a.inputs) or min(a.offset,a.start,a.count) < 0 or not all(
            0 <= r < 102 and 0 <= v < 2**32 for r,v in regs.items()):
        p.error('invalid window or live-ins')
    a.out.mkdir(); elf = a.out/'kernel.hsaco'; shutil.copyfile(a.elf, elf)
    importer = Path(__file__).resolve().parents[1]/'smoke/import_elf.py'
    facts = subprocess.run([sys.executable, importer, elf, a.entry, 'entry-bytes'], capture_output=True, text=True)
    if facts.returncode == 20:
        print('unknown:', facts.stderr.strip()); sys.exit(22)
    facts.check_returncode()
    pc, code, _ = facts.stdout.split(); pc = int(pc); code = bytes.fromhex(code)
    listing = subprocess.check_output([os.environ.get('LLVM_OBJDUMP','llvm-objdump'), '-d',
        f'--start-address={pc}', f'--stop-address={pc+len(code)}', elf], text=True)
    rows = []; pos = 0
    try:
        for op,args,addr,raw in re.findall(r'^[ \t]*(\w+)[ \t]+([^\n]*?)// ([0-9A-Fa-f]+): ([0-9A-F ]+)', listing, re.M):
            addr = int(addr,16); words = [int(w,16) for w in raw.split()]
            data = struct.pack('<'+'I'*len(words), *words)
            if addr != pc+pos or code[pos:pos+len(data)] != data:
                raise ValueError('non-contiguous or mismatched disassembly')
            if pos >= a.offset:
                if not rows and pos != a.offset: raise ValueError('not an instruction boundary')
                rows.append((addr,op,args,words))
                if op.startswith('buffer_'): break
            pos += len(data)
        if not rows: raise ValueError('empty window')
        selected, needed = slice_words(rows)
        if needed != regs.keys(): raise ValueError(f'window requires live-ins {sorted(needed)}')
    except ValueError as e:
        print('unknown:', e); sys.exit(22)
    cases = ''.join(f' | {r} => some {v}' for r,v in regs.items())
    words = ','.join(hex(w) for _,ws in selected for w in ws)
    model = f'''import RocmLeanVerify.Descriptor
open RocmLeanVerify.Descriptor
-- ELF SHA256 {hashlib.sha256(elf.read_bytes()).hexdigest()}; window PC {pc+a.offset:#x}.
-- Selected instruction PCs: {','.join(hex(i) for i,_ in selected)}.
def inputs : Regs := fun r => match r with{cases} | _ => none
def requiredBytes : Nat := {a.count}
def result := check inputs [{words}] {a.start} requiredBytes
'''
    sys.exit(certify(a.out, model, rows[-1][0], a.start))
