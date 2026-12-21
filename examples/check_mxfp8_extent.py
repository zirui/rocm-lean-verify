"""Bind the first A SRD of the reviewed gfx950 E4M3×E4M3→FP16 entry. See DESCRIPTOR.md."""
import argparse
import hashlib
from check_srd_window import certify
from pathlib import Path
import shutil
import struct
import subprocess
import sys

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('elf', type=Path)
p.add_argument('m', type=int)
p.add_argument('k', type=int)
p.add_argument('out', type=Path, help='new certificate directory')
a = p.parse_args()
if not (0 < a.m < 2**24 and a.m % 16 == 0 and 384 <= a.k < 2**24 and a.k % 128 == 0):
    p.error('expected 16-aligned M and 128-aligned K >= 384, both below 2^24')
a.out.mkdir()
elf = a.out / 'kernel.hsaco'
shutil.copyfile(a.elf, elf)
entry = '_ZN12primus_turbo5turbo51turbo_gemm_mxfp8_256x256x128_16x16x128_4wave_kernelINS_13float8_e4m3_tES2_6__halffEEvPKT_PKT0_PKjSB_PT1_jjj'
importer = Path(__file__).resolve().parents[1]/'smoke/import_elf.py'
facts = subprocess.run([sys.executable, importer, elf, entry, 'entry-bytes'], capture_output=True, text=True)
if facts.returncode == 20:
    print('unknown:', facts.stderr.strip())
    sys.exit(22)
facts.check_returncode()
pc, code, kd = facts.stdout.split()
code, kd = bytes.fromhex(code), bytes.fromhex(kd)
# Reaching definitions for s[0:3] at the first buffer load. Bind the entire entry and
# dispatch descriptor except the relocated entry pointer (resolved by the importer)
# and the low-product opcode byte. The allowed alternative writes the same SGPR.
for digest, mul, offsets, site in [
    ('4f391db99810a8d6bc28abe06237f24eaa34a76f364e3d6f78fe2cde001f8d5f', 0x2ac,
     [0x2a0,0x2ac,0x2b0,0x2b4], 0x364),
    ('cb7709a78904be0d32be398b9c50b2a4ecdce9552ee828849e4702773f142d30', 0x2b0,
     [0x290,0x2a4,0x2b0,0x2b4,0x2b8,0x2bc,0x2c0], 0x370)]:
    if hashlib.sha256(code[:mul+3] + bytes(1) + code[mul+4:] + kd).hexdigest() == digest:
        if code[mul+3] in (0x92, 0x96):  # mul_i32 or mul_hi_u32, same SGPR destination
            break
else:
    print('unknown: unreviewed entry, ABI or producer encoding')
    sys.exit(22)
pcs = [*offsets, site, site + 4]
words = [struct.unpack_from('<I', code, i)[0] for i in pcs]
model = f'''import RocmLeanVerify.Descriptor
open RocmLeanVerify.Descriptor
-- ELF SHA256 {hashlib.sha256(elf.read_bytes()).hexdigest()}, load PC {int(pc)+site:#x}.
-- Byte offsets of selected words, relative to entry: {','.join(map(hex,pcs))}.
-- Live-ins (M, pid_m, K); no user-supplied descriptor length.
def inputs : Regs := fun r => match r with
  | 48 => some {a.m} | 22 => some 0 | 50 => some {a.k} | _ => none
def requiredBytes : Nat := min 256 {a.m} * {a.k}
def result := check inputs [{','.join(map(hex,words))}] 0 requiredBytes
'''
sys.exit(certify(a.out, model, int(pc)+site, 0))
