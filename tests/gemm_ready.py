"""Bind the repaired entry and the AGPR-read control as deltas of both.co."""
from pathlib import Path
import hashlib
import struct
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
base, ready, control, symbol = sys.argv[1:]
if hashlib.sha256(Path(base).read_bytes()).hexdigest() != '22eed3d64ad78f182df4d6f1e0efa65c5f1892c2d95537d8d9516fe61db928e0':
    sys.exit('unrecognized reference ELF')

def entry(file):
    _, raw, desc = subprocess.check_output([sys.executable, root/'smoke/import_elf.py', file, symbol, 'entry-bytes'], text=True).split()
    return bytes.fromhex(raw), desc

old, descriptor = entry(base)
windows = root/'tests/captures/mi355x/vmcnt'
for start,end,mode,file in [(0,0x12f4,'--guarded-prologue','SafePrologue'),
                             (0x12f4,0x1b74,'--guarded','WarWords'),
                             (0x1b74,0x2dc4,'--guarded-exit','WarExitWords'),
                             (0x2dc4,len(old),'--store','StoreWords')]:
    words = subprocess.check_output([sys.executable, root/'examples/import_loop.py', base, symbol,
                                     hex(start), hex(end), mode], text=True)
    # Relocated captures have different hash/PC comments, never different data.
    if words.splitlines()[1:] != (windows/(file+'.lean')).read_text().splitlines()[1:]:
        sys.exit(f'ELF window differs: {file}')
changed = bytearray(old)
for offset in (0x2e74, 0x4438):
    if changed[offset:offset+4] != struct.pack('<I', 0x18000100): sys.exit('expected a0')
    struct.pack_into('<I', changed, offset, 0x18000104)
if entry(control) != (changed, descriptor): sys.exit('unexpected AGPR control change')

# Match Lean's row indices to actual instruction boundaries, never to a scan
# for a wait encoding that might occur inside a literal or a multiword op.
import ast
rows = ast.literal_eval((windows/'WarExitWords.lean').read_text().split('List (List Nat) := ')[1])
pack = lambda row: struct.pack('<'+'I'*len(row), *row)
start, end = 0x1b74, 0x2dc4
if b''.join(map(pack,rows)) != old[start:end]: sys.exit('base exit mismatch')
changed = bytearray(old[:start]); branch = pack([0xbf871d12]); pos = changed.find(branch)
if pos < 0 or changed.count(branch) != 1: sys.exit('missing unique early-exit branch')
changed[pos:pos+4] = pack([0xbf871d1c])
for i,row in enumerate(rows):
    if i in (124,160,198,234,272,307,338,366,394,410): changed += pack([0xbf8cc07f])
    changed += pack(row)
changed += old[end:]
if entry(ready) != (changed, descriptor): sys.exit('unexpected repaired code or descriptor')
print('PASS: all four Lean windows cover the reference entry; same launch descriptor and full entry except two AGPR words / ten waits and one branch displacement')
