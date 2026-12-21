"""Rebind MI355X message-passing and atomic-add sites; replay on CPU."""
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

os.chdir(Path(__file__).resolve().parents[1])
capture = Path('tests/captures/mi355x/scope')
original, relay = capture/'scope.hsaco', capture/'relay/relay.hsaco'
for obj,sha in [(original,'f0f39665d13dd19c48981d51e2c1e342ab5e4deab247c6e455743fcdb7fa156a'),
                (relay,'ef434a22c6dd60af6dbe3c2510bb665b88b0741947ab784639f8264c20e00925')]:
    if hashlib.sha256(obj.read_bytes()).hexdigest() != sha: sys.exit(f'{obj}: not the dispatched ELF')
lean = os.environ.get('LEAN_BIN','lean')
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    os.environ['LEAN_PATH'] = tmp
    (out/'RocmLeanVerify').mkdir()
    defs = []
    for mode,obj,name,positions in [
        ('sync',original,'_Z5trialILb1EEvP4Pairjb',[(0xb8,7),(0x4c,5),(0x104,2)]),
        ('relaxed',original,'_Z5trialILb0EEvP4Pairjb',[(0xb0,4),(0x4c,2),(0xf0,2)]),
        ('relayAdd',relay,'_Z5relayILb1EEvP4Cellj',[(0x2ac,7),(0x88,5),(0x478,2)]),
        ('relayStore',relay,'_Z5relayILb0EEvP4Cellj',[(0x2ac,7),(0x88,5),(0x454,2)]),
        ('publish',relay,'_Z7publishP4Cell',[(0x28,7),(0x68,5)])]:
        _, code, _ = subprocess.check_output([sys.executable,'smoke/import_elf.py',obj,name,'entry-bytes'],text=True).split()
        data = bytes.fromhex(code)
        rows = [list(struct.unpack_from(f'<{n}I',data,off)) for off,n in positions]
        defs.append(f'def {mode}Words : List (List Nat) := {rows}')
    src = out/'ScopeWords.lean'
    src.write_text('\n'.join(defs)+'\n')
    subprocess.run([lean,f'--root={out}','-o',out/'ScopeWords.olean',src],check=True)
    for mod in ['Memory','Scoped','AtomicBytes','Mixed']:
        subprocess.run([lean,'-o',out/f'RocmLeanVerify/{mod}.olean',f'RocmLeanVerify/{mod}.lean'],check=True)
    for case in ('ScopeLitmus','MixedLitmus'):
        subprocess.run([lean,f'tests/{case}.lean'],check=True)
