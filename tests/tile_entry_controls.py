"""CPU-only controls. Argument: fresh --tile-entry transpose2 TransposeRoute proof dir."""
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

proof = Path(sys.argv[1]).resolve()
root = Path(__file__).resolve().parents[1]
code = (root/'tests/fixtures/tile-entry.gfx950.co').read_bytes()
lean = os.environ['LEAN_BIN']
for name, old, new, rc in [
    ('unchanged', (0xd9fe0000,0), (0xd9fe0000,0), 0),
    ('wrong gather', (0xd9fe0000,0), (0xd9fe0000,6), 21),
    ('no rendezvous', (0xbf8a0000,0xd9fe0000,0), (0xbf8cc07f,0xd9fe0000,0), 22),
    ('pending LDS value', (0xd9fe0000,0,0xbf8cc07f), (0xd9fe0000,0,0xbf8c0f70), 20),
]:
    fmt = '<'+'I'*len(old)
    needle = struct.pack(fmt,*old)
    assert code.count(needle) == 1
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp); elf = d/'tile.co'; elf.write_bytes(code.replace(needle,struct.pack(fmt,*new)))
        with (d/'ObjectWords.lean').open('w') as out:
            subprocess.run([sys.executable,root/'smoke/import_elf.py',elf,'transpose2','tile-entry'],stdout=out,check=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(d,proof))))
        subprocess.run([lean,'-o','ObjectWords.olean','ObjectWords.lean'],cwd=d,env=env,check=True)
        check = subprocess.run([lean,'--run',proof/'TileRoute.lean'],cwd=d,env=env)
        assert check.returncode == rc, (name, check.returncode, rc)
        print(name, rc)
