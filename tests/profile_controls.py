"""These integration controls are never dispatched to a GPU."""
from pathlib import Path
import struct
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
with tempfile.TemporaryDirectory() as tmp:
    for name, profile, old, new, status in [
        ('barrier', 'exchange', [0xbf8a0000], [0xbf800000], 20),
        ('table', 'exchange', [1024,0,1024,1040,16,1040], [1008,0,1024,1040,16,1040], 21),
        ('B-offset', 'mfma', [0xdc548200,0x04000001], [0xdc5481f8,0x04000001], 21),
        ('mfma-modifier', 'mfma', [0xd3d70002,0x02020902], [0xd3d70002,0x12020902], 20),
        ('accumulator-store', 'mfma', [0xdc7c8000,0x00020200], [0xdc7c8000,0x00020000], 20)]:
        data = (root / f'tests/fixtures/{profile}.gfx950.co').read_bytes()
        enc = '<' + 'I'*len(old)
        needle = struct.pack(enc, *old)
        # The exchange ELF also contains fragment; mutate the first (exchange) entry only.
        assert needle in data
        obj = Path(tmp) / (name+'.co')
        obj.write_bytes(data.replace(needle, struct.pack(enc, *new), 1))
        out = Path(tmp) / name
        p = subprocess.run(['bash', root/'check.sh', out, obj, '--'+profile], capture_output=True, text=True)
        assert p.returncode == status and 'pc=' in p.stderr, (p.stdout, p.stderr)
        assert not (out/'CPU.sha256').exists() and not (out/'plans.hpp').exists()
        print(name, p.stderr.strip())
