"""CPU-only integration controls for the reference tile code object."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

check = Path(__file__).resolve().parents[1] / 'check.sh'
original = Path(sys.argv[1]).read_bytes()
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    for name, old, new in [('xor8', 0x2a020090, 0x2a020088),
                           ('no_wait', 0xbf8c0f70, 0xbf800000),
                           ('store_v0', 0x00020100, 0x00020000)]:
        word = struct.pack('<I', old)
        assert original.count(word) == 1, 'expected the reference compiler encoding'
        obj = root / (name + '.co')
        obj.write_bytes(original.replace(word, struct.pack('<I', new)))
        out = root / name
        p = subprocess.run(['bash', check, out, obj], capture_output=True, text=True)
        assert p.returncode == (21 if name == 'xor8' else 20), p
        assert 'lane=0 pc=' in p.stderr, p
        if name == 'xor8':
            assert 'expectedBytes=(64, 0) actualBytes=(32, 0)' in p.stderr, p
        assert not (out / 'CPU.sha256').exists() and not (out / 'plans.hpp').exists()
        print(f'PASS rejected {name}')
    spec = root / 'Other.lean'
    spec.write_text('def source (i : Fin 64) := 16 * (i.val / 16) + (i.val + 8) % 16\n')
    subprocess.run(['bash', check, root / 'positive', root / 'xor8.co', 'tile', spec], check=True)
    print('PASS xor8 under its independent specification')
