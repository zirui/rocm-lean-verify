"""Compare the tracked gfx950 inventory with the recorded scan; no dispatch."""
import csv
import gzip
import hashlib
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
repo = Path(sys.argv[1])
paths = subprocess.check_output(['git', '-C', repo, 'ls-files', 'hsa/gfx950/*.co'], text=True).splitlines()
with gzip.open(root/'tests/captures/mi355x/aiter/gfx950.tsv.gz', 'rt') as f:
    expected = {row['path']: row for row in csv.DictReader(f, delimiter='\t')}
if set(paths) != set(expected):
    sys.exit('tracked path set changed')
bound = entries = bundles = 0
with tempfile.TemporaryDirectory() as tmp:
    for name in paths:
        obj = repo/name
        data = obj.read_bytes()
        bundled = data.startswith(b'__CLANG_OFFLOAD_BUNDLE__')
        if bundled:
            bundles += 1
            pos = 32
            images = []
            for _ in range(struct.unpack_from('<Q', data, 24)[0]):
                off, size, length = struct.unpack_from('<QQQ', data, pos)
                pos += 24
                if data[pos:pos+length] == b'hipv4-amdgcn-amd-amdhsa--gfx950':
                    images.append(data[off:off+size])
                pos += length
            data, = images
            obj = Path(tmp)/'gfx950.co'
            obj.write_bytes(data)
        p = subprocess.run([sys.executable, root/'smoke/import_elf.py', obj, '-', 'inventory'], capture_output=True, text=True)
        if p.returncode not in (0,20):
            sys.exit(f'{name}: {p.stderr}')
        rows = p.stdout.splitlines()
        actual = dict(path=name, packaging='bundle' if bundled else 'raw', elf_sha256=hashlib.sha256(data).hexdigest(),
                      status=p.stderr.strip() if p.returncode else 'bound', entries=str(len(rows)),
                      entry_descriptor_hashes=','.join(line.split('\t')[-1] for line in rows))
        if actual != expected[name]:
            sys.exit(f'{name}: {actual} != {expected[name]}')
        bound += p.returncode == 0
        entries += len(rows)
print(f'{len(paths)} tracked objects, {bundles} bundles, {bound} bound objects, {entries} entries: inventory reproduced')
