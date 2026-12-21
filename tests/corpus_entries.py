"""Rebind the non-JAX native/JIT corpus by digest. Writes objects.tsv + entries.tsv.gz in a new directory."""
import csv
import gzip
import hashlib
from pathlib import Path
import subprocess
import sys

archive, out = map(Path, sys.argv[1:])
repo = Path(__file__).resolve().parents[1]
caps = repo/'tests/captures/mi355x/corpus'
out.mkdir()
paths = {}
for tree in ('csrc', 'final', 'retry', 'rdc-elf'):
    for p in (archive/tree).rglob('unit.hsaco'):
        paths[hashlib.sha256(p.read_bytes()).hexdigest()] = p
objects = []
for row in csv.DictReader((caps/'native.tsv').open(), delimiter='\t'):
    h = row['elf_sha256']
    if row['translation_unit'].startswith('csrc/kernels/') and h != '-':
        objects.append((row['translation_unit'], h, paths[h], int(row['kd'])))
with gzip.open(caps/'jit-all.tsv.gz', 'rt') as f:
    for row in csv.DictReader(f, delimiter='\t'):
        if 'jax' not in Path(row['primary_origin']).parts:
            objects.append((row['file'], row['sha256'], archive/row['file'], None))
seen = {}
with (out/'objects.tsv').open('w') as summary, gzip.open(out/'entries.tsv.gz', 'wt') as entries:
    print('source_or_cache\telf_sha256\tstatus\tbound_entries', file=summary)
    print('elf_sha256\tentry\tpc\tbytes\tentry_descriptor_sha256\ttile_entry_import', file=entries)
    for name, digest, path, expected in objects:
        data = path.read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest, path
        if digest not in seen:
            proc = subprocess.run([sys.executable, repo/'smoke/import_elf.py', path, '-', 'inventory'], capture_output=True, text=True)
            if proc.returncode not in (0, 20):
                raise RuntimeError((path, proc.stderr))
            rows = proc.stdout.splitlines()
            assert not proc.returncode or not rows
            for line in rows:
                symbol, _, size, _ = line.split('\t')
                # Necessary limits of the existing v6 tile-entry gate. For every
                # remaining candidate run the real importer, not an ABI lookalike.
                if data[8] != 4:
                    tile = 'not-v6'
                elif int(size) > 1024:
                    tile = 'over-1024B'
                else:
                    probe = subprocess.run([sys.executable, repo/'smoke/import_elf.py', path, symbol, 'tile-entry'], capture_output=True, text=True)
                    if probe.returncode not in (0, 20):
                        raise RuntimeError((path, probe.stderr))
                    tile = probe.stderr.strip() or 'ABI-only'
                print(digest, line, tile, sep='\t', file=entries)
            seen[digest] = (proc.stderr.strip() if proc.returncode else 'bound', len(rows))
        status, count = seen[digest]
        assert expected is None or status != 'bound' or expected == count, name
        print(name, digest, status, count, sep='\t', file=summary)
