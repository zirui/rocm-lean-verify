"""Replay bounded, observed DS samples. LEAN_BIN and LEAN_PATH as in SCAN.md."""
import csv
import gzip
import json
import os
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
cli = [os.environ['LEAN_BIN'], '--run', root/'examples/WaveCost.lean']
for name, costs in [('dev', [0,0,4]), ('gemm-debug-final', [0]*8),
                    ('quant-debug', [0]*4+[12]*4+[None]*4)]:
    rows = sorted(map(json.loads,(root/f'tests/captures/mi355x/holdout/{name}.jsonl').read_text().splitlines()),
                  key=lambda r:r['offset'])
    assert len(rows) == len(costs)
    for row, expected in zip(rows,costs):
        if expected is None:
            assert row['unknown'] == 'not reached' and 'bytes' not in row
        else:
            assert row['exec'] == '0xffffffffffffffff'
            assert int(subprocess.check_output(cli + list(map(str,row['bytes'])))) == expected
    print(name, 'PASS', len(rows))
captures = root/'tests/captures/mi355x'
with (captures/'corpus/attention.tsv').open() as f:
    expected = {(int(r['dimension']), int(r['entry_offset'], 16)): r['model_excess_or_unknown']
                for r in csv.DictReader(f, delimiter='\t')}
with gzip.open(captures/'nonjax/sample.jsonl.gz', 'rt') as f:
    for row in map(json.loads, f):
        cost = expected.pop((row['dimension'], row['offset']))
        if cost == 'not reached':
            assert row['unknown'] == cost and 'bytes' not in row
        else:
            assert row['exec'] == '0xffffffffffffffff'
            assert subprocess.check_output(cli + list(map(str, row['bytes'])), text=True).strip() == cost
assert not expected
print('HipKittens D64/D128: all 96 selected sites accounted for')
for bad in [['0']*63, ['0']*63+['1'], ['0']*63+['4294967296']]:
    assert subprocess.run(cli + bad).returncode == 20
