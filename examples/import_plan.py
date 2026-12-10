"""Bounded data only. The operator selects the frozen contract on the CLI."""
import json
from pathlib import Path
import sys


def reject(msg):
    print('unsupported:', msg, file=sys.stderr)
    sys.exit(20)


path = Path(sys.argv[1])
task = sys.argv[2]
if task not in ('exchange', 'fragment') or path.stat().st_size > 16384:
    reject('task or file size')
try:
    data = json.loads(path.read_bytes())
except (ValueError, UnicodeError, RecursionError):
    reject('expected UTF-8 JSON')
n, spec = (128, 'identitySource') if task == 'exchange' else (64, 'transposeSource')
ops = {'load': '.load', 'put': '.put', 'get': '.get', 'store': '.store',
       'waitVM': '.wait .vm', 'waitLDS': '.wait .lds', 'barrier': '.barrier'}
if not isinstance(data, dict) or data.keys() != {'rows', 'body'}:
    reject('expected rows and body')
rows, body = data['rows'], data['body']
if not isinstance(rows, list) or len(rows) != n or not all(
    isinstance(r, list) and len(r) == 3 and all(type(x) is int and 0 <= x < 2**32 for x in r) for r in rows
):
    reject(f'expected {n} triples of unsigned 32-bit byte offsets')
if not isinstance(body, list) or len(body) > 64 or not all(type(x) is str and x in ops for x in body):
    reject('body outside bounded operation set')
print('import Plans\nopen Examples')
for name, col in zip(('sourceAt', 'putAt', 'getAt'), zip(*rows)):
    print(f'def {name} : Array Nat := #[' + ','.join(map(str, col)) + ']')
print(f'def candidate : Plan {n} := ⟨fun i => sourceAt[i.val]!, fun i => putAt[i.val]!, '
      'fun i => getAt[i.val]!, [' + ','.join(ops[x] for x in body) + ']⟩')
print(f'def expected := {spec}\nabbrev Contract := Correct candidate expected')
