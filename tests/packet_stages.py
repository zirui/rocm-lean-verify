"""Split trusted emitter output at declaration boundaries to bound Lean memory.
All parts use the same namespace. A manifest lists modules in dependency order.
"""
from pathlib import Path
import re
import sys

src = Path(sys.argv[1]); stem = src.stem
text = src.read_text(); chunks = re.split(r'(?=^(?:private def|private theorem|theorem valid) )', text, flags=re.M)
header = chunks.pop(0); footer = f'end {stem}\n'
assert f'namespace {stem}\n' in header and chunks[-1].endswith(footer)
chunks[-1] = chunks[-1].removesuffix(footer)
data, steps, waves, result = [], [], [], []
for part in chunks:
    part = part.removeprefix('private ')
    if part.startswith('def '): data.append(part)
    elif part.startswith(('theorem head','theorem bind','theorem live')): waves.append(part)
    elif part.startswith('theorem h'): steps.append(part)
    elif part.startswith('theorem valid '): result.append(part)
    else: raise ValueError(part[:120])
assert steps and len(waves)==12 and len(result)==1

def emit(name, imports, body):
    prefix = header.replace('import EmitPackets\n', ''.join(f'import {n}\n' for n in imports))
    src.with_name(name+'.lean').write_text(prefix+''.join(body)+footer)
    print(name)

base = stem+'Data'; children=[]
emit(base,['EmitPackets'],data)
for i in range(0,len(steps),6):
    name = f'{stem}Steps{i}'; emit(name,[base],steps[i:i+6]); children.append(name)
# Release the kernel's reduction cache between the address trace and live-ins.
for i,part in enumerate(waves):
    claim = ('head','bind','live')[i%3]+str(i//3)
    assert part.split()[1]==claim
    name = stem+claim.capitalize()
    emit(name,[stem+'Head'+str(i//3) if i%3==1 else base],[part]); children.append(name)
emit(stem,children,result)
