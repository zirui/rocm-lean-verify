"""Sample b128 sites: first eight, LDS_OFFSETS=all, or explicit byte offsets.
Each result describes the first wave hitting that PC only."""
import gdb
import json
import os
import re

entry = int(gdb.parse_and_eval('$pc'))
listing = gdb.execute('disassemble', to_string=True)
ops = {int(pc,16): op for pc,op in re.findall(r'^\s*(?:=>\s*)?(0x[\da-f]+)\s+<[^\n]*?>:\s+(ds_\w+)', listing, re.M)}
selection = os.environ.get('LDS_OFFSETS', '')
if selection and selection != 'all':
    sites = {entry + int(s,0) for s in selection.split(',')}
    if not sites <= ops.keys(): raise gdb.GdbError('offset is not a DS instruction in this entry')
else:
    b128 = [pc for pc,op in ops.items() if op in ('ds_read_b128','ds_write_b128')]
    sites = set(b128 if selection == 'all' else b128[:8])
print(f'DS inventory={len(ops)} selected={len(sites)}')
for pc in sites:
    gdb.Breakpoint(f'*{pc:#x}', temporary=True)
while sites:
    gdb.execute('continue')
    if not gdb.selected_thread():
        break
    frame = gdb.selected_frame()
    pc = frame.pc()
    if pc not in sites:
        raise gdb.GdbError(f'unexpected stop {pc:#x}; sample incomplete')
    sites.remove(pc)
    op = frame.architecture().disassemble(pc, count=1)[0]['asm'].strip()
    m = re.fullmatch(r'ds_(?:read_b128\s+v\[\d+:\d+\],\s*(v\d+)|write_b128\s+(v\d+),\s*v\[\d+:\d+\])(?:\s+offset:(\d+))?', op)
    row = {'offset': pc-entry, 'pc': pc, 'thread': gdb.selected_thread().global_num, 'asm': op}
    if m:
        reg = frame.read_register(m[1] or m[2])
        if reg.type.sizeof != 256:
            raise gdb.GdbError('expected wave64 VGPR')
        mask = int(frame.read_register('exec')) & (2**64-1)
        row['exec'] = hex(mask)
        row['bytes'] = [(int(reg[i]) + int(m[3] or 0)) % 2**32 if mask >> i & 1 else None for i in range(64)]
    else:
        row['unknown'] = 'not a supported single-address b128 access'
    print('LDS', json.dumps(row))
for pc in sorted(sites):
    print('LDS', json.dumps({'offset': pc-entry, 'unknown': 'not reached'}))
