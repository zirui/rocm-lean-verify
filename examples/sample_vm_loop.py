"""rocgdb: source at the selected E5M2 kernel entry. Sample both parity values
and all four wave IDs, independent of waits/timing. Does not modify registers."""
import gdb

bp = gdb.Breakpoint(f'*{int(gdb.parse_and_eval("$pc"))+0x12ec:#x}')
seen = set()
for _ in range(96):
    gdb.execute('continue', to_string=True)
    if not gdb.selected_thread() or gdb.selected_frame().pc() != int(bp.location[1:],16):
        raise gdb.GdbError('incomplete loop-head sample')
    read = gdb.selected_frame().read_register
    parity, other, wb, sb = (int(read(s)) for s in ('s25','s26','s28','s27'))
    w = wb//2048
    assert wb==2048*w and sb==256*w and w<4 and (parity,other) in [(0,1),(1,0)]
    assert int(read('exec'))%(2**64)==2**64-1
    for reg,lo,hi in [('v2',w//2,w//2),('v6',w%2,w%2),('v14',2+w%2,2+w%2),
                      ('v13',1024*(w//2),1024*(w//2)),('v11',1024*(w%2),1024*(w%2)),
                      ('v12',8192*(w//2),8192*(w//2)),('v7',0,252),('v4',0,2032),('v5',0,2032)]:
        vgpr = read(reg)
        assert vgpr.type.sizeof==256 and all(lo<=int(vgpr[i])<=hi for i in range(64))
    if (w,parity) not in seen: print('LIVE', w, parity, 'full EXEC; SGPRs and all 64 lanes in bounds')
    seen.add((w,parity))
    if len(seen)==8: break
bp.delete()
if len(seen)!=8: raise gdb.GdbError('missing wave/parity')
