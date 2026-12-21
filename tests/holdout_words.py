"""Rebind the audited v5 launch prologues and router scatter to the supplied ELFs."""
from pathlib import Path
import hashlib
import struct
import subprocess
import sys

importer = Path(__file__).resolve().parents[1]/'smoke/import_elf.py'
for label,elf,entry in [('adam',sys.argv[1],'_adamw_mt_kernel'),
                        ('router',sys.argv[2],'fused_scaling_group_sum_routing_kernel')]:
    pc,code,kd = subprocess.check_output([sys.executable,importer,elf,entry,'v5-entry'],text=True).split()
    data = bytes.fromhex(code)
    print(f'-- {entry} PC {int(pc):#x}; ELF {hashlib.sha256(Path(elf).read_bytes()).hexdigest()}')
    print(f'def {label}Count : Nat := {struct.unpack_from("<H",bytes.fromhex(kd),50)[0]}')
    for name,raw in [(label+'Prefix',data[:256])] + ([('routerTail',data[-36:])] if label=='router' else [('adamSetup',data[0x100:0x21c]),('adamLoads',data[0x21c:0x484]),('adamMath',data[0x484:0xa5c]),('adamStores',data[0xa5c:])]):
        print(f'def {name} : List Nat := ['+','.join(hex(w) for w, in struct.iter_unpack('<I',raw))+']')
