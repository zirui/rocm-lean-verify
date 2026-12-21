"""Reduce independent llvm-objdump -d outputs to oracle rows, checking every
instruction byte against the ELF importer. Input tree: DIR/<repo path>.txt.
"""
from pathlib import Path
import re
import struct
import subprocess
import sys

root = Path(sys.argv[1])
importer = Path(__file__).resolve().parents[1]/'smoke/import_elf.py'
print('image\tentry\tpc\tdwords\tllvm_mnemonic')
for listing in sorted(root.rglob('*.txt')):
    image = listing.relative_to(root).with_suffix('')
    def read(*args):
        return subprocess.check_output([sys.executable,importer,image,*args],text=True)
    dis = {}
    for line in listing.read_text().splitlines():
        m = re.match(r'^\s+(\w+)\s+.*//\s*([0-9A-Fa-f]+):\s*((?:[0-9A-F]{8}\s*)+)',line)
        if m:
            dis[int(m[2],16)] = m[1], [int(x,16) for x in m[3].split()]
    mode = 'v5-entry' if image.read_bytes()[8]==3 else 'entry-bytes'
    for row in read('-','inventory').splitlines():
        symbol, pc, size, _ = row.split('\t')
        _, hexcode, _ = read(symbol,mode).split()
        code = bytes.fromhex(hexcode)
        i = 0
        while i < len(code):
            addr = int(pc)+i
            name,words = dis[addr]
            data = struct.pack(f'<{len(words)}I',*words)
            if data != code[i:i+len(data)]:
                sys.exit(f'disassembly mismatch {image} {addr:#x}')
            print(image,symbol,addr,len(words),name,sep='\t')
            i += len(data)
