"""Bind a straight-line loop window to ELF bytes. LLVM supplies boundaries only.
Usage: import_loop.py ELF SYMBOL START END [--prologue|--guarded-prologue|--guarded|--exit|--tail|--guarded-exit|--store|--f16] (entry-relative byte bounds).
"""
import hashlib
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

elf, symbol, start, end = sys.argv[1:5]
labels = {(): ('loop','loopCode'), ('--guarded',): ('guarded','guardedWords'), ('--exit',): ('exit','exitWords'), ('--f16',): ('f16','convertWords'),
          ('--prologue',): ('prologue','prologueWords'), ('--guarded-prologue',): ('safe','safePrologue'), ('--tail',): ('tail','tailWords'), ('--guarded-exit',): ('warExit','warExitWords'), ('--store',): ('store','storeWords')}
if tuple(sys.argv[5:]) not in labels: sys.exit('unexpected arguments')
label, name = labels[tuple(sys.argv[5:])]
start, end = int(start,0), int(end,0)
importer = Path(__file__).resolve().parents[1]/'smoke/import_elf.py'
pc, data, descriptor = subprocess.check_output([sys.executable,importer,elf,symbol,'entry-bytes'],text=True).split()
pc, data = int(pc), bytes.fromhex(data)
if not 0 <= start < end <= len(data): sys.exit('invalid window')
# A saved listing starting at this entry is usable offline: the contiguous
# bytes through the selected end are checked identically in both paths.
listing = Path(os.environ['LLVM_LISTING']).read_text() if os.getenv('LLVM_LISTING') else subprocess.check_output([
    os.getenv('LLVM_OBJDUMP','llvm-objdump'),'-d','--mcpu=gfx950',f'--start-address={pc}',f'--stop-address={pc+end}',elf],text=True)
rows = []; converts = []; offset = 0
for match in re.finditer(r'// ([\da-fA-F]+): ((?:[\dA-Fa-f]{8}\b *)+)', listing):
    addr = int(match[1],16); words = [int(w,16) for w in match[2].split()]
    raw = struct.pack('<'+'I'*len(words),*words)
    if addr != pc+offset or data[offset:offset+len(raw)] != raw: sys.exit('disassembly mismatch')
    if offset >= start:
        if not rows and offset != start: sys.exit('start is not an instruction boundary')
        rows.append('['+','.join(map(hex,words))+']')
        if len(words)==1 and words[0] & 0xfe01ff00 == 0x7e001500: converts.append(words[0])
    offset += len(raw)
    if offset == end: break
if not rows or offset != end: sys.exit('incomplete window')
print(f'-- ELF SHA256 {hashlib.sha256(Path(elf).read_bytes()).hexdigest()}; PC [{pc+start:#x},{pc+end:#x}).')
if label == 'f16':
    if start != 0 or end != len(data) or not converts: sys.exit('expected complete entry with conversions')
    print(f'def rsrc1 : Nat := {int.from_bytes(bytes.fromhex(descriptor)[40:44], "little")}')
    print(f'def convertSites : Nat := {len(converts)}')
    print('def convertWords : List Nat := ['+','.join(map(hex,sorted(set(converts))))+']')
    sys.exit(0)
if label in ('prologue','safe'):
    # s[0:1]=kernarg, group IDs X/Y in s2/s3, packed local X, wave64.
    if start or descriptor != '0040020000000000380100000000000000000000000000000000000000000000000000003f0000003f03af00840100000800000000000000': sys.exit('unsupported launch ABI')
print(f'def {label}LdsBytes : Nat := {int.from_bytes(bytes.fromhex(descriptor)[:4], "little")}')
if label == 'store':
    chunks = []
    for i in range(0,len(rows),64):
        chunks.append(f'store{i}')
        print(f'private def {chunks[-1]} : List (List Nat) := ['+','.join(rows[i:i+64])+']')
    print('def storeBlocks := ['+','.join(chunks)+']')
else:
    print(f'def {name} : List (List Nat) := [\n'+',\n'.join(rows)+']')
