"""Rebind all known regression entries, then run the Lean XML syntax decoder.
No GPU required. Usage: python3 tests/check_isa.py amdgpu_isa_cdna4.xml
"""
import csv
import gzip
import itertools
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

xml = Path(sys.argv[1]).resolve()
os.chdir(Path(__file__).resolve().parents[1])
lean = os.environ.get('LEAN_BIN','lean')
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    os.environ['LEAN_PATH'] = tmp
    with (out/'patterns').open('w') as f:
        subprocess.run([sys.executable,'tests/isa_patterns.py',xml],stdout=f,check=True)
    count = entries = 0
    with gzip.open('tests/captures/mi355x/isa_decode.tsv.gz','rt') as f, (out/'cases').open('w') as cases:
        for (image,name),rows in itertools.groupby(csv.DictReader(f,delimiter='\t'),lambda r: (r['image'],r['entry'])):
            mode = 'v5-entry' if Path(image).read_bytes()[8]==3 else 'entry-bytes'
            pc, hexcode, _ = subprocess.check_output([sys.executable,'smoke/import_elf.py',image,name,mode],text=True).split()
            data = bytes.fromhex(hexcode)
            off = 0
            for row in rows:
                n = int(row['dwords'])
                if int(row['pc'])!=int(pc)+off or n<1 or off+4*n>len(data):
                    sys.exit(f'{image}: noncontiguous or oversized reference row')
                # Do not give the decoder the oracle's instruction boundary.
                ws = [w for w, in struct.iter_unpack('<I',data[off:off+16])]
                mnemonic = re.sub('_(e32|e64|sdwa|dpp)$','',row['llvm_mnemonic']).upper()
                print(f'{image}:{row["pc"]}',mnemonic,n,*ws,sep='\t',file=cases)
                off += 4*n
                count += 1
            if off != len(data):
                sys.exit(f'{image}: incomplete disassembly')
            entries += 1
    (out/'RocmLeanVerify').mkdir()
    subprocess.run([lean,'-o',out/'RocmLeanVerify/Encoding.olean','RocmLeanVerify/Encoding.lean'],check=True)
    print(f'{entries} complete entry streams, {count} reference boundaries',flush=True)
    subprocess.run([lean,'--run','tests/Decode.lean',out/'patterns',out/'cases'],check=True)
