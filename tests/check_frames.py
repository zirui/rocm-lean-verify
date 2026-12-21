"""Blind frame-transfer round 2: full v5 native-preload entries, no modified rules."""
import csv
import gzip
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

os.chdir(Path(__file__).resolve().parents[1])
with gzip.open('tests/captures/mi355x/isa_decode.tsv.gz','rt') as f:
    oracle = list(csv.DictReader(f,delimiter='\t'))
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp); os.environ['LEAN_PATH']=tmp
    lean = os.environ.get('LEAN_BIN','lean'); (out/'RocmLeanVerify').mkdir()
    defs=[]
    for label,filename,digest in [
        ('rmsOnly','primus/frame/rmsnorm_fwd_kernel.hsaco','9fa49ee24eb620e981c31ccf41d8f7710a39d159cd151d72e34e2c52e0569ec8'),
        ('quantOnly','aiter/crs/_quant_layernorm_kernel.hsaco','38cf462f0d44f9955affa8d3793323f670bcc3a254cf0b73b11d86808f09cbef'),
        ('rmsBF','primus/frame3/rmsnorm_fwd_kernel.hsaco','6c3d7fb48f74405013123c7d8578f3679b767ad363bf14d9b0924329feafe1a8'),
        ('quantAdd','aiter/crs/_quant_fused_add_layernorm_kernel.hsaco','1153b2c7be3042d133cf67da26414091799044f323c3048dd5814bfdbe507767')]:
        obj = Path('tests/fixtures')/filename
        if hashlib.sha256(obj.read_bytes()).hexdigest()!=digest: sys.exit('wrong holdout')
        pc,code,kd = subprocess.check_output([sys.executable,'smoke/import_elf.py',obj,obj.stem,'v5-entry'],text=True).split()
        data=bytes.fromhex(code); desc=bytes.fromhex(kd)
        if struct.unpack_from('<H',desc,50)[0]!=14 or struct.unpack_from('<I',desc,40)[0]>>12&255!=0xf0:
            sys.exit(f'{obj}: ABI or FP mode changed')
        rows=[]; off=256
        for row in oracle:
            if row['image']!=str(obj) or row['entry']!=obj.stem or int(row['pc'])<int(pc)+256: continue
            if int(row['pc'])!=int(pc)+off: sys.exit(f'{obj}: hole at +{off:#x}')
            n=int(row['dwords']); rows.append(list(struct.unpack_from(f'<{n}I',data,off))); off+=4*n
        if off!=len(data): sys.exit(f'{obj}: incomplete entry')
        defs.append(f'def {label} : List (List Nat) := {rows}')
        print(f'{label}: {digest} entry {int(pc):#x} [+0x100,+{off:#x}), {len(rows)} instructions',flush=True)
    src=out/'FrameWords.lean'; src.write_text('\n'.join(defs)+'\n')
    subprocess.run([lean,f'--root={tmp}','-o',out/'FrameWords.olean',src],check=True)
    for mod in ('Memory','Rounding','VMWindow','Scalar','Compare','PackedOp','MatrixI8','Ingress','FetchProjection'):
        subprocess.run([lean,'-o',out/f'RocmLeanVerify/{mod}.olean',f'RocmLeanVerify/{mod}.lean'],check=True)
    subprocess.run([lean,'tests/FrameTransfer.lean'],check=True)
