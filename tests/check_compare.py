"""Rebind VOPC sites, compare VCC/destination and EXEC with MI355X and Lean."""
import csv
import gzip
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

xml = Path(sys.argv[1]).resolve()
os.chdir(Path(__file__).resolve().parents[1])
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    for form, folder, digest in [
        ('e32','','b53f30a5f98f3346ac32c6e769f545b77cce7d5bbe677ffd8bffaabd1e7d5c19'),
        ('e64','e64','b4cec73c13b2400c218bcecabd70a50267ef10d1862afb4ca5c5da46a913a798'),
        ('literal','literal-fixed','fe633b7346d4ffdc5219250c29a90391ee5c258bb3ada19931e8d89bc19f40b3'),
        ('sdwa','sdwa','168cfd89956fd468b4036d849116e19e349a124af17b7d14bfd8b3e9f08557b0'),
    ]:
        cap = Path('tests/captures/mi355x/compare')/folder
        obj = cap/'probe.hsaco'
        if hashlib.sha256(obj.read_bytes()).hexdigest() != digest:
            sys.exit(f'{obj}: not the dispatched probe')
        _, hexcode, kd = subprocess.check_output([sys.executable,'smoke/import_elf.py',obj,'_Z5probePK5InputP5Masks','entry-bytes'],text=True).split()
        # In the descriptor dump the relative entry PC is omitted; RSRC1 is at +40.
        if (struct.unpack_from('<I',bytes.fromhex(kd),40)[0] >> 16) & 15 != 15:
            sys.exit('not preserve-denorm FP32 and FP16/64 mode')
        code = bytes.fromhex(hexcode); words = struct.unpack(f'<{len(code)//4}I',code)
        sites = []
        for i in range(4,len(words)-7):
            if words[i-3:i] != (0xbeea01c1,0xbefe010a,0xbf800003):
                continue
            saved = words[i-4]//65536%128; end = i+(1 if form=='e32' else 2)
            tail = [0xbf800003] + {'e32':[0xbe80016a],'e64':[0xbe8c016a],'sdwa':[0xbe8c016a],'literal':[0xbe80016a,0xbe8c016a]}[form] + [0xbe84017e,0xbefe0100+saved]
            if words[i-4] != 0xbe80017e+65536*saved or list(words[end:end+len(tail)]) != tail:
                sys.exit('bad VCC/EXEC capture or restore')
            sites.append(words[i:end])
        cases = out/form
        subprocess.run([sys.executable,'tests/compare_cases.py',cases,xml,form],check=True)
        expected = (cases/'oracle.tsv').read_bytes()
        count = 132 if form=='sdwa' else 198
        if len(expected.splitlines())!=2*count or expected!=(cap/'results.tsv').read_bytes():
            sys.exit(f'{form}: silicon and independent oracle disagree')
        encodings = {tuple(map(int,line.split('\t')[0].split(','))) for line in (cases/'steps.tsv').read_text().splitlines()}
        encodings = {ws for ws in encodings if ('e32' if len(ws)==1 else 'e64' if ws[0]>>24==0xd0 else 'sdwa' if ws[0]%512==249 else 'literal')==form}
        if len(encodings)!=count or sorted(sites)!=sorted(encodings):
            sys.exit(f'{form}: missing/changed instruction words')
        print(f'{form}: {len(sites)} bound instructions, {2*count} matching silicon mask pairs',flush=True)
    os.environ['LEAN_PATH']=tmp; lean=os.environ.get('LEAN_BIN','lean')
    (out/'RocmLeanVerify').mkdir()
    for mod in ('Memory','VMWindow','Offset','Scalar','Compare','PackedOp','Rounding','MatrixI8','Ingress'):
        subprocess.run([lean,'-o',out/f'RocmLeanVerify/{mod}.olean',f'RocmLeanVerify/{mod}.lean'],check=True)
    subprocess.run([lean,'--run','tests/CompareReplay.lean',cases/'steps.tsv'],check=True)
    subprocess.run([lean,'-DwarningAsError=true','tests/IntegerProjection.lean'],check=True)
    for replay,generators in [('IntegerReplay',['int_alu_cases']),('ScalarReplay',['sop1_cases','scalar_compare_cases'])]:
        table = out/f'{replay}.tsv'
        with table.open('w') as f:
            for generator in generators:
                subprocess.run([sys.executable,f'tests/{generator}.py',xml],stdout=f,check=True)
        subprocess.run([lean,'--run',f'tests/{replay}.lean',table],check=True)

    cap = Path('tests/captures/mi355x/acc'); mat = cap.parent/'mfma_i8'; defs=[]
    for obj,digest in [(cap/'acc.hsaco','eabb7c27a7aa1819760f2e8e9961cd2543a84036cb3f09811665d94e184f14bd'),
                       (mat/'mat.hsaco','62464be0ed1b31d08519ad74857ccefe043f9aff5695782243f71f9cc40904e6')]:
        if hashlib.sha256(obj.read_bytes()).hexdigest()!=digest: sys.exit(f'{obj}: not the dispatched code')
    with gzip.open('tests/captures/mi355x/isa_decode.tsv.gz','rt') as f:
        oracle=list(csv.DictReader(f,delimiter='\t'))
    for name,obj,symbol,start,end,bank in [
        ('accWords',cap/'acc.hsaco','_Z5movesmP6Values',0,0x74,1),
        ('mat32',mat/'mat.hsaco','_Z3matILi32EEvPK4LanePDv4_i',0x4c,0x294,3),
        ('mat64',mat/'mat.hsaco','_Z3matILi64EEvPK4LanePDv4_i',0x4c,0x294,4)]:
        pc,code,kd=subprocess.check_output([sys.executable,'smoke/import_elf.py',obj,symbol,'entry-bytes'],text=True).split()
        if struct.unpack_from('<I',bytes.fromhex(kd),36)[0]&63 != bank: sys.exit('changed accumulator allocation')
        data=bytes.fromhex(code); offset=start; rows=[]
        for r in oracle:
            if r['image']!=str(obj) or r['entry']!=symbol or int(r['pc'])<int(pc)+start or offset>=end: continue
            if int(r['pc'])!=int(pc)+offset: sys.exit('missing instruction')
            n=int(r['dwords']); rows.append(list(struct.unpack_from(f'<{n}I',data,offset))); offset+=4*n
        if offset!=end: sys.exit('incomplete capture')
        defs.append(f'def {name} : List (List Nat) := {rows}')
    src=out/'AccWords.lean'; src.write_text('\n'.join(defs)+'\n')
    subprocess.run([lean,f'--root={out}','-o',out/'AccWords.olean',src],check=True)
    subprocess.run([lean,'-DwarningAsError=true','--run','tests/AccReplay.lean',cap/'results.tsv'],check=True)
    subprocess.run([lean,'-DwarningAsError=true','--run','tests/MatrixI8Replay.lean',mat],check=True)
