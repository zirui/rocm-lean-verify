"""Independent VOPC oracle: XML mnemonics/operand widths, Python IEEE comparisons.
Write hardware inputs and CPU step cases. Pass a fresh output dir and pinned XML.
"""
import hashlib
import math
from pathlib import Path
import struct
import sys
import xml.etree.ElementTree as ET

out = Path(sys.argv[1]); out.mkdir(exist_ok=False)
xml = Path(sys.argv[2]).read_bytes()
assert hashlib.sha256(xml).hexdigest() == 'bb2a96f3db5c67d7c9b90e34559045c272f3536acdb03d16bc455f2f5b0a1597'
hardware_form = sys.argv[3] if len(sys.argv)>3 else 'e32'
assert hardware_form in ('e32','e64','literal','sdwa')
ops = {}
for ins in ET.fromstring(xml).findall('.//Instructions/Instruction'):
    e = ins.find("InstructionEncodings/InstructionEncoding[EncodingName='ENC_VOPC']")
    if e is not None:
        ops[int(e.findtext('Opcode'))] = ins.findtext('InstructionName')
assert len(ops)==198

def operands(typ, cls):
    w = int(typ[1:]); top = 1<<(w-1)
    if typ.startswith('F'):
        frac = {16:10,32:23,64:52}[w]; inf = top-(1<<frac)
        # IEEE class order: sNaN,qNaN,-inf,-normal,-denorm,-0,+0,+denorm,+normal,+inf.
        vals = [inf+1,inf+(1<<(frac-1)),top+inf,top+inf-1,top+1,top,0,1,inf-1,inf]
    else:
        vals = [0,1,2,top-1,top,top+1,2*top-2,2*top-1]
    pairs = []
    for lane in range(64):
        i = lane%len(vals); band = lane//len(vals)
        b = vals[[i,(i+1)%len(vals),len(vals)-1-i,0][band%4]]
        if cls: b = [1<<i,1<<((i+1)%10),1023,0][band%4]
        pairs.append((vals[i],b))
    return pairs

def predicate(name, a, b, preserve):
    _,_,pred,typ = name.split('_'); w=int(typ[1:]); mask=(1<<w)-1
    a &= mask
    if pred=='CLASS':
        frac = {16:10,32:23,64:52}[w]; exponent = (a & (mask>>1))>>frac; mantissa = a% (1<<frac); neg = a>>(w-1)
        if exponent==(1<<(w-1-frac))-1:
            k = (1 if mantissa & (1<<(frac-1)) else 0) if mantissa else (2 if neg else 9)
        elif exponent: k = 3 if neg else 8
        elif mantissa: k = 4 if neg else 7
        else: k = 5 if neg else 6
        return bool(b & (1<<k))
    def number(bits):
        bits &= mask
        if typ.startswith('F'):
            v = struct.unpack({16:'<e',32:'<f',64:'<d'}[w],bits.to_bytes(w//8,'little'))[0]
            tiny = {16:2**-14,32:2**-126,64:2**-1022}[w]
            return 0.0 if not preserve and abs(v)<tiny else v
        return bits-(1<<w) if typ.startswith('I') and bits>>(w-1) else bits
    a,b = number(a),number(b); un = math.isnan(a) or math.isnan(b)
    return {'F':False,'T':True,'TRU':True,'LT':a<b,'EQ':a==b,'LE':a<=b,'GT':a>b,'NE':a!=b,
            'LG':not un and a!=b,'GE':a>=b,'O':not un,'U':un,'NGE':not a>=b,'NLG':un or a==b,
            'NGT':not a>b,'NLE':not a<=b,'NEQ':a!=b,'NLT':not a<b}[pred]

with (out/'steps.tsv').open('w') as steps,(out/'inputs.bin').open('wb') as raw,(out/'oracle.tsv').open('w') as oracle:
    for op,name in sorted(ops.items()):
        typ=name.split('_')[-1]; wide=typ.endswith('64'); cls='_CLASS_' in name
        inputs=operands(typ,cls)
        for form in ('e32','e64','literal','sdwa'):
            if form=='sdwa' and wide: continue
            half=typ.endswith('16'); ma=5 if half else 6; mb=6 if cls else 4 if half else 5
            pairs = [(((x<<16)|((~x)&65535)) if half else x,
                      y if cls else (y | ((~y&65535)<<16)) if half else y) for x,y in inputs] if form=='sdwa' else inputs
            arg = 0xbca0 if typ.endswith('16') else 0xbfc00000
            words = {'e32':[0x7c000000+op*2**17+4*512+258], 'e64':[0xd0000000+op*65536,260*512+258],
                     'literal':[0x7c000000+op*2**17+4*512+255,arg],
                     'sdwa':[0x7c000000+op*2**17+4*512+249,2+32768+(ma<<16)+(mb<<24)]}[form]
            for preserve in ([True] if cls or not typ.startswith('F') else [True,False]):
                for active in (2**64-1,0xa55555555555555a):
                    lit = (arg<<32 if wide and typ.startswith('F') else arg | (0xffffffff<<32) if typ=='I64' else arg)
                    selected = [(x>>16 if half else x,y if cls else y&65535 if half else y>>16) for x,y in pairs] if form=='sdwa' else pairs
                    vcc=sum(1<<i for i,(x,y) in enumerate(selected) if active>>i&1 and predicate(name,lit if form=='literal' else x,y,preserve))
                    execute = vcc if 'CMPX' in name else active
                    if form==hardware_form and preserve:
                        raw.write(struct.pack('<QQ',op,active)+b''.join(struct.pack('<QQ',x,y) for x,y in pairs))
                        print(op,active,vcc,execute,sep='\t',file=oracle)
                    print(','.join(map(str,words)),active,int(preserve),0 if form in ('e64','sdwa') else 106,vcc,execute,
                          ','.join(str(x) for x,_ in pairs),','.join(str(y) for _,y in pairs),sep='\t',file=steps)
with (out/'cases.inc').open('w') as f:
    special = hardware_form in ('sdwa','e64')
    print(f'#define IMPLIED_VCC {int(not special)}',file=f)
    print(f'#define NUM_CASES {264 if hardware_form=="sdwa" else 396}',file=f)
    print(r'#define GET_MASK "s_mov_b64 %1,vcc\n\t"' if not special else '#define GET_MASK ""', file=f)
    for op,name in sorted(ops.items()):
        wide = name.endswith('64')
        if hardware_form=='sdwa' and wide: continue
        dst = '%1' if special else 'vcc'
        src = '%4' if hardware_form!='literal' else ('0xbca0' if name.endswith('16') else '0xbfc00000')
        instruction = f'{name.lower()}_{hardware_form if special else "e32"} {dst}, {src}, %5'
        if hardware_form=='sdwa':
            instruction += f' src0_sel:{"WORD_1" if name.endswith("16") else "DWORD"} src1_sel:{"DWORD" if "_CLASS_" in name else "WORD_0" if name.endswith("16") else "WORD_1"}'
        print(f'case {op}: TEST("{instruction}",uint{64 if wide else 32}_t,uint{64 if wide and "_CLASS_" not in name else 32}_t); break;',file=f)
