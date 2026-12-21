"""Independent dword arithmetic oracle for the shared-step e32/literal/e64 subset."""
import operator
import random
import sys
import xml.etree.ElementTree as ET

mask = (1<<32)-1

def signed(x, bits):
    x &= (1<<bits)-1
    return x-(1<<bits) if x>>(bits-1) else x

ops = {'V_ADD_U32':operator.add,'V_SUB_U32':operator.sub,'V_SUBREV_U32':lambda a,b:b-a,
       'V_MIN_I32':lambda a,b:min(signed(a,32),signed(b,32)), 'V_MAX_I32':lambda a,b:max(signed(a,32),signed(b,32)),
       'V_MIN_U32':min,'V_MAX_U32':max,'V_AND_B32':operator.and_,'V_OR_B32':operator.or_,
       'V_XOR_B32':operator.xor,'V_XNOR_B32':lambda a,b:~(a^b), 'V_LSHLREV_B32':lambda a,b:b<<(a&31),
       'V_LSHRREV_B32':lambda a,b:b>>(a&31), 'V_ASHRREV_I32':lambda a,b:signed(b,32)>>(a&31)}
for typ in ('I','U'):
    for hi in ('','HI_'):
        ops[f'V_MUL_{hi}{typ}32_{typ}24'] = lambda a,b,sgn=typ=='I',shift=32 if hi else 0: (
            (signed(a,24)*signed(b,24) if sgn else (a&0xffffff)*(b&0xffffff)) >> shift)

# Use XML opcodes for both layouts; do not derive one from the other.
rng = random.Random(950)
pairs = [(0,0),(1,mask),(mask,1),(31,0x80000000),(32,0x80000000),(0x800000,0x7fffff),
         (0xff800000,0x800000),(0x017fffff,0x017fffff),(mask,mask)] + [(rng.getrandbits(32),rng.getrandbits(32)) for _ in range(32)]
for ins in ET.parse(sys.argv[1]).findall('.//Instructions/Instruction'):
    name=ins.findtext('InstructionName')
    if name not in ops: continue
    calc=ops.pop(name)
    enc={e.findtext('EncodingName'):int(e.findtext('Opcode')) for e in ins.findall('InstructionEncodings/InstructionEncoding')}
    for a,b in pairs:
        for form,words in [('e32',[enc['ENC_VOP2']<<25|6<<17|4<<9|258]),
                           ('literal',[enc['VOP2_INST_LITERAL']<<25|6<<17|4<<9|255,a]),
                           ('e64',[0xd0000000|enc['ENC_VOP3']<<16|6,260<<9|258])]:
            print(name,form,','.join(map(str,words)),a,b,calc(a,b)&mask,sep='\t')
assert not ops, f'unbound integer opcodes: {list(ops)}'
