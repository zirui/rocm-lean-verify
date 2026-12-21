"""Independent SOPC/SOPK reference: signed predicates, bit tests and 16-bit immediates."""
import operator
import sys
import xml.etree.ElementTree as ET

U32 = (1<<32)-1
pred = dict(EQ=operator.eq, LG=operator.ne, LT=operator.lt, LE=operator.le, GT=operator.gt, GE=operator.ge)

def signed(x, bits):
    sign=1<<(bits-1)
    return (x & (sign-1)) - (x & sign)

def compare(name, x, y):
    _,_,relation,ty = name.split('_')
    width=int(ty[1:]); mask=(1<<width)-1
    return pred[relation](signed(x,width),signed(y,width)) if ty.startswith('I') else pred[relation](x&mask,y&mask)

pairs = [(0,0),(1,1),(0,0xffffffff),(0xffffffff,0),(0x80000000,0x7fffffff),
         (0x8000000000000000,63),(0x80000000,63),(1,64),(0x100000001,1),
         (0x7fffffff,1),(0x80000000,0xffff),(0xffff8000,0x8000)]
for ins in ET.parse(sys.argv[1]).findall('.//Instructions/Instruction'):
    name=ins.findtext('InstructionName')
    for enc in ins.findall('InstructionEncodings/InstructionEncoding'):
        form=enc.findtext('EncodingName'); op=int(enc.findtext('Opcode'))
        if form in ('ENC_SOPC','SOPC_INST_LITERAL') and op not in (16,17):
            c=enc.findtext('EncodingCondition'); lit0='lit_0' in c; lit1='lit_1' in c
            # s[8:9], s[4:5], or one shared literal word, in either source position.
            word=0xbf000000 | op<<16 | (255 if lit1 else 4)<<8 | (255 if lit0 else 8)
            for x,y in pairs:
                lit=(x if lit0 else y)&U32; a=lit if lit0 else x; b=lit if lit1 else y
                if 'BITCMP' in name:
                    width=int(name.split('_B')[-1]); flag=((a>>(b%width))&1)==int(name.split('_')[1][-1])
                else: flag=compare(name,a,b)
                words=[word,lit] if lit0 or lit1 else [word]
                for carry in (0,1): print(name,','.join(map(str,words)),x,y,carry,y,int(flag),sep='\t')
        elif form=='ENC_SOPK' and op<=15:
            for x,raw in pairs:
                imm=raw&65535; si=signed(imm,16); old=(0x3210dcba<<32)|(x&U32)
                for carry in (0,1):
                    z=x; flag=carry
                    if name.startswith('S_CMPK_'): flag=compare(name,x,si if name.endswith('I32') else imm)
                    elif name=='S_ADDK_I32':
                        z=signed(x,32)+si; flag=not -(1<<31)<=z<(1<<31)
                    elif name=='S_MULK_I32': z=x*si
                    elif name=='S_MOVK_I32' or (name=='S_CMOVK_I32' and carry): z=si
                    elif name!='S_CMOVK_I32': raise ValueError(name)
                    word=0xb0040000 | op<<23 | imm
                    print(name,word,x,old,carry,(old&~U32)|(z&U32),int(flag),sep='\t')
