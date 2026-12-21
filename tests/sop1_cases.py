"""Generate independently expected regular SGPR SOP1 transitions from XML names/widths."""
import sys
import xml.etree.ElementTree as ET

old=0x89abcdef76543210
for ins in ET.parse(sys.argv[1]).findall('.//Instructions/Instruction'):
    enc=ins.find("InstructionEncodings/InstructionEncoding[EncodingName='ENC_SOP1']")
    if enc is None: continue
    op=int(enc.findtext('Opcode')); name=ins.findtext('InstructionName')
    if op>27 and op not in (40,41,48,55): continue
    args=enc.findall('Operands/Operand'); field={v.findtext('FieldName'):v for v in args}
    width=int(field['SSRC0'].findtext('OperandSize')); dst=int(field['SDST'].findtext('OperandSize'))
    sets=any(v.get('Output')=='true' and v.findtext('OperandType')=='OPR_SSRC_SPECIAL_SCC' for v in args)
    for x in (0,1,2,31,32,63,64,127,128,0x8000,0x80000000,0xffff3333,0xffffffff,1<<63,(1<<64)-1,old):
        a=x%(1<<width); bits=f'{a:0{width}b}'
        for carry in (0,1):
            if name.startswith('S_MOV_'): y=a
            elif name.startswith('S_CMOV_'): y=a if carry else old
            elif name.startswith('S_NOT_'): y=~a
            elif name.startswith(('S_WQM_','S_QUADMASK_')):
                whole='WQM' in name
                y=sum((15<<(4*i) if whole else 1<<i) for i in range(width//4) if (a>>(4*i))&15)
            elif name.startswith('S_BREV_'): y=int(bits[::-1],2)
            elif name.startswith('S_BCNT'): y=bits.count(name[6])
            elif name.startswith('S_FF'): y=bits[::-1].find(name[4])
            elif name.startswith('S_FLBIT'): y=bits.find('0' if 'B' not in name[8:] and bits.startswith('1') else '1')
            elif name.startswith('S_SEXT_'):
                n=int(name.rsplit('I',1)[1]); y=int.from_bytes((a%(1<<n)).to_bytes(n//8,'little'),'little',signed=True)
            elif name.startswith('S_BITSET'): y=old|(1<<(a%dst)) if 'SET1' in name else old&~(1<<(a%dst))
            elif name=='S_ABS_I32': y=abs(int.from_bytes(a.to_bytes(4,'little'),'little',signed=True))
            elif name=='S_BITREPLICATE_B64_B32': y=int(''.join(ch*2 for ch in bits),2)
            else: raise ValueError(name)
            y %= 1<<dst
            want=y if dst==64 else (old>>32<<32)|y
            for src in ([8,255] if width==32 else [8]):
                words=[0xbe840000|op<<8|src]+([a] if src==255 else [])
                print(name,','.join(map(str,words)),x,old,carry,want,int(bool(y)) if sets else carry,sep='\t')
