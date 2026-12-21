"""Generate instruction identity/length predicates, not execution semantics.
Input is AMD's pinned CDNA4 XML; output is data for the Lean syntax decoder.
"""
import hashlib
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

xml = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(xml).hexdigest() == 'bb2a96f3db5c67d7c9b90e34559045c272f3536acdb03d16bc455f2f5b0a1597'
r = ET.fromstring(xml)
encodings = {e.findtext('EncodingName'):e for e in r.findall('.//Encodings/Encoding')}

def span(e, field):
    f, = [f for f in e.findall('.//BitMap/Field') if f.findtext('FieldName') == field]
    seg, = f.findall('BitLayout/Range')
    return int(seg.findtext('BitOffset')), int(seg.findtext('BitCount'))

def constraints(e, node):
    op = node.get('type')
    if node.tag == 'lit' and node.get('val') == '1':
        return []
    if op == '&&':
        return constraints(e,node[0]) + constraints(e,node[1])
    assert op in ('==','!=','.notwithin') and node[0].get('type')=='.fieldderef'
    field = node[0].find('id').get('val')
    off, width = span(e,field)
    vals = list(node[1]) if op=='.notwithin' else [node[1]]
    return [(((1<<width)-1)<<off,int(v.get('val'))<<off,op=='==') for v in vals if v.tag != 'ty']

for i in r.findall('.//Instructions/Instruction'):
    for enc in i.findall('InstructionEncodings/InstructionEncoding'):
        form,cond,opcode = enc.findtext('EncodingName'),enc.findtext('EncodingCondition'),int(enc.findtext('Opcode'))
        e = encodings[form]
        off,width = span(e,'OP')
        mask = int(e.findtext('EncodingIdentifierMask'),2)
        # The PX2 identifier in XML names the MFMA suffix. It must follow
        # the scale prefix (cf. CDNA4 §7.2.1, reviewed shipped GemmMatrix sites).
        prefix = form=='ENC_VOP3PX2'
        shift = off-64 if prefix else off
        bits, = [int(x.text,2) for x in e.findall('EncodingIdentifiers/EncodingIdentifier') if int(x.text,2)>>shift & ((1<<width)-1)==opcode]
        if prefix:
            mask,bits = (mask<<64)|0xffff0000,(bits<<64)|0xd3ac0000
        conditions = [c.find('CondtionExpression')[0] for c in e.findall('EncodingConditions/EncodingCondition') if c.findtext('ConditionName')==cond]
        assert conditions or form in ('ENC_FLAT_GLBL','ENC_FLAT_SCRATCH') and cond=='default'
        alternatives = [constraints(e,c) for c in conditions]
        assert not alternatives or all(x==alternatives[0] for x in alternatives)
        forbid = []
        for m,v,equal in (alternatives[0] if alternatives else []):
            if equal:
                assert not (mask&m&(bits^v))
                mask,bits = mask|m,bits|v
            else:
                forbid.extend((m,v))
        assert mask & 0xfc000000 == 0xfc000000 and bits & mask == bits
        print(i.findtext('InstructionName'),form,cond,int(e.findtext('BitCount'))//32,mask,bits,*forbid,sep='\t')
