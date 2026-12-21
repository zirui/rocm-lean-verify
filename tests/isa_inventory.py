"""Generate the CDNA4 encoding denominator from AMD's public ISA XML. Not a decoder."""
import csv
import hashlib
import re
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

xml = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(xml).hexdigest() != 'bb2a96f3db5c67d7c9b90e34559045c272f3536acdb03d16bc455f2f5b0a1597':
    sys.exit('expected pinned amdgpu_isa_cdna4.xml; review new releases separately')
root = ET.fromstring(xml)
fields = {}
for enc in root.findall('.//Encodings/Encoding'):
    parts=[]
    for f in enc.findall('.//BitMap/Field'):
        spans = '+'.join(f"{span.findtext('BitOffset')}:{span.findtext('BitCount')}" for span in f.findall('BitLayout/Range'))
        parts.append(f"{f.findtext('FieldName')}[{spans}]")
    fields[enc.findtext('EncodingName')] = ','.join(parts)
spaces = {'ENC_DS':'workgroup LDS / GDS', 'ENC_FLAT':'flat segment resolution',
          'ENC_FLAT_GLBL':'global', 'ENC_FLAT_SCRATCH':'private scratch',
          'ENC_MTBUF':'typed buffer descriptor', 'ENC_MUBUF':'buffer descriptor / direct-to-LDS / cache control',
          'ENC_SMEM':'scalar memory / descriptor / cache control'}
sections = 'SOP2 SOPK SOP1 SOPC SOPP SMEM VOP2 VOP1 VOPC VOP3P VOP3 DS MUBUF MTBUF FLAT'.split()
repo = Path(__file__).resolve().parents[1]
with (repo/'tests/isa_rules.tsv').open() as f:
    rules = {}
    for row in csv.DictReader(f, delimiter='\t'):
        key = (row['mnemonic'],row['encoding'],row['condition'])
        if key in rules:
            sys.exit(f'duplicate evidence: {key}')
        rules[key] = row
writer = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
writer.writerow(['manual_family','mnemonic','encoding','condition','opcode','fields','reads','writes','group','subgroups','addressing_context','level','event','mode_or_restriction','rule','test'])
seen, refs = set(), set()
for inst in root.findall('.//Instructions/Instruction'):
    name = inst.findtext('InstructionName')
    group = inst.find('FunctionalGroup')
    vop2 = inst.findtext("InstructionEncodings/InstructionEncoding[EncodingName='ENC_VOP2']/Opcode")
    for enc in inst.findall('InstructionEncodings/InstructionEncoding'):
        form = enc.findtext('EncodingName')
        family = form.removeprefix('ENC_').split('_')[0]
        if family == 'VOP3PX2':
            family = 'VOP3P'
        operands = enc.findall('Operands/Operand')
        def direction(attr):
            return ','.join(f"{op.findtext('FieldName') or '-'}:{op.findtext('OperandType')}:{op.findtext('OperandSize')}:{op.findtext('DataFormatName')}" for op in operands if op.get(attr)=='true')
        condition = enc.findtext('EncodingCondition')
        key = (name,form,condition)
        if key in seen: sys.exit(f'duplicate XML key {key}')
        seen.add(key)
        evidence = rules.pop(key, {})
        if form in ('ENC_SOP1','SOP1_INST_LITERAL') and int(enc.findtext('Opcode')) in (*range(28),40,41,48,55):
            src = next(v for v in operands if v.get('Input')=='true')
            if form=='ENC_SOP1' or src.findtext('OperandSize')=='32':
                evidence = dict(level='value',event='register/SCC',mode_or_restriction='ordinary aligned SGPR(s); register or dword literal source; implicit old destination for CMOV/BITSET',
                                rule='RocmLeanVerify/Scalar.lean:unary;RocmLeanVerify/Ingress.lean:step',test='tests/ScalarReplay.lean:main')
        if (form in ('ENC_SOPC','SOPC_INST_LITERAL') and int(enc.findtext('Opcode')) not in (16,17)) or (form=='ENC_SOPK' and int(enc.findtext('Opcode'))<=15):
            evidence = dict(level='value',event='predicate/SCC or immediate SGPR update',mode_or_restriction='ordinary aligned SGPRs, shared dword literal in SOPC; signed vs unsigned SOPK immediate; no special control state',
                            rule='RocmLeanVerify/Ingress.lean:step;RocmLeanVerify/Scalar.lean:compare32',test='tests/ScalarReplay.lean:main')
        if form == 'ENC_SOP2' and condition == 'default' and int(enc.findtext('Opcode')) not in (41,43):
            evidence = dict(level='value', event='register/SCC', mode_or_restriction='regular SGPR probe; MAX tie SCC unknown; BFE offset+width within word',
                            rule='RocmLeanVerify/Scalar.lean:eval', test='tests/Sop2Replay.lean:replay')
        if name.startswith(('V_CMP_','V_CMPX_')) and form in ('ENC_VOPC','VOPC_INST_LITERAL','ENC_VOP3','VOPC_VOP_SDWA_SDST_ENC'):
            evidence = dict(level='value', event='operand-test/VCC/EXEC', mode_or_restriction='e32 VGPR/literal, unmodified e64 or 16/32-bit SDWA source selection; non-trapping FP; class in preserve mode; no abs/neg/clamp or exception flags',
                            rule='RocmLeanVerify/Compare.lean:eval;RocmLeanVerify/Ingress.lean:step',test='tests/CompareReplay.lean:main')
        if vop2 is not None and int(vop2) in (*range(6,10),*range(12,22),52,53,54,61) and form in ('ENC_VOP2','VOP2_INST_LITERAL','ENC_VOP3'):
            evidence = dict(level='value',event='active-lane VGPR',mode_or_restriction='dword integer, ordinary registers/inline integers or e32 literal; unmodified, no carry; SCC/VCC unchanged',
                            rule='RocmLeanVerify/Ingress.lean:IntALU.eval;RocmLeanVerify/Ingress.lean:IntALU.renamed',test='tests/IntegerReplay.lean:main;tests/IntegerProjection.lean:encodings')
        rule = evidence.get('rule','RocmLeanVerify/Encoding.lean:decode')
        test = evidence.get('test','tests/Decode.lean:main')
        refs.update((rule+';'+test).split(';'))
        writer.writerow([f'12.{1+sections.index(family)}', name, form, condition,
                         enc.findtext('Opcode'), fields[form], direction('Input'), direction('Output'),
                         group.findtext('Name'), ','.join(s.text for s in group.findall('.//Subgroup')),
                         spaces.get(form,'register/control'), evidence.get('level','decoded-only'), evidence.get('event','no modeled event'),
                         evidence.get('mode_or_restriction','identity and length only; no operand legality or effects'),
                         rule,test])
if len(seen)!=2568: sys.exit('incomplete CDNA4 encoding ledger')
for ref in refs:
    path,symbol=ref.split(':')
    if not re.search(r'\b(?:def|theorem|abbrev)\s+(?:\w+\.)*'+re.escape(symbol)+r'\b',(repo/path).read_text()):
        sys.exit(f'missing rule or test declaration: {ref}')
if rules:
    sys.exit(f'forms missing from pinned XML: {list(rules)}')
