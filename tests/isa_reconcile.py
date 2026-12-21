"""Compare instruction headings in the pinned PDF with the independent XML ledger.
Output lists differences for review. Missing heading != unsupported hardware.
"""
import csv
import hashlib
from pathlib import Path
import re
import sys

from pypdf import PdfReader

pdf, ledger = map(Path, sys.argv[1:])
if hashlib.sha256(pdf.read_bytes()).hexdigest() != 'c459fb8db759006da52df57b5d7b913686ed7a68b52dc76e3f557f553a5d667f':
    sys.exit('unexpected CDNA4 PDF revision')
manual = {}
family = None
for page, contents in enumerate(PdfReader(pdf).pages, 1):
    for line in contents.extract_text().splitlines():
        if line.strip() == '12.16. Instruction Limitations':
            family = 'end'
            break
        section = re.fullmatch(r'(12\.\d+)\. .+ Instructions',line.strip())
        heading = re.fullmatch(r'([A-Z][A-Z0-9]*_[A-Z0-9_]+) (\d+)',line.strip())
        if section:
            family = section[1]
        elif family and heading:
            manual[family,heading[1],int(heading[2])] = page
    if family == 'end':
        break
with ledger.open() as f:
    xml = {(r['manual_family'],r['mnemonic'],int(r['opcode'])) for r in csv.DictReader(f,delimiter='\t')}
if {s for s,_,_ in manual} != {f'12.{i}' for i in range(1,16)}:
    sys.exit('incomplete PDF heading extraction')
print('source\tsection\tmnemonic\topcode\tpdf_page')
for k in sorted(xml ^ manual.keys()):
    print('pdf-only' if k in manual else 'xml-only',*k,manual.get(k,'-'),sep='\t')
print(f'{len(manual)} PDF headings, {len(xml)} distinct XML family/name/opcode tuples, '
      f'{len(xml & manual.keys())} identical, {len(xml-manual.keys())} XML-only, {len(manual.keys()-xml)} PDF-only',file=sys.stderr)
