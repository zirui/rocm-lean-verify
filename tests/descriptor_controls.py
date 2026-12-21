"""CPU-only. Supply original and saturation-control unbundled MXFP8 ELFs (DESCRIPTOR.md)."""
from pathlib import Path
import subprocess
import sys
import tempfile

from elftools.elf.elffile import ELFFile

bad, fixed = map(Path, sys.argv[1:])
cli = Path(__file__).resolve().parents[1]/'examples/check_mxfp8_extent.py'
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    with bad.open('rb') as f:
        elf = ELFFile(f)
        sym = next(s for s in elf.get_section_by_name('.dynsym').iter_symbols()
                   if 'turbo_gemm_mxfp8_256' in s.name and s.name.endswith('e4m3_tES2_6__halffEEvPKT_PKT0_PKjSB_PT1_jjj'))
        text = elf.get_section(sym['st_shndx'])
        entry = text['sh_offset'] + sym['st_value'] - text['sh_addr']
    for name, offset, byte in [('mul-high',0x2af,0x96), ('unknown-op',0x2af,0xff),
                               ('other-srd',0x36a,1)]:
        data = bytearray(bad.read_bytes()); data[entry+offset] = byte
        (root/name).write_bytes(data)
    for label, obj, m, status, evidence in [
        ('below',bad,524272,0,'length=4294836224'), ('wrap',bad,524288,21,'length=0'),
        ('partial',bad,524304,21,'first_missing=131072'), ('clamp',fixed,524288,0,'length=4294967295'),
        ('decoded',root/'mul-high',524288,21,'first_missing=1'),
        ('unknown',root/'unknown-op',524288,22,'unknown:'), ('changed-use',root/'other-srd',524288,22,'unknown:')]:
        out = root/(label+'-result')
        p = subprocess.run([sys.executable,cli,obj,str(m),'8192',out],text=True,capture_output=True)
        assert p.returncode == status and evidence in p.stdout, (label,p.returncode,p.stdout,p.stderr)
        assert (out/'Certificate.lean').exists() == (status != 22)
        print(label,p.stdout.strip(),flush=True)

    # Same load and live-ins; overwrite the length via a scalar pair or introduce
    # a branch in formerly unrelated code. Neither may reuse the old result.
    for label, word in [('pair-clobber',0xbe820100), ('branch',0xbf820001)]:
        data = bytearray(bad.read_bytes())
        data[entry+0x2ec:entry+0x2f0] = word.to_bytes(4, 'little')
        (root/label).write_bytes(data)
    for label, obj, offset, status, evidence in [
        ('window',bad,'0x2a0',21,'first_missing=0'),
        ('window-high',root/'mul-high','0x2a0',21,'first_missing=1'),
        ('misaligned',bad,'0x2a1',22,'not an instruction boundary'),
        ('changed-pair',root/'pair-clobber','0x2a0',22,'config producer'),
        ('control-flow',root/'branch','0x2a0',22,'unsupported s_branch')]:
        out = root/(label+'-result')
        p = subprocess.run([sys.executable,cli.with_name('check_srd_window.py'),obj,sym.name,out,
                            offset,'0','2097152','48=524288','22=0','50=8192'],text=True,capture_output=True)
        assert p.returncode == status and evidence in p.stdout, (label,p.returncode,p.stdout,p.stderr)
        assert (out/'Certificate.lean').exists() == (status != 22)
        print(label,p.stdout.strip(),flush=True)
