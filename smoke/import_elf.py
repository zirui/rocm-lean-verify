"""Trusted importer for ROCm-produced ELF files (not a hostile ELF validator).
Read the actual loadable bytes; emit only integer literals as Lean data.
"""
import hashlib
import struct
import sys

from elftools.elf.elffile import ELFFile


def require(ok, message):
    if not ok:
        print(f"unsupported: {message}", file=sys.stderr)
        sys.exit(20)


with open(sys.argv[1], "rb") as f:
    require(f.read(9) == b"\x7fELF\x02\x01\x01\x40\x04", "expected AMDHSA ELF64 v6")
    elf = ELFFile(f)
    require(elf['e_type'] == 'ET_DYN' and elf['e_machine'] == 'EM_AMDGPU'
            and elf['e_flags'] == 0x54f, "expected gfx950 target profile")
    require(not any(s['sh_type'] in ('SHT_RELA', 'SHT_REL') for s in elf.iter_sections()),
            "relocations")

    def symbol(name, kind, flags):
        hits = elf.get_section_by_name('.dynsym').get_symbol_by_name(name) or []
        require(len(hits) == 1 and hits[0]['st_info']['type'] == kind, name)
        addr, size = hits[0]['st_value'], hits[0]['st_size']
        segments = [s for s in elf.iter_segments() if s['p_type'] == 'PT_LOAD'
                    and s['p_vaddr'] <= addr and addr + size <= s['p_vaddr'] + s['p_filesz']]
        require(len(segments) == 1 and segments[0]['p_flags'] == flags, name + ' segment')
        s = segments[0]
        f.seek(s['p_offset'] + addr - s['p_vaddr'])
        data = f.read(size)
        require(len(data) == size, name + ' truncated')
        return addr, data

    name = sys.argv[2]
    pc, code = symbol(name, 'STT_FUNC', 5)
    base, kd = symbol(name + '.kd', 'STT_OBJECT', 4)
    # Freeze one reviewed dispatch ABI; the signed entry offset varies with linking.
    profile = bytes.fromhex('00000000000000001000000000000000') + bytes(24) + bytes.fromhex(
        '00000000000000004000af00840000000800000000000000')
    mode = sys.argv[3] if len(sys.argv) == 4 else 'transfer'
    if mode == 'exchange':
        profile = bytes.fromhex('00480000000000001000000000000000') + bytes(28) + bytes.fromhex(
            '020000004100af00881000000a00000000000000')
        address, data = symbol('exchange_map', 'STT_OBJECT', 4)
        require(len(data) == 128 * 12, 'exchange map size')
        print('def tableAddr : Nat :=', address)
        print('def tableWords : Array Nat := #[' + ','.join(map(str, struct.unpack('<384I', data))) + ']')
    elif mode == 'primus-b128':
        # Advisory Bytes16 profile: freeze every entry bit except the row stride
        # and scratch base literals. Never emit authorization for this mode.
        require(len(code) == 696 and len(kd) == 64, 'Bytes16 profile size')
        stride = int.from_bytes(code[0xf0:0xf2], 'little')
        scratch = int.from_bytes(code[0x88:0x8c], 'little')
        masked = code[:0x88] + bytes(4) + code[0x8c:0xf0] + bytes(2) + code[0xf2:]
        require(hashlib.sha256(masked).hexdigest() ==
                '0167271328175d2a75bdc20bb45ecac33fde53c2ccd7eeaec86b4f6f868d1a62', 'Bytes16 entry shape')
        require(256 <= stride < 32768 and stride % 16 == 0 and scratch == 16*stride,
                'Bytes16 aligned pitch and spill base')
        require(kd[4:16] == bytes.fromhex('000000002001000000000000') and
                kd[24:] == bytes(20) + bytes.fromhex('03000000c100af00881300000a00000000000000'),
                'Bytes16 dispatch ABI')
        require(int.from_bytes(kd[:4], 'little') == scratch + 4096 <= 160*1024 and
                base + struct.unpack_from('<q', kd, 16)[0] == pc, 'Bytes16 LDS extent/entry')
        print(pc, stride // 16)
        sys.exit(0)
    elif mode == 'mfma':
        profile = profile[:44] + bytes([1]) + profile[45:]
    else:
        require(mode == 'transfer', 'profile')
    print('def entryPC : Nat :=', pc)
    require(len(kd) == 64 and kd[:16] + bytes(8) + kd[24:] == profile, 'kernel descriptor')
    require(base + struct.unpack_from('<q', kd, 16)[0] == pc, 'descriptor entry')
    require(0 < len(code) <= 1024 and len(code) % 4 == 0, 'entry size')
    words = struct.unpack(f'<{len(code)//4}I', code)
    print('def objectWords : List Nat := [' + ', '.join(map(hex, words)) + ']')
