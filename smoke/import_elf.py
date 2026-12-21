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


mode = sys.argv[3] if len(sys.argv) >= 4 else 'transfer'
with open(sys.argv[1], "rb") as f:
    header = f.read(9)
    versions = (3, 4) if mode == 'inventory' else (3,) if mode == 'v5-entry' else (4,)
    require(header[:8] == b"\x7fELF\x02\x01\x01\x40" and header[8:] in [bytes([v]) for v in versions],
            'expected AMDHSA ELF64 code object version ' + '/'.join(str(v + 2) for v in versions))
    elf = ELFFile(f)
    require(elf['e_type'] == 'ET_DYN' and elf['e_machine'] == 'EM_AMDGPU'
            and elf['e_flags'] == 0x54f, "expected gfx950 target profile")
    require(not any(s['sh_type'] in ('SHT_RELA', 'SHT_REL') for s in elf.iter_sections()),
            "relocations")

    symbols = elf.get_section_by_name('.dynsym')
    require(symbols is not None, 'missing dynamic symbols')

    def symbol(name, kind, flags):
        hits = symbols.get_symbol_by_name(name) or []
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

    def entry(name):
        pc, code = symbol(name, 'STT_FUNC', 5)
        base, kd = symbol(name + '.kd', 'STT_OBJECT', 4)
        require(len(kd) == 64 and base + struct.unpack_from('<q', kd, 16)[0] == pc, 'descriptor entry')
        require(0 < len(code) <= 1024*1024 and len(code) % 4 == 0, 'entry size')
        return pc, code, kd

    if mode == 'inventory':  # Data only. No ABI profile or instruction semantics is implied.
        rows = []
        for sym in symbols.iter_symbols():
            if sym.name.endswith('.kd'):
                name = sym.name[:-3]
                pc, code, kd = entry(name)
                rows.append(f'{name}\t{pc}\t{len(code)}\t{hashlib.sha256(code + kd).hexdigest()}')
        sys.stdout.writelines(row + '\n' for row in rows)
        sys.exit(0)

    name = sys.argv[2]
    pc, code, kd = entry(name)
    # Freeze one reviewed dispatch ABI; the signed entry offset varies with linking.
    profile = bytes.fromhex('00000000000000001000000000000000') + bytes(24) + bytes.fromhex(
        '00000000000000004000af00840000000800000000000000')
    if mode == 'v5-entry':
        # Data-only launch ABI: zero scratch/LDS, kernarg pointer, contiguous preload
        # from kernarg+0, group X only, full wave64. Keep the v6 proof gates separate.
        require(len(kd) == 64 and kd[:8] == bytes(8) and kd[12:16]+kd[24:44]+kd[60:] == bytes(28), 'v5 segments/reserved')
        kernargs, = struct.unpack_from('<I', kd, 8)
        acc, rsrc1, rsrc2, props, preload = struct.unpack_from('<IIIHH', kd, 44)
        require(props == 8 and 0 < preload <= 14 and kernargs >= 4*preload and
                rsrc2 == 128+2*(2+preload) and rsrc1 >> 10 == 0xaf0000 >> 10 and
                acc < 64 and 4*(acc+1) <= 8*((rsrc1 & 63)+1), 'v5 preload/dispatch profile')
        require(len(code) > 256 and pc % 256 == 0, 'v5 alternate entry')
    if mode in ('entry-bytes', 'v5-entry', 'copy-window', 'handoff-window', 'lane-window'):
        if mode not in ('entry-bytes', 'v5-entry'):
            start = int(sys.argv[4], 0)  # caller-reviewed instruction boundaries
            end = len(code) if mode == 'copy-window' else int(sys.argv[5], 0)
            require(0 <= start < end <= len(code) and start % 4 == end % 4 == 0, 'window bounds')
            words = struct.iter_unpack('<I', code[start:end])
            print(f'-- Entry + descriptor SHA256 {hashlib.sha256(code + kd).hexdigest()}; PC {pc+start:#x}')
            label = mode.split('-')[0] + 'Words'
            print(f'def {label} : List Nat := [' + ','.join(hex(w) for w, in words) + ']')
        else:
            print(pc, code.hex(), (kd[:16] + kd[24:]).hex())
        sys.exit(0)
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
        require(int.from_bytes(kd[:4], 'little') == scratch + 4096 <= 160*1024, 'Bytes16 LDS extent')
        print(pc, stride // 16)
        sys.exit(0)
    elif mode == 'tile-entry':
        # Full wave64, 2048B static LDS, s[0:1] kernarg, packed local x in v0.
        require(len(kd) == 64, 'descriptor size')
        acc, granules = kd[44], kd[48] & 63
        require(acc < 64, 'accumulator offset')
        vgprs = min(4*(acc+1), 8*(granules+1))
        print('def vgprs : Nat :=', vgprs)
        profile = (bytes.fromhex('00080000') + profile[4:44] + bytes([acc]) + profile[45:48]
                   + bytes([profile[48] | granules]) + profile[49:])
    elif mode == 'mfma':
        profile = profile[:44] + bytes([1]) + profile[45:]
    else:
        require(mode == 'transfer', 'profile')
    print('def entryPC : Nat :=', pc)
    require(len(kd) == 64 and kd[:16] + bytes(8) + kd[24:] == profile, 'kernel descriptor')
    require(len(code) <= 1024, 'entry size')
    words = struct.unpack(f'<{len(code)//4}I', code)
    print('def objectWords : List Nat := [' + ', '.join(map(hex, words)) + ']')
