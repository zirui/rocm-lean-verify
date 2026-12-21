import RocmLeanVerify.Descriptor
open RocmLeanVerify.Descriptor
-- ELF SHA256 e62aa4e2283b677ff0a6dfe0c9e3bf9e81b2a884598c96374c70ef1221836f81, load PC 0x5f70.
-- Byte offsets of selected words, relative to entry: 0x290,0x2a4,0x2b0,0x2b4,0x2b8,0x2bc,0x2c0,0x370,0x374.
-- Live-ins (M, pid_m, K); no user-supplied descriptor length.
def inputs : Regs := fun r => match r with
  | 48 => some 524288 | 22 => some 0 | 50 => some 8192 | _ => none
def requiredBytes : Nat := min 256 524288 * 8192
def result := check inputs [0x81941630,0x96033214,0x92023214,0xbf068003,0x8502c102,0xbe8300ff,0x20000,0xe05d1000,0x19000008] 0 requiredBytes
theorem site_result : result = some (4294967295, none) := by decide +kernel
