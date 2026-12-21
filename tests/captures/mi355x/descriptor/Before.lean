import RocmLeanVerify.Descriptor
open RocmLeanVerify.Descriptor
-- ELF SHA256 b3931e7edae5656a7678a7d96afe0143252bb76ae1047fcd478b18c674da642b, load PC 0x5f64.
-- Byte offsets of selected words, relative to entry: 0x2a0,0x2ac,0x2b0,0x2b4,0x364,0x368.
-- Live-ins (M, pid_m, K); no user-supplied descriptor length.
def inputs : Regs := fun r => match r with
  | 48 => some 524288 | 22 => some 0 | 50 => some 8192 | _ => none
def requiredBytes : Nat := min 256 524288 * 8192
def result := check inputs [0x81951630,0x92023215,0xbe8300ff,0x20000,0xe05d1000,0x18000008] 0 requiredBytes
theorem site_result : result = some (0, some 0) := by decide +kernel
