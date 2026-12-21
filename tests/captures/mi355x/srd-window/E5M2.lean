import RocmLeanVerify.Descriptor
open RocmLeanVerify.Descriptor
-- ELF SHA256 5ed217632e7a8256d0acf415cd902fa59382e274098ebb880868e01b2eb25f80; window PC 0x1f0a0.
-- Selected instruction PCs: 0x1f0a0,0x1f0ac,0x1f0b0,0x1f164.
def inputs : Regs := fun r => match r with | 48 => some 524288 | 22 => some 0 | 50 => some 8192 | _ => none
def requiredBytes : Nat := 2097152
def result := check inputs [0x81951630,0x92023215,0xbe8300ff,0x20000,0xe05d1000,0x18000008] 0 requiredBytes
theorem site_result : result = some (0, some 0) := by decide +kernel
