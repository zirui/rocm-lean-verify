import RocmLeanVerify.Descriptor
open RocmLeanVerify.Descriptor
-- ELF SHA256 dcaacefca404b6eb01732047873b53d1a2d5c2eee6c529217539824b29d23f4b; window PC 0xb97c.
-- Selected instruction PCs: 0xb97c,0xb980,0xb98c,0xb9b4,0xb9d0.
def inputs : Regs := fun r => match r with | 9 => some 16384 | 2 => some 1 | _ => none
def requiredBytes : Nat := 256
def result := check inputs [0x8e048709,0x8e028802,0x818e0204,0xbe8f00ff,0x20000,0xe05d1000,0x80030003] 2064384 requiredBytes
theorem site_result : result = some (2096896, none) := by decide +kernel
