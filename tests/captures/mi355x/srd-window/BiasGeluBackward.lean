import RocmLeanVerify.Descriptor
open RocmLeanVerify.Descriptor
-- ELF SHA256 dcaacefca404b6eb01732047873b53d1a2d5c2eee6c529217539824b29d23f4b; window PC 0x17478.
-- Selected instruction PCs: 0x17478,0x17488,0x174b0,0x174c8.
def inputs : Regs := fun r => match r with | 9 => some 16384 | 2 => some 1 | _ => none
def requiredBytes : Nat := 128
def result := check inputs [0x81820209,0x8e168702,0xbe9700ff,0x20000,0xe05d1000,0x80050003] 2064384 requiredBytes
theorem site_result : result = some (2097024, none) := by decide +kernel
