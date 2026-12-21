import RocmLeanVerify.Descriptor
open RocmLeanVerify.Descriptor

-- Different SRD group: s_mul_i32 s10,s1,16; set s11; load with s[8:11].
private def inputs : Regs := fun r => if r = 1 then some 3 else none
private def setup := [0x920a9001, 0xbe8b00ff, 0x20000]
private def useSrd := [0xe05d1000, 0x18020008]
example : length inputs none (setup ++ useSrd) = some 48 := by decide +kernel
example : length inputs none ([0x920a9001,0xbe8b00ff,0] ++ useSrd) = none := by decide +kernel
example : length inputs none (setup ++ [0xe05d1000,0x18000008]) = none := by decide +kernel
example : length (fun _ => none) none (setup ++ useSrd) = none := by decide +kernel
-- Shift count 33 uses the low five bits; an inline zero soffset uses encoding 128.
example : length inputs none [0x8e0aa101,0xbe8b00ff,0x20000,0xe05d1000,0x80020008] = some 6 := by decide +kernel
example : length inputs none (setup ++ [0xe05d1000,0x81020008]) = none := by decide +kernel
example : firstMissing 48 16 32 = none ∧ firstMissing 48 16 33 = some 48 ∧
    firstMissing 48 80 1 = some 80 ∧ firstMissing 48 80 0 = none := by decide
