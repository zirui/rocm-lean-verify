import ConvertWords
import RocmLeanVerify.Rounding

open RocmLeanVerify.Rounding
namespace GemmRounding

theorem forms : convertSites = 512 ∧ rsrc1/4096%256 = 0xf0 ∧
    convertWords.all (fun w => w &&& 0xfe01ff00 == 0x7e001500) = true := by decide +kernel

theorem result (member : word ∈ convertWords) (v : Nat → BitVec 32)
    (hn : magnitude (v (word%256)) = some n) (domain : n ≤ 2047*2^154) :
    ∃ b, cvt rsrc1 word v = some b ∧ ∃ stored, halfMagnitude b = some stored ∧
      2*n ≤ 2*stored+2^(shift n) ∧ 2*stored ≤ 2*n+2^(shift n) :=
  cvt_bound forms.2.1 (beq_iff_eq.mp (List.all_eq_true.mp forms.2.2 word member)) hn domain

theorem boundary : ([0x3f801000,0x3f803000,0xbf801000,0x33000000,0x33c00000,0xb3000000,
    0x477fe000,0x477ff000] : List (BitVec 32)).map encode =
    [some 0x3c00,some 0x3c02,some 0xbc00,some 0,some 2,some 0x8000,some 0x7bff,some 0x7c00] := by decide +kernel

end GemmRounding
