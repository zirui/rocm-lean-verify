import ReductionWords

namespace PackedValues

-- Independent E2M1 value in half units (subnormal or biased normal); numeric ±0 coincide.
private def e2m1 (n : Nat) : Int :=
  let e := n/2%4; let m := n%2
  let a := if e == 0 then m else (2+m)*2^(e-1)
  if n < 8 then a else -(a : Int)

-- CDNA4 V_CVT_SCALEF32_PK_F32_FP4, OPSEL=0, one active lane with unit scale.
-- Return the destination pair's first VGPR and both exact numeric values in half units.
private def pair (regs : Nat → Option Nat) : List Nat → Option (Nat × Int × Int)
  | [w,arg] => do
    guard (w/256 == 0xd23f00 && w%256 < 255 && arg<2^18 && arg%512≥256 && arg/512≥256)
    let byte := (← regs (arg%512-256))%256
    guard ((← regs (arg/512-256)) == 0x3f800000)
    let lut : Array Int := #[0,1,2,3,4,6,8,12,0,-1,-2,-3,-4,-6,-8,-12]
    return (w%256, ← lut[byte%16]?, ← lut[byte/16]?)
  | _ => none

theorem values : ∀ b : Fin 256,
    pair (fun r => if r==5 then some b.val else if r==7 then some 0x3f800000 else none) (dequant.take 2) =
      some (8,e2m1 (b.val%16),e2m1 (b.val/16)) ∧
    pair (fun r => if r==6 then some b.val else if r==7 then some 0x3f800000 else none) (dequant.drop 2) =
      some (10,e2m1 (b.val%16),e2m1 (b.val/16)) := by decide +kernel

-- Separate sites in the columnwise entry, not an adjacent instruction trace.
theorem colwise_values : ∀ b : Fin 256,
    pair (fun r => if r==6 then some b.val else if r==9 then some 0x3f800000 else none) (colwise.take 2) =
      some (6,e2m1 (b.val%16),e2m1 (b.val/16)) ∧
    pair (fun r => if r==10 then some b.val else if r==9 then some 0x3f800000 else none) (colwise.drop 2) =
      some (6,e2m1 (b.val%16),e2m1 (b.val/16)) := by decide +kernel

#print axioms colwise_values
example : pair (fun _ => some 0) (dequant.take 2) = none := by decide
#print axioms values
end PackedValues
