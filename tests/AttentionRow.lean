import StridedView
import ReductionSites

namespace AttentionRow
open ReductionSites StridedView

-- One channel of split attention: unmasked Q·K = 0, other logits = -inf.
-- Tiles cover [0,16384) and [16384,16385); only their edge candidates can be
-- unmasked. V has stride two. The supplied memory can distinguish every key.
private def edge (sites : List (List Nat)) (first last : Bool) (mem : Nat → Int) (stride := 2) : Option Int := do
  let g ← finiteFallback sites
  let a ← advance g (false,0) first.toNat
  let b ← advance g a last.toNat
  guard (b.2 == 1) -- singleton domain; no distribution for an empty row or rounded integer average
  let read := fun (active : Bool) (i : Fin 16385) => do
    if !active then return (0 : Int)
    return mem (← fp32Address 4096 (4*(2*16384+1)) stride i)
  let x ← read first 0; let y ← read last 16384
  return (x+y) / (b.2 : Int)

private theorem layout (mem : Nat → Int) (s : List (List Nat)) (h : finiteFallback s = some true) :
    edge s true false mem = some (mem 4096) ∧ edge s false true mem = some (mem 135168) ∧
    edge s false false mem = none := by
  have fst : fp32Address 4096 (4*(2*16384+1)) 2 (0 : Fin 16385) = some 4096 := by decide
  have lst : fp32Address 4096 (4*(2*16384+1)) 2 (16384 : Fin 16385) = some 135168 := by decide
  simp [edge,h,advance,guard,Bool.toNat,fst,lst]

-- Arbitrary V payloads, not just the all-ones numerical oracle. Singleton
-- normalization is exact; no claim about integer division for multi-key attention.
theorem output (mem : Nat → Int) : edge soft_control true false mem = some (mem 4096) ∧
    edge soft_control false true mem = some (mem 135168) ∧ edge soft_control false false mem = none :=
  layout mem _ (by decide +kernel)

example : edge soft_local false true (fun _ => 1) = none ∧
    edge soft_control false true (fun a => if a == 135168 then 1 else 0) 1 = some 0 ∧
    edge soft_control true true (fun _ => 1) = none := by decide +kernel

#print axioms output
end AttentionRow
