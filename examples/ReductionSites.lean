import MaskedMax
import ReductionWords

namespace ReductionSites

/-- Reviewed sites, not a straight-line trace: intervening reduction, exp and LDS
operations are summarized. Return none for unsupported wiring, not for an FP NaN. -/
def finiteFallback : List (List Nat) → Option Bool
  | [[iz,im,0xff800000],lit,m::args::select,subs,[save],[ld,xy],[f,move,back]] => do
    let mass := iz/2^17%256; let old := im/2^17%256; let peak := m%256
    guard (iz == 0x7e000280 + mass*2^17 && im == 0x7e0002ff + old*2^17 && old != mass)
    guard (m/256 == 0xd1d300 && args < 2^27 && args%512 == 256+old &&
      args/512%512 == 256+peak && args/2^18 ≥ 256 && peak != old && peak != mass)
    let (origin, fallback) ← match select, lit with
      | [], [] => some (peak,false)
      | [cmp,0xbf800001,mux], [scalar,0xff800000] => do
        let s := scalar/65536%128; let d := mux/2^17%256
        guard (s < 102 && scalar == 0xbe8000ff + s*65536 && cmp == 0x7c9a0000 + peak*512 + s &&
          mux == d*2^17 + peak*512 + 128 && d != peak && d != old && d != mass)
        pure (d,true)
      | _,_ => none
    -- Every selected score shift and the old-maximum rescale use that origin.
    let last ← subs.getLast?
    guard (subs.length ≥ 2 && subs.all (fun w => w/2^25 == 2 && w%512 ≥ 256 && w/512%256 == origin) &&
      subs.dropLast.all (fun w => w%512 != 256+old) && last%512 == 256+old && save == 0x7e000300 + old*2^17 + peak)
    let sum := f/2^17%256; let scale := ld%256
    guard (ld/256 == 0xd28800 && xy < 2^18 && xy%512 ≥ 256 && xy/512 ≥ 256 &&
      f == 0x76000100 + sum*2^17 + scale*512 + mass && move == 0x7e000300 + mass*2^17 + sum &&
      back/65536 == 0xbf85 && back%65536 ≥ 32768)
    return fallback
  | _ => none

/-- Count-compressed {0,-inf} tile. On this domain the reduced tile exponential
sum is its finite count; exp(oldMax-origin) is 0 or 1 for a finite origin. -/
def advance (fallback : Bool) (st : Bool × Nat) (hits : Nat) : Option (Bool × Nat) := do
  let peak := st.1 || hits != 0
  guard (peak || fallback) -- otherwise the old-max subtraction is -inf - (-inf)
  return (peak, (if st.1 then st.2 else 0) + hits)

-- The count compression agrees with the independent, slot-by-slot reference,
-- not just on the two recorded inputs. An all-empty row has mass zero, not a probability.
theorem step_spec (g : Bool) (mass : Nat) (tile : List Bool) :
    (advance g (mass != 0,mass) (tile.map Bool.toNat).sum).map Prod.snd =
      MaskedMax.massStep g mass tile := by
  have present : ((tile.map Bool.toNat).sum != 0) = tile.contains true := by
    induction tile with
    | nil => rfl
    | cons b t ih => cases b <;> simp_all [Bool.toNat]
  cases g with
  | true => rw [MaskedMax.safeMass]; cases mass <;> simp [advance,guard]
  | false =>
    cases h : (mass != 0 || tile.contains true) with
    | false => simp only [advance,present,h,Bool.or_false,MaskedMax.massStep,Bool.false_or]; rfl
    | true =>
      have eq : MaskedMax.massStep false mass tile = MaskedMax.massStep true mass tile := by
        simp only [MaskedMax.massStep,Bool.true_or,Bool.false_or,h]
      rw [eq,MaskedMax.safeMass]; simp only [advance,present,h,Bool.or_false]; cases mass <;> simp [guard]

def runTiles (sites : List (List Nat)) (tiles : List Nat) :=
  (finiteFallback sites).map fun g => tiles.foldlM (advance g) (false,0)

theorem first_last : [ce_local,soft_local].all (fun s =>
    runTiles s [1,0] == some (some (true,1)) && runTiles s [0,1] == some none) ∧
    [ce_control,soft_control].all (fun s => runTiles s [1,0] == some (some (true,1)) &&
      runTiles s [0,1] == some (some (true,1)) && runTiles s [0,0] == some (some (false,0))) := by decide +kernel

-- Invalid selection, or publishing the temporary origin as next peak, invalidates the certificate.
example : finiteFallback (soft_control.set 1 []) = none ∧
    finiteFallback (ce_control.set 4 [0x7e620301]) = none ∧
    finiteFallback (ce_control.set 3 ((ce_control[3]!).set 0 0x04040106)) = none := by decide +kernel

#print axioms step_spec
#print axioms first_last
end ReductionSites
