import Std

namespace MaskedMax

/-- `none` is no finite contribution, not a numerical subtraction origin.
This reference covers finite integer scores, masked slots and minus infinity. -/
def join : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

def row (xs : List (Option Int)) := xs.foldr join none

private theorem assoc (a b c : Option Int) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp [join, Int.max_assoc]

private theorem append (xs ys : List (Option Int)) : row (xs ++ ys) = join (row xs) (row ys) := by
  induction xs with
  | nil => change row ys = join none (row ys); cases row ys <;> rfl
  | cons a xs ih => change join a (row (xs ++ ys)) = join (join a (row xs)) (row ys)
                    rw [ih, assoc]

/-- Partition boundaries do not affect the carried maximum, even for an all-empty row. -/
theorem partition (tiles : List (List (Option Int))) (carry : Option Int) :
    (tiles.map row).foldl join carry = join carry (row tiles.flatten) := by
  induction tiles generalizing carry with
  | nil => cases carry <;> rfl
  | cons t ts ih => simp only [List.map_cons, List.foldl_cons, List.flatten_cons, append, ih, assoc]

private theorem emptyTile (n : Nat) : row (List.replicate n none) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, row, join] using ih

theorem first_last (s : Int) (n : Nat) :
    row ([some s] ++ List.replicate n none) = some s ∧
    row (List.replicate n none ++ [some s]) = some s := by
  rw [append, append, emptyTile]; exact ⟨rfl,rfl⟩

-- Saving a temporary zero as the empty tile's maximum loses a later negative score.
example : join (some 0) (row [some (-128)]) ≠ row [none, some (-128)] := by decide

-- Exact CE/softmax probe domain: each score is zero (true) or -inf (false).
-- The only finite exponentials needed are exp(0)=1 and exp(-inf)=0.
private def expShift (finite originFinite : Bool) : Option Nat :=
  if originFinite then some finite.toNat else none

/-- Online denominator for this two-score domain. `none` is undefined, distinct
from a carried zero mass. A temporary finite origin need not change the maximum. -/
def massStep (guardEmpty : Bool) (mass : Nat) (tile : List Bool) : Option Nat := do
  let origin := guardEmpty || mass != 0 || tile.contains true
  let rescale ← expShift (mass != 0) origin
  let weights ← tile.mapM (expShift · origin)
  return mass*rescale + weights.sum

theorem safeMass (mass : Nat) (tile : List Bool) :
    massStep true mass tile = some (mass + (tile.map Bool.toNat).sum) := by
  have weights : tile.mapM (fun b => some b.toNat) = some (tile.map Bool.toNat) := by
    induction tile <;> simp_all
  cases mass <;> simp [massStep, expShift, weights]

-- Same two positions as the device controls, reduced to one element per tile.
example : [[false],[true]].foldlM (massStep false) 0 = none ∧
    [[true],[false]].foldlM (massStep false) 0 = some 1 ∧
    [[false],[true]].foldlM (massStep true) 0 = some 1 ∧
    [[false],[false]].foldlM (massStep true) 0 = some 0 := by decide

#print axioms safeMass
#print axioms partition
#print axioms first_last
end MaskedMax
