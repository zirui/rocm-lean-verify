import RocmLeanVerify.DivideBound

/-! Enclose every allowed reciprocal/sqrt seed, not just one GPU observation.
Real results in [1/2,2] have ULP ≤ 2^-22. A binary32 approximation in this
neighbourhood is on the 2^-25 grid (or a coarser one). Units below are 2^-149. -/
namespace RocmLeanVerify.Seeds
open Fused
abbrev grid : Nat := 2^124
abbrev tol : Nat := 8*grid

theorem f32_grid (w : BitVec 32) (value : Rounding.magnitude w = some s)
    (normal : 125 ≤ w.toNat/2^23%256) : s%grid = 0 := by
  let e := w.toNat/2^23%256
  by_cases he : e < 255
  · have nz : e ≠ 0 := by change w.toNat/2^23%256 ≠ 0; omega
    simp [Rounding.magnitude,show w.toNat/2^23%256 = e from rfl,he,nz,guard] at value
    have eq : e-1 = (e-125)+124 := by omega
    change s % (2^124) = 0; rw [←value]; simp [eq,Nat.pow_add,←Nat.mul_assoc]
  · simp [Rounding.magnitude,show w.toNat/2^23%256 = e from rfl,he,guard] at value
    cases value

def band (k : Nat) := (List.range 18).map fun i => (k-8+i)*grid

private theorem cancel_lt {x y a : Nat} (h : x*a < y*a) : x < y :=
  Nat.lt_of_not_ge fun rev => Nat.not_lt.mpr (Nat.mul_le_mul_right a rev) h

private theorem contained (s k : Nat) (aligned : s%grid=0)
    (low : k*grid ≤ s+tol) (high : s-tol < (k+1)*grid) : s ∈ band k := by
  have eq := Nat.div_add_mod s grid
  have rep : s/grid*grid = s := by rw [Nat.mul_comm]; omega
  have lo : k ≤ s/grid+8 := by
    apply Nat.le_of_mul_le_mul_right (b:=s/grid+8) _ (by decide : 0<grid)
    simpa only [Nat.add_mul,rep,tol] using low
  have hi : s/grid < k+1+8 := by
    apply cancel_lt (a:=grid)
    rw [Nat.add_mul,rep]; change s < (k+1)*grid+tol; omega
  have count : s/grid-(k-8) < 18 := by omega
  apply List.mem_map.mpr; refine ⟨s/grid-(k-8),List.mem_range.mpr count,?_⟩
  have le : k-8 ≤ s/grid := Nat.sub_le_of_le_add (by omega)
  rw [Nat.add_comm (k-8),Nat.sub_add_cancel le]; exact rep

def reciprocals (d : Nat) := band (unit*unit/(grid*d))

theorem reciprocal_member (pos : 0 < d) (aligned : s%grid=0)
    (below : (s-tol)*d ≤ unit*unit) (above : unit*unit ≤ (s+tol)*d) : s ∈ reciprocals d := by
  let k := unit*unit/(grid*d)
  have h := Nat.div_add_mod (unit*unit) (grid*d)
  have r := Nat.mod_lt (unit*unit) (Nat.mul_pos (by decide : 0<grid) pos)
  have eq : grid*d*k = (k*grid)*d := by ac_rfl
  change grid*d*k+_ = _ at h; rw [eq] at h
  apply contained s k aligned
  · exact Nat.le_of_mul_le_mul_right (show k*grid*d ≤ (s+tol)*d by omega) pos
  · apply cancel_lt (a:=d)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]; omega

-- Candidate finder only: accept its integer square root solely after checking
-- both defining inequalities. Used on both the approximation and ideal sides.
def rootFloor (a : Nat) := (List.range (a.log2/2+1)).reverse.foldl (fun x i =>
  let y := x+2^i; if y*y ≤ a then y else x) 0

def roots (x : Nat) : Option (List Nat) :=
  let k := rootFloor (x*unit/(grid*grid))
  if (k*grid)^2 ≤ x*unit ∧ x*unit < ((k+1)*grid)^2 then some (band k) else none

theorem root_member (ok : roots x = some seeds) (aligned : s%grid=0)
    (below : (s-tol)^2 ≤ x*unit) (above : x*unit ≤ (s+tol)^2) : s ∈ seeds := by
  simp only [roots] at ok; split at ok
  · rename_i h
    cases ok
    apply contained s _ aligned
    · exact Nat.mul_self_le_mul_self_iff.mp (by simpa only [Nat.pow_two] using Nat.le_trans h.1 above)
    · exact Nat.mul_self_lt_mul_self_iff.mp (by simpa only [Nat.pow_two] using Nat.lt_of_le_of_lt below h.2)
  · cases ok

end RocmLeanVerify.Seeds
