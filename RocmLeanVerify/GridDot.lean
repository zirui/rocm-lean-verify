import RocmLeanVerify.Fused

/-! A dyadic exactness domain for floating dot products. A block may reduce
products in any tree order. The key is the *absolute* sum of coefficients,
not a small final value obtained by cancellation. -/
namespace RocmLeanVerify.GridDot
open Fused

/-- Finite E5M2 in its own least-subnormal units (2^-16). -/
def bf8 (word : BitVec 8) : Option Int := do
  let x := word.toNat; let e := x/4%32; let f := x%4
  guard (e < 31)
  let m := if e=0 then f else (4+f)*2^(e-1)
  return if x<128 then Int.ofNat m else -Int.ofNat m

def eighth (word : BitVec 8) : Option Int := do
  let v ← bf8 word; guard (v.natAbs%8192==0 && v.natAbs≤16*8192)
  return v/8192

theorem bf8_domain : ∀ raw : Fin 256, let w := BitVec.ofFin raw
    (eighth w).all (fun c => bf8 w == some (c*8192) && c.natAbs≤16) = true := by decide +kernel

theorem exact_grid (c : Int) (q : Nat) (small : c.natAbs < 2^24) :
    rounded (c*(2^(q+149):Nat)) = c*(2^q:Nat) := by
  let n := c.natAbs*2^(q+149)
  have absn : (c*(2^(q+149):Nat)).natAbs = n := by simp [n,Int.natAbs_mul]
  have log : n.log2 < 24+(q+149) := by
    by_cases nz : n=0
    · rw [nz]; change 0 < 24+(q+149); omega
    · apply (Nat.log2_lt nz).2; rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)
  let s := precisionShift (c*(2^(q+149):Nat))
  have hs : 149 ≤ s ∧ s ≤ q+149 := by dsimp only [s,precisionShift]; rw [absn]; constructor <;> omega
  have eq : n = (c.natAbs*2^(q+149-s))*2^s := by
    rw [Nat.mul_assoc,←Nat.pow_add,show q+149-s+s=q+149 by omega]
  have splitpow : 2^(q+149-s)*2^(s-149) = 2^q := by rw [←Nat.pow_add,show q+149-s+(s-149)=q by omega]
  have h : Rounding.nearest n (2^s)*2^(s-149) = c.natAbs*2^q := by
    have multiple (a : Nat) : Rounding.nearest (a*2^s) (2^s) = a := by
      simp [Rounding.nearest,Nat.two_pow_pos, Nat.ne_of_lt (Nat.two_pow_pos s)]
    rw [eq,multiple,Nat.mul_assoc,splitpow]
  unfold rounded; rw [absn]; change (if c*(2^(q+149):Nat) < 0 then -Int.ofNat (Rounding.nearest n (2^s)*2^(s-149)) else Int.ofNat (Rounding.nearest n (2^s)*2^(s-149))) = _
  rw [h]; have pos : (0:Int) < (2^(q+149):Nat) := Int.ofNat_lt.mpr (Nat.two_pow_pos _)
  by_cases neg : c < 0
  · rw [if_pos (Int.mul_neg_of_neg_of_pos neg pos)]
    change -((↑(c.natAbs*2^q)):Int) = _
    have mag := Int.natAbs_of_nonneg (show 0 ≤ -c by omega)
    rw [Int.natAbs_neg] at mag
    rw [Int.natCast_mul,←Int.neg_mul,mag,Int.neg_neg]
  · rw [if_neg (Int.not_lt.mpr (Int.mul_nonneg (by omega) (Int.le_of_lt pos)))]
    change (↑(c.natAbs*2^q):Int) = _; rw [Int.natCast_mul,Int.natAbs_of_nonneg (by omega)]

/-- Sequential accumulation of signed coefficients on grid 2^(q-149).
The same bound holds for any permutation since the premise counts magnitudes. -/
def accum (q : Nat) : List Int → Int
  | [] => 0
  | c::cs => rounded (c*(2^(q+149):Nat)+accum q cs*unit)

theorem sum_le (xs : List Int) : xs.sum.natAbs ≤ (xs.map Int.natAbs).sum := by
  induction xs with
  | nil => decide
  | cons x xs ih => simp only [List.sum_cons,List.map_cons]; exact Nat.le_trans (Int.natAbs_add_le x _) (Nat.add_le_add_left ih _)

theorem exact_sum (q : Nat) (cs : List Int) (bound : (cs.map Int.natAbs).sum < 2^24) :
    accum q cs = cs.sum*(2^q:Nat) := by
  induction cs with
  | nil => simp [accum]
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons] at bound ⊢
    have hc := sum_le (c::cs); simp only [List.map_cons,List.sum_cons] at hc
    rw [accum,ih (by omega)]
    have eq : c*(2^(q+149):Nat)+cs.sum*(2^q:Nat)*unit = (c+cs.sum)*(2^(q+149):Nat) := by
      rw [Int.add_mul,Int.mul_assoc, ← Int.natCast_mul,←Nat.pow_add]
    rw [eq]; exact exact_grid _ _ (by omega)

/-- Any parenthesization, with rounding on every internal sum (more rounding
points than a fused block). No inference from a small sum after cancellation. -/
inductive Tree where | leaf (c : Int) | join (a b : Tree)

def Tree.terms : Tree → List Int
  | .leaf c => [c] | .join a b => a.terms++b.terms

def Tree.eval (q : Nat) : Tree → Int
  | .leaf c => rounded (c*(2^(q+149):Nat))
  | .join a b => rounded ((a.eval q + b.eval q)*unit)

theorem tree_exact (t : Tree) (q : Nat) (h : (t.terms.map Int.natAbs).sum < 2^24) :
    t.eval q = t.terms.sum*(2^q:Nat) := by
  induction t with
  | leaf c => simpa [Tree.eval,Tree.terms] using exact_grid c q (by simpa [Tree.terms] using h)
  | join a b ha hb =>
    have append (l r : List Int) : (l++r).sum = l.sum+r.sum := by
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih,Int.add_assoc]
    simp only [Tree.terms,List.map_append,List.sum_append_nat] at h
    simp only [Tree.terms,append]
    rw [Tree.eval, ha (by omega), hb (by omega), ← Int.add_mul, Int.mul_assoc,
      ← Int.natCast_mul,←Nat.pow_add]
    exact exact_grid _ q (Nat.lt_of_le_of_lt (Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (sum_le _) (sum_le _))) h)

end RocmLeanVerify.GridDot
