import RocmLeanVerify.Rounding

/-! Finite RN-even binary32 arithmetic in signed units of 2^-149. The exact
numerator of a product or FMA uses units of 2^-298. No intermediate product rounding. -/
namespace RocmLeanVerify.Fused

abbrev unit : Nat := 2^149

def precisionShift (z : Int) := max 149 (z.natAbs.log2-23)
def spacing (z : Int) : Nat := 2^(precisionShift z)

def rounded (z : Int) : Int :=
  let mag := Rounding.nearest z.natAbs (spacing z) * 2^(precisionShift z-149)
  if z < 0 then -Int.ofNat mag else Int.ofNat mag

-- An infinite-exponent grid only agrees with binary32 when the rounded
-- magnitude is finite. Check this before returning a machine value.
abbrev finite (z : Int) := (rounded z).natAbs ≤ (2^24-1)*2^253

theorem local_error (z : Int) : 2*(rounded z*(unit:Int)-z).natAbs ≤ spacing z := by
  have e := Rounding.half_ulp z.natAbs (spacing z) (Nat.two_pow_pos _)
  have h : 2^(precisionShift z-149)*unit = spacing z := by
    rw [show unit = 2^149 by rfl, ← Nat.pow_add]; congr 1; simp [precisionShift]; omega
  let q := Rounding.nearest z.natAbs (spacing z)
  have scaled : Int.ofNat (q*2^(precisionShift z-149)) * (unit:Int) = Int.ofNat (q*spacing z) := by
    change ↑(q*2^(precisionShift z-149)*unit) = (↑(q*spacing z):Int)
    rw [Nat.mul_assoc,h]
  change 2*((if z < 0 then -Int.ofNat (q*2^(precisionShift z-149)) else Int.ofNat (q*2^(precisionShift z-149)))*unit-z).natAbs ≤ _
  change 2*z.natAbs ≤ 2*(q*spacing z)+spacing z ∧ 2*(q*spacing z) ≤ 2*z.natAbs+spacing z at e
  by_cases neg : z < 0
  · rw [if_pos neg,Int.neg_mul,scaled]; change 2*(-(↑(q*spacing z):Int)-z).natAbs ≤ _
    by_cases h' : (0:Int) ≤ -(↑(q*spacing z):Int)-z <;> omega
  · rw [if_neg neg,scaled]; change 2*((↑(q*spacing z):Int)-z).natAbs ≤ _
    by_cases h' : (0:Int) ≤ (↑(q*spacing z):Int)-z <;> omega

/-- The two packed FMAs in Adam's moment update, given the already clipped
observation x. Reference numerator is beta*old + (unit-beta)*x. -/
def mix (b old x : Int) := rounded (b*old + rounded (-b*x+x*unit)*unit)

def mixBudget (b old x : Int) := spacing (-b*x+x*unit) + spacing (b*old + rounded (-b*x+x*unit)*unit)

theorem mix_error (b old x : Int) :
    2*(mix b old x*unit - (b*old + ((unit:Int)-b)*x)).natAbs ≤ mixBudget b old x := by
  let a := -b*x+x*unit
  let c := b*old+rounded a*unit
  have i := local_error a; have o := local_error c
  have eq : mix b old x*unit - (b*old + ((unit:Int)-b)*x) =
      (rounded c*unit-c)+(rounded a*unit-a) := by
    dsimp [c,a,mix]; rw [Int.sub_mul,Int.mul_comm (unit:Int) x,Int.neg_mul]; omega
  rw [eq]; change _ ≤ spacing a + spacing c
  have := Int.natAbs_add_le (rounded c*unit-c) (rounded a*unit-a); omega

theorem variance_error (b old g : Int) :
    let x := rounded (g*g)
    2*(mix b old x*unit*unit - (b*old*unit + ((unit:Int)-b)*(g*g))).natAbs ≤
      mixBudget b old x*unit + ((unit:Int)-b).natAbs*spacing (g*g) := by
  let x := rounded (g*g); let w := (unit:Int)-b
  let m := mix b old x*unit - (b*old+w*x); let q := x*unit-g*g
  have h : mix b old x*unit*unit - (b*old*unit + w*(g*g)) = m*unit+w*q := by
    dsimp only [m,q]
    conv => rhs; rw [Int.sub_mul,Int.add_mul,Int.mul_sub,Int.mul_assoc w x]
    omega
  change 2*(mix b old x*unit*unit - (b*old*unit+w*(g*g))).natAbs ≤ _; rw [h]
  have tri := Int.natAbs_add_le (m*unit) (w*q)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at tri
  have hm := Nat.mul_le_mul_right unit (mix_error b old x)
  have hq := Nat.mul_le_mul_left w.natAbs (local_error (g*g))
  change 2*m.natAbs*unit ≤ _ at hm
  change w.natAbs*(2*q.natAbs) ≤ _ at hq
  rw [Nat.mul_assoc] at hm
  rw [← Nat.mul_left_comm] at hq
  change _ ≤ mixBudget b old x*unit + w.natAbs*spacing (g*g); omega

set_option exponentiation.threshold 512 in
-- Sufficient local domain for each FMA/multiply: exact magnitude < 4.
-- In this domain spacing ≤ 2^-22 in real units and no binary32 overflow.
theorem modest (z : Int) (domain : z.natAbs < 2^300) : spacing z ≤ 2^276 ∧ finite z := by
  have h : z.natAbs.log2 < 300 := by
    by_cases nz : z.natAbs = 0
    · rw [nz]; decide
    · exact (Nat.log2_lt nz).2 domain
  have s : spacing z ≤ 2^276 := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show precisionShift z ≤ 276 by unfold precisionShift; omega)
  refine ⟨s,?_⟩
  have err := local_error z
  have tri := Int.natAbs_add_le (rounded z*(unit:Int)-z) z
  rw [Int.sub_add_cancel,Int.natAbs_mul,Int.natAbs_natCast] at tri
  have mb : (rounded z).natAbs*unit ≤ 2^301 := by omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans mb (show 2^301 ≤ ((2^24-1)*2^253)*unit by decide)) (by decide : 0 < unit)

/-- One FP32 Newton quotient correction in the normal, no-rescale regime:
residual FMA, then FMA with the refined reciprocal. -/
def correction (n d r q : Int) := rounded (rounded (n*unit-d*q)*r+q*unit)

def divide (n d seed : Int) :=
  let r := correction unit d seed seed
  let q := rounded (n*r)
  correction n d r (correction n d r q)

/-- A posteriori bound in numerator units: no comparison with the unknown exact
quotient and no hypothesis that the final division was correctly rounded. -/
def correctionBudget (n d r q : Int) :=
  let a := n*unit-d*q
  let b := rounded a*r+q*unit
  spacing b*d.natAbs*unit + spacing a*d.natAbs*r.natAbs + 2*a.natAbs*(d*r-(unit:Int)*unit).natAbs

theorem correction_error (n d r q : Int) :
    2*(correction n d r q*d - n*unit).natAbs*unit*unit ≤ correctionBudget n d r q := by
  let a := n*unit-d*q; let b := rounded a*r+q*unit
  let e := rounded b*unit-b; let f := rounded a*unit-a
  have ident : (correction n d r q*d - n*unit)*unit*unit =
      e*d*unit + f*d*r + a*(d*r-(unit:Int)*unit) := by
    dsimp only [correction,e,f,b,a]
    simp only [Int.sub_mul,Int.add_mul,Int.mul_sub,Int.mul_assoc]
    simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]; omega
  have tri := Int.natAbs_add_le (e*d*unit + f*d*r) (a*(d*r-(unit:Int)*unit))
  have tri' := Int.natAbs_add_le (e*d*unit) (f*d*r)
  rw [← ident] at tri
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at tri tri'
  have he := Nat.mul_le_mul_right unit (Nat.mul_le_mul_right d.natAbs (local_error b))
  have hf := Nat.mul_le_mul_right r.natAbs (Nat.mul_le_mul_right d.natAbs (local_error a))
  change 2*e.natAbs*d.natAbs*unit ≤ _ at he
  change 2*f.natAbs*d.natAbs*r.natAbs ≤ _ at hf
  change _ ≤ spacing b*d.natAbs*unit+spacing a*d.natAbs*r.natAbs+2*a.natAbs*(d*r-(unit:Int)*unit).natAbs
  simp only [Nat.mul_assoc] at *; omega

-- Adjacent positive normal binary32 values expressed in units U^-1.
def ulp (mag : Nat) := 2^(mag.log2-23)
def lower (seed : Int) := seed - (ulp (seed.natAbs-1) : Nat)
def upper (seed : Int) := seed + (ulp seed.natAbs : Nat)

def rootAdjust (x seed : Int) :=
  if rounded (x*unit-upper seed*seed) > 0 then upper seed
  else if rounded (x*unit-lower seed*seed) ≤ 0 then lower seed else seed

theorem root_distance (x seed root : Int) :
    (rootAdjust x seed-root).natAbs ≤ (seed-root).natAbs + max (ulp seed.natAbs) (ulp (seed.natAbs-1)) := by
  unfold rootAdjust; split
  · have eq : upper seed-root = (seed-root)+(ulp seed.natAbs : Int) := by unfold upper; omega
    rw [eq]; have h := Int.natAbs_add_le (seed-root) (ulp seed.natAbs : Int); rw [Int.natAbs_natCast] at h; omega
  · split
    · have eq : lower seed-root = (seed-root) + -(ulp (seed.natAbs-1) : Int) := by unfold lower; omega
      rw [eq]; have h := Int.natAbs_add_le (seed-root) (-(ulp (seed.natAbs-1) : Int))
      rw [Int.natAbs_neg,Int.natAbs_natCast] at h; omega
    · omega

end RocmLeanVerify.Fused
