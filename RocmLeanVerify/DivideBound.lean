import RocmLeanVerify.Fused

/-! Absolute forward bounds for the checked no-rescale divide macro. All
limits are integer ceilings; none depend on observing a hardware quotient. -/
namespace RocmLeanVerify.DivideBound
open Fused

private def space (a : Nat) := 2^(max 149 (a.log2-23))
private theorem space_bound (h : z.natAbs ≤ a) : spacing z ≤ space a := by
  apply Nat.pow_le_pow_right (by decide)
  have mono : z.natAbs.log2 ≤ a.log2 := by
    by_cases nz : z.natAbs = 0
    · simp [nz]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt nz).2 (Nat.lt_of_le_of_lt h Nat.lt_log2_self))
  dsimp [precisionShift]; omega

private def mag (a : Nat) := (a+space a)/unit
private theorem mag_bound (h : z.natAbs ≤ a) : (rounded z).natAbs ≤ mag a := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<unit)).2
  have err := local_error z; have sp := space_bound h
  have t := Int.natAbs_add_le (rounded z*unit-z) z
  rw [Int.sub_add_cancel,Int.natAbs_mul,Int.natAbs_natCast] at t; omega

-- E is a numerator residual |q*d - n*U|, not a quotient error. delta is
-- the reciprocal residual |d*r-U²|. The two output bounds are |q'| and E'.
def step (d r delta q e : Nat) : Nat × Nat :=
  let b := mag e*r+q*unit
  (mag b,(space b*d*unit + space e*d*r + 2*e*delta)/(2*unit*unit))

private theorem next (n d r q : Int) (hd : d.natAbs ≤ D) (hr : r.natAbs ≤ R)
    (hδ : (d*r-(unit:Int)*unit).natAbs ≤ delta) (hq : q.natAbs ≤ Q)
    (he : (n*unit-d*q).natAbs ≤ E) :
    let q' := correction n d r q; let b := step D R delta Q E
    q'.natAbs ≤ b.1 ∧ (q'*d-n*unit).natAbs ≤ b.2 := by
  let a := n*unit-d*q; let z := rounded a*r+q*unit
  have az := mag_bound he
  have hz : z.natAbs ≤ mag E*R+Q*unit := by
    have h := Int.natAbs_add_le (rounded a*r) (q*unit)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
    exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul az hr) (Nat.mul_le_mul_right unit hq))
  refine ⟨mag_bound hz, (Nat.le_div_iff_mul_le (by decide : 0<2*unit*unit)).2 ?_⟩
  have err := correction_error n d r q
  have hb := Nat.mul_le_mul_right unit (Nat.mul_le_mul (space_bound hz) hd)
  have ha := Nat.mul_le_mul (Nat.mul_le_mul (space_bound he) hd) hr
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 2 he) hδ
  have total := Nat.add_le_add (Nat.add_le_add hb ha) ht
  apply Nat.le_trans _ total
  simpa only [correctionBudget, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using err

-- Conservative envelope for any seed satisfying the documented reciprocal
-- precision. Domains can tighten all four limits without changing the lemma.
private def initialE (N D r er : Nat) := (space (N*r)*D + 2*N*er)/(2*unit)

def envelope (N D R delta : Nat) :=
  let lim := step D R delta R delta
  let mid := step D lim.1 lim.2 (mag (N*lim.1)) (initialE N D lim.1 lim.2)
  (step D lim.1 lim.2 mid.1 mid.2).2

private theorem initial (n d r : Int) (hn : n.natAbs ≤ N) (hd : d.natAbs ≤ D) (hr : r.natAbs ≤ R)
    (er : (d*r-(unit:Int)*unit).natAbs ≤ E) :
    let q := rounded (n*r)
    q.natAbs ≤ mag (N*R) ∧ (q*d-n*unit).natAbs ≤ initialE N D R E := by
  let q := rounded (n*r)
  have prod := Nat.mul_le_mul hn hr
  rw [← Int.natAbs_mul] at prod
  refine ⟨mag_bound prod,?_⟩
  have eq : (q*d-n*unit)*unit = (q*unit-n*r)*d+n*(d*r-(unit:Int)*unit) := by
    simp only [Int.mul_sub,Int.mul_comm,Int.mul_left_comm]; omega
  have err := local_error (n*r); have sp := space_bound prod
  have tri := Int.natAbs_add_le ((q*unit-n*r)*d) (n*(d*r-(unit:Int)*unit))
  rw [← eq] at tri; simp only [Int.natAbs_mul,Int.natAbs_natCast] at tri
  have hmul := Nat.mul_le_mul (Nat.le_trans err sp) hd
  have hrmul := Nat.mul_le_mul hn er
  apply (Nat.le_div_iff_mul_le (by decide : 0<2*unit)).2
  exact Nat.le_trans (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_add] using Nat.mul_le_mul_left 2 tri)
    (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.add_le_add hmul (Nat.mul_le_mul_left 2 hrmul))

private theorem rev (x y : Int) : (x-y).natAbs = (y-x).natAbs := by rw [← Int.natAbs_neg,Int.neg_sub]

theorem residual (n d seed : Int) (hn : n.natAbs ≤ N) (hd : d.natAbs ≤ D) (hs : seed.natAbs ≤ R)
    (hseed : (d*seed-(unit:Int)*unit).natAbs ≤ delta) :
    (divide n d seed*d-n*unit).natAbs ≤ envelope N D R delta := by
  let r := correction unit d seed seed; let q := rounded (n*r)
  have hr := next (unit:Int) d seed seed hd hs hseed hs (by rw [rev]; exact hseed)
  have er : (d*r-(unit:Int)*unit).natAbs ≤ (step D R delta R delta).2 := by rw [Int.mul_comm d r]; exact hr.2
  have hq := initial n d r hn hd hr.1 er
  have reverse (v : Int) : (n*unit-d*v).natAbs = (v*d-n*unit).natAbs := by rw [rev,Int.mul_comm d v]
  have one := next n d r q hd hr.1 er hq.1 (by rw [reverse]; exact hq.2)
  exact (next n d r (correction n d r q) hd hr.1 er one.1 (by rw [reverse]; exact one.2)).2

/-- Normal DIV_FIXUP uses the magnitude of the refinement and the quotient
sign from its inputs. Correcting the sign cannot increase the residual. -/
def fixed (n d seed : Int) :=
  let mag := Int.ofNat (divide n d seed).natAbs
  if n < 0 then -mag else mag -- positive denominator domain

private theorem sign_error (n d q : Int) (hd : 0 < d) :
    ((if n < 0 then -Int.ofNat q.natAbs else Int.ofNat q.natAbs)*d-n*unit).natAbs ≤
      (q*d-n*unit).natAbs := by
  have hn (x : Int) : (x < 0 → x*unit ≤ 0) ∧ (0 ≤ x → 0 ≤ x*unit) :=
    ⟨fun h => Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt h) (by decide),
     fun h => Int.mul_nonneg h (by decide)⟩
  have hq : (Int.ofNat q.natAbs) = (if q < 0 then -q else q) := by
    split
    · rw [← Int.natAbs_neg q]; exact Int.natAbs_of_nonneg (by omega)
    · exact Int.natAbs_of_nonneg (by omega)
  rw [hq]
  by_cases nn : n < 0 <;> by_cases qq : q < 0 <;> simp only [nn,qq,ite_true,ite_false,Int.neg_neg,Int.neg_mul]
  · exact Nat.le_refl _
  · have a := (hn n).1 nn; have b := Int.mul_nonneg (by omega : 0≤q) (Int.le_of_lt hd); omega
  · have a := (hn n).2 (by omega); have b := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt qq) (Int.le_of_lt hd); omega
  · exact Nat.le_refl _

-- 1/4 ≤ denominator ≤ 4, |numerator| ≤ 4; RCP seed error ≤ one
-- relative part in 2^22 (larger than one binary32 ULP in this range).
set_option exponentiation.threshold 512 in
theorem moderate (n d seed : Int) (hn : n.natAbs ≤ 4*unit) (hd : d.natAbs ≤ 4*unit)
    (pos : (unit:Int) ≤ 4*d) (hs : seed.natAbs ≤ 5*unit)
    (hδ : (d*seed-(unit:Int)*unit).natAbs ≤ 2^276) :
    (fixed n d seed*d-n*unit).natAbs ≤ 2^281 := by
  have orig := residual n d seed hn hd hs hδ
  have hu : (0:Int)<unit := by decide
  have good := sign_error n d (divide n d seed) (by omega)
  exact Nat.le_trans good (Nat.le_trans orig (by decide +kernel))

theorem fixed_residual (n d seed : Int) (positive : 0 < d) :
    (fixed n d seed*d-n*unit).natAbs ≤ envelope n.natAbs d.natAbs seed.natAbs (d*seed-(unit:Int)*unit).natAbs :=
  Nat.le_trans (sign_error n d _ positive) (residual n d seed (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))

/-- Compare the stored parameter with the exact rational endpoint
`p0 - n0*U/d0`. The numerator/denominator defects concern the upstream
moments and normalization, not the final parameter. Divide by 2*U*d0. -/
theorem update_error (decay p0 n d n0 d0 seed : Int) (positive : 0 < d) :
    let q := fixed n d seed; let z := (decay-q)*unit; let y := rounded z
    let err := envelope n.natAbs d.natAbs seed.natAbs (d*seed-(unit:Int)*unit).natAbs
    2*((y-p0)*d0+n0*unit).natAbs*unit ≤
      spacing z*d0.natAbs + 2*((decay-p0).natAbs*d0.natAbs + err + (n-n0).natAbs*unit + q.natAbs*(d-d0).natAbs)*unit := by
  let q := fixed n d seed; let z := (decay-q)*unit; let y := rounded z
  let a := (decay-p0)*d0; let b := q*d-n*unit; let c := (n-n0)*unit; let f := q*(d-d0)
  have eq : (y-p0)*d0+n0*unit = (y-(decay-q))*d0 + (a-b-c+f) := by
    dsimp only [a,b,c,f]; simp only [Int.sub_mul,Int.mul_sub]; omega
  have tri := Int.natAbs_add_le ((y-(decay-q))*d0) (a-b-c+f)
  rw [←eq,Int.natAbs_mul] at tri
  have t1 := Int.natAbs_sub_le a b; have t2 := Int.natAbs_sub_le (a-b) c
  have t3 := Int.natAbs_add_le (a-b-c) f
  have up : (a-b-c+f).natAbs ≤ (decay-p0).natAbs*d0.natAbs + envelope n.natAbs d.natAbs seed.natAbs (d*seed-(unit:Int)*unit).natAbs + (n-n0).natAbs*unit + q.natAbs*(d-d0).natAbs := by
    have h := fixed_residual n d seed positive
    change b.natAbs ≤ _ at h
    have ha : a.natAbs = _ := Int.natAbs_mul (decay-p0) d0
    have hc : c.natAbs = (n-n0).natAbs*unit := by simp [c,Int.natAbs_mul]
    have hf : f.natAbs = _ := Int.natAbs_mul q (d-d0); omega
  have last := local_error z
  change 2*(y*unit-(decay-q)*unit).natAbs ≤ spacing z at last
  rw [←Int.sub_mul,Int.natAbs_mul,Int.natAbs_natCast] at last
  have h := Nat.mul_le_mul_right d0.natAbs last
  let E := (decay-p0).natAbs*d0.natAbs + envelope n.natAbs d.natAbs seed.natAbs (d*seed-(unit:Int)*unit).natAbs + (n-n0).natAbs*unit + q.natAbs*(d-d0).natAbs
  change 2*((y-p0)*d0+n0*unit).natAbs*unit ≤ spacing z*d0.natAbs + 2*E*unit
  calc
    _ ≤ 2*((y-(decay-q)).natAbs*d0.natAbs + E)*unit :=
      Nat.mul_le_mul_right unit (Nat.mul_le_mul_left 2 (Nat.le_trans tri (Nat.add_le_add_left up _)))
    _ = (2*((y-(decay-q)).natAbs*unit))*d0.natAbs+2*E*unit := by rw [Nat.mul_add,Nat.add_mul]; ac_rfl
    _ ≤ _ := Nat.add_le_add_right h _

-- Bound the unrounded numerators separately so using a finite model does not
-- assume away an infinity in a dead Newton intermediate.
private def argBounds (n d r q : Nat) :=
  let a := n*unit+d*q
  (a,mag a*r+q*unit)

private theorem args (n d r q : Int) (hn : n.natAbs ≤ N) (hd : d.natAbs ≤ D)
    (hr : r.natAbs ≤ R) (hq : q.natAbs ≤ Q) :
    let a := n*unit-d*q; let b := rounded a*r+q*unit
    a.natAbs ≤ (argBounds N D R Q).1 ∧ b.natAbs ≤ (argBounds N D R Q).2 := by
  let a := n*unit-d*q
  have h := Int.natAbs_sub_le (n*unit) (d*q)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  have ha := Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_right unit hn) (Nat.mul_le_mul hd hq))
  have hb := Int.natAbs_add_le (rounded a*r) (q*unit)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hb
  exact ⟨ha,Nat.le_trans hb (Nat.add_le_add (Nat.mul_le_mul (mag_bound ha) hr) (Nat.mul_le_mul_right unit hq))⟩

def safeCorrection (n d r q : Int) :=
  let a := n*unit-d*q
  finite a ∧ finite (rounded a*r+q*unit)

private theorem safe (n d r q : Int) (hn : n.natAbs ≤ N) (hd : d.natAbs ≤ D)
    (hr : r.natAbs ≤ R) (hq : q.natAbs ≤ Q)
    (ha : mag (argBounds N D R Q).1 ≤ (2^24-1)*2^253)
    (hb : mag (argBounds N D R Q).2 ≤ (2^24-1)*2^253) :
    safeCorrection n d r q ∧ (correction n d r q).natAbs ≤ mag (argBounds N D R Q).2 := by
  obtain ⟨a,b⟩ := args n d r q hn hd hr hq
  exact ⟨⟨Nat.le_trans (mag_bound a) ha,Nat.le_trans (mag_bound b) hb⟩,mag_bound b⟩

set_option exponentiation.threshold 512 in
theorem finite_macro (n d s : Int) (hn : n.natAbs ≤ 4*unit) (hd : d.natAbs ≤ 4*unit) (hs : s.natAbs ≤ 5*unit) :
    let r := correction unit d s s; let q := rounded (n*r); let q1 := correction n d r q
    safeCorrection unit d s s ∧ finite (n*r) ∧ safeCorrection n d r q ∧ safeCorrection n d r q1 := by
  -- Keep only numeric limits (no seed-accuracy premise required).
  let r := correction unit d s s; let q := rounded (n*r)
  have stage := safe (unit:Int) d s s (N:=unit) (by decide) hd hs hs (by decide +kernel) (by decide +kernel)
  have pr := Nat.mul_le_mul hn stage.2; rw [←Int.natAbs_mul] at pr
  have hb := mag_bound pr
  have one := safe n d r q hn hd stage.2 hb (by decide +kernel) (by decide +kernel)
  exact ⟨stage.1,Nat.le_trans hb (by decide +kernel),one.1,
    (safe n d r (correction n d r q) hn hd stage.2 one.2 (by decide +kernel) (by decide +kernel)).1⟩

end RocmLeanVerify.DivideBound
