import AdamMath
import AdamInput
import RocmLeanVerify.Seeds

/-! A forward certificate for the pinned AdamW launch. Check every reciprocal
seed for clipping; bound the two later divisions and sqrt for *all* allowed
seeds. Independent reference uses a squared integer bracket, never host libm. -/
namespace AdamAccuracy
open RocmLeanVerify Fused DivideBound Seeds Packed

structure Input where
  p : Int
  g : Int
  m : Int
  v : Int
  deriving DecidableEq, Inhabited

def input (i : Fin 13) : Input :=
  let val := fun k : Nat => ((i.val+k)*(unit/8) : Nat)
  ⟨val 2,val 3,val 1,val 4⟩

def g0 (a : Input) := a.g/2
def m1 (a : Input) := mix (unit/2 : Nat) a.m (g0 a)
def v1 (a : Input) := mix (3*unit/4 : Nat) a.v (rounded (g0 a*g0 a))
def decay (a : Input) := rounded (-((unit/32:Nat):Int)*a.p+a.p*unit)
def numerator (a : Input) := rounded (((unit/8:Nat):Int)*m1 a)

-- A small power-of-two denominator has an exact quotient here, independently
-- of which admissible hardware reciprocal approximation seeds the refinement.
theorem clip_all : ∀ i : Fin 13, (reciprocals (2*unit)).all (fun s =>
    fixed (input i).g (2*unit) s == g0 (input i)) = true := by decide +kernel

-- sqrt seed is within tol of the root. Account for the possible adjacent-f32
-- correction, residual of divide-by-one, and rounding of the epsilon addition.
def rootIndex (a : Input) := rootFloor ((v1 a).toNat*unit/(grid*grid))
abbrev pad : Nat := 2^132

def dLo (a : Input) : Int := ((rootIndex a-8)*grid : Nat) - (3*pad:Int) + (unit/8:Nat)
def dHi (a : Input) : Int := ((rootIndex a+9)*grid : Nat) + (3*pad:Int) + (unit/8:Nat)

-- An integer bound Q on the last quotient corresponds to residual Q*d. Do
-- not assume IEEE division at the DIV_FIXUP instruction.
def qLo (a : Input) := (numerator a*unit-(2^281:Int))/dHi a
def qHi (a : Input) := (numerator a*unit+(2^281:Int))/dLo a

def low (a : Input) := decay a-qHi a-pad
def high (a : Input) := decay a-qLo a+pad

-- Exact reference in units U^-1: 31p/32 - U*(2m+g)/(4*(2s+U)),
-- s = sqrt(12*U*v + g²). The interval between adjacent INTEGER roots costs
-- at most one 2^-149 quantum in s. Compare endpoints by cross multiplication.
abbrev tolerance : Int := 2^134 -- 2^-15 absolute in real units
def refOK (a : Input) : Bool :=
  let v := (12*(unit:Int)*a.v+a.g*a.g).toNat
  let r := rootFloor v
  let h0 : Int := 2*r+(unit:Int); let h1 := h0+2
  let adjust := 8*(unit:Int)*(2*a.m+a.g)
  -- lower machine endpoint ≥ exact upper endpoint minus tolerance, and conversely.
  decide (r*r ≤ v ∧ v < (r+1)*(r+1) ∧ 0 ≤ 2*a.m+a.g ∧
          31*a.p*h1-adjust ≤ 32*(low a+tolerance)*h1 ∧ 32*(high a-tolerance)*h0 ≤ 31*a.p*h0-adjust)

set_option exponentiation.threshold 512 in
theorem domain : ∀ i : Fin 13, let a := input i; let k := rootIndex a
    (k*grid)^2 ≤ (v1 a).toNat*unit ∧ (v1 a).toNat*unit < ((k+1)*grid)^2 ∧
    unit/2 ≤ (k-8)*grid ∧ (k+9)*grid ≤ 2*unit ∧
    (unit:Int) ≤ 4*dLo a ∧ dHi a ≤ 4*(unit:Int) ∧
    0 ≤ numerator a ∧ (numerator a).natAbs ≤ unit ∧ (decay a).natAbs ≤ 2*unit ∧
    0 ≤ qLo a ∧ qHi a ≤ 2*(unit:Int) ∧ refOK a = true := by decide +kernel

set_option exponentiation.threshold 512 in
private theorem round_unit (x : Int) (hx : x.natAbs ≤ 4*unit) : (rounded (x*unit)-x).natAbs ≤ pad := by
  have z : (x*(unit:Int)).natAbs < 2^301 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right unit hx) (by decide)
  have l : (x*(unit:Int)).natAbs.log2 < 301 := by
    by_cases h : (x*(unit:Int)).natAbs = 0
    · rw [h]; decide
    · exact (Nat.log2_lt h).2 z
  have s : spacing (x*unit) ≤ 2^277 := Nat.pow_le_pow_right (by decide : 0<2)
    (show precisionShift (x*unit) ≤ 277 by unfold precisionShift; omega)
  have h := Nat.le_trans (local_error (x*unit)) s
  rw [← Int.sub_mul,Int.natAbs_mul,Int.natAbs_natCast] at h
  apply Nat.le_of_mul_le_mul_right (b:=pad) _ (by decide : 0<unit)
  exact Nat.le_trans (by omega : (rounded (x*unit)-x).natAbs*unit ≤ 2^277) (by decide)

private theorem adjacent (a : Nat) (h : a ≤ 2*unit) : ulp a ≤ pad := by
  have l : a.log2 < 151 := by
    by_cases z : a=0
    · simp [z]
    · exact (Nat.log2_lt z).2 (Nat.lt_of_le_of_lt h (by decide))
  exact Nat.pow_le_pow_right (by decide : 0<2) (show a.log2-23 ≤ 132 by omega)

structure Admissible (d seed : Int) : Prop where
  size : seed.natAbs ≤ 5*unit
  accuracy : (d*seed-(unit:Int)*unit).natAbs ≤ 2^276

private theorem abs_interval {x y : Int} (e : (x-y).natAbs ≤ pad) :
    y-(pad:Int) ≤ x ∧ x ≤ y+pad := by constructor <;> omega

private theorem den_span {s b d : Int} {k seed : Nat}
    (kl : (k-8)*grid ≤ seed) (kh : seed ≤ (k+9)*grid) (se : (s-(seed:Int)).natAbs ≤ pad)
    (bd : (b-s).natAbs ≤ pad) (de : (d-(((unit/8:Nat):Int)+b)).natAbs ≤ pad) :
    (↑((k-8)*grid):Int)-3*pad+(unit/8:Nat) ≤ d ∧ d ≤ (↑((k+9)*grid):Int)+3*pad+(unit/8:Nat) := by
  have e1 := abs_interval se; have e2 := abs_interval bd; have e3 := abs_interval de
  have l := Int.ofNat_le.mpr kl; have h := Int.ofNat_le.mpr kh
  constructor <;> omega

set_option exponentiation.threshold 512 in
private theorem bias_round {s : Int} {seed : Nat} (hseed : seed ≤ 2*unit) (se : (s-(seed:Int)).natAbs ≤ pad)
    (ok : Admissible unit biasSeed) :
    let b := fixed s unit biasSeed
    (b-s).natAbs ≤ pad ∧ (rounded ((((unit/8:Nat):Int)+b)*unit)-(((unit/8:Nat):Int)+b)).natAbs ≤ pad := by
  have small : pad ≤ unit/16 := by decide
  have e1 := abs_interval se
  have hs : s.natAbs ≤ 4*unit := by omega
  let b := fixed s unit biasSeed
  have err := moderate s (unit:Int) biasSeed hs (by decide) (by decide) ok.size ok.accuracy
  change (b*unit-s*unit).natAbs ≤ _ at err
  rw [←Int.sub_mul,Int.natAbs_mul,Int.natAbs_natCast] at err
  have bd : (b-s).natAbs ≤ pad := Nat.le_of_mul_le_mul_right (Nat.le_trans err (by decide : 2^281 ≤ pad*unit)) (by decide : 0<unit)
  have e2 := abs_interval bd
  exact ⟨bd,round_unit _ (by omega)⟩

set_option exponentiation.threshold 512 in
private theorem quotient_span (n d seed l h : Int) (hn : 0 ≤ n) (hn' : n.natAbs ≤ unit)
    (hl : l ≤ d) (hh : d ≤ h) (lpos : (unit:Int) ≤ 4*l) (hlim : h ≤ 4*(unit:Int)) (ok : Admissible d seed) :
    let q := fixed n d seed
    (n*unit-2^281)/h ≤ q ∧ q ≤ (n*unit+2^281)/l := by
  let q := fixed n d seed
  have hu : (0:Int)<unit := by decide
  have pos : 0 < l := by omega
  have dsize : d.natAbs ≤ 4*unit := Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg (by omega)]; omega)
  have qe := moderate n d seed (Nat.le_trans hn' (by decide)) dsize (by omega) ok.size ok.accuracy
  change (q*d-n*unit).natAbs ≤ _ at qe
  have qpos : 0 ≤ q := by dsimp only [q,fixed]; rw [if_neg (Int.not_lt.mpr hn)]; exact Int.natCast_nonneg _
  change (n*unit-2^281)/h ≤ q ∧ q ≤ (n*unit+2^281)/l
  constructor
  · apply Int.ediv_le_of_le_mul (by omega : 0<h)
    have h' := Int.mul_le_mul_of_nonneg_left hh qpos; omega
  · apply (Int.le_ediv_iff_mul_le pos).2
    have h' := Int.mul_le_mul_of_nonneg_left hl qpos; omega

private theorem store_span (dec q l h : Int) (lim : dec.natAbs ≤ 2*unit)
    (lpos : 0 ≤ l) (hlim : h ≤ 2*(unit:Int)) (hl : l ≤ q) (hh : q ≤ h) :
    dec-h-pad ≤ rounded ((dec-q)*unit) ∧ rounded ((dec-q)*unit) ≤ dec-l+pad := by
  have err := abs_interval (round_unit (dec-q) (by omega)); constructor <;> omega

set_option exponentiation.threshold 512 in
-- The bounds below do not assume anything about the *output* error. Only
-- the seed precision, the data-independent shape, and the actual inputs enter.
theorem parameter_range (i : Fin 13) (rootSeed : Nat) (biasSeed updateSeed : Int)
    (sqrtBelow : (rootSeed-tol)^2 ≤ (v1 (input i)).toNat*unit)
    (sqrtAbove : (v1 (input i)).toNat*unit ≤ (rootSeed+tol)^2)
    (biasOK : Admissible unit biasSeed) :
    let a := input i; let s := rootAdjust (v1 a) rootSeed
    let b := fixed s unit biasSeed; let d := rounded ((((unit/8:Nat):Int)+b)*unit)
    let q := fixed (numerator a) d updateSeed; let y := rounded ((decay a-q)*unit)
    Admissible d updateSeed → low a ≤ y ∧ y ≤ high a := by
  let a := input i; let k := rootIndex a; let s := rootAdjust (v1 a) rootSeed
  let b := fixed s unit biasSeed; let d := rounded ((((unit/8:Nat):Int)+b)*unit)
  let q := fixed (numerator a) d updateSeed; let y := rounded ((decay a-q)*unit)
  change Admissible d updateSeed → low a ≤ y ∧ y ≤ high a
  intro upd
  obtain ⟨rootL,rootH,klo,khi,dlo,dhi,nn,nabs,pabs,ql,qh,_⟩ := domain i
  have sl : k*grid ≤ rootSeed+tol := Nat.mul_self_le_mul_self_iff.mp (by simpa [Nat.pow_two] using Nat.le_trans rootL sqrtAbove)
  have sh : rootSeed-tol < (k+1)*grid := Nat.mul_self_lt_mul_self_iff.mp (by simpa [Nat.pow_two] using Nat.lt_of_le_of_lt sqrtBelow rootH)
  change unit/2 ≤ (k-8)*grid at klo; change (k+9)*grid ≤ 2*unit at khi
  have kl : (k-8)*grid ≤ rootSeed := by rw [Nat.sub_mul]; change k*grid ≤ rootSeed+8*grid at sl; omega
  have kh : rootSeed ≤ (k+9)*grid := by rw [Nat.add_mul] at sh ⊢; unfold tol at sh; omega
  have sr := root_distance (v1 a) (rootSeed:Int) (rootSeed:Int)
  have a1 := adjacent rootSeed (by omega); have a2 := adjacent (rootSeed-1) (by omega)
  change (s-(rootSeed:Int)).natAbs ≤ ((rootSeed:Int)-(rootSeed:Int)).natAbs + _ at sr
  simp only [Int.sub_self,Int.natAbs_zero,Nat.zero_add,Int.natAbs_natCast] at sr
  have se : (s-(rootSeed:Int)).natAbs ≤ pad := Nat.le_trans sr (Nat.max_le.mpr ⟨a1,a2⟩)
  obtain ⟨bd,de⟩ := bias_round (Nat.le_trans kh khi) se biasOK
  have span : dLo a ≤ d ∧ d ≤ dHi a := den_span kl kh se bd de
  obtain ⟨ll,rr⟩ := quotient_span (numerator a) d updateSeed (dLo a) (dHi a) nn nabs span.1 span.2 dlo dhi upd
  exact store_span (decay a) q (qLo a) (qHi a) pabs ql qh ll rr

-- Finite nonexceptional path for these caller data, including both square
-- root scale alternatives. The VCC-selected normal arm needs no postscale.
theorem regular_inputs : ∀ i : Fin 13,
    let a := input i; let g := g0 a; let sq := rounded (g*g)
    (unit/4:Nat) ≤ a.g ∧ a.g ≤ 4*(unit:Int) ∧ (unit/4:Nat) ≤ v1 a ∧ v1 a ≤ 4*(unit:Int) ∧
    (unit/128:Nat) ≤ numerator a ∧ finite (g*g) ∧
    [(-((unit/2:Nat):Int)*g+g*unit), (((unit/2:Nat):Int)*a.m+rounded (-((unit/2:Nat):Int)*g+g*unit)*unit),
     (-((3*unit/4:Nat):Int)*sq+sq*unit), (((3*unit/4:Nat):Int)*a.v+rounded (-((3*unit/4:Nat):Int)*sq+sq*unit)*unit),
     -((unit/32:Nat):Int)*a.p+a.p*unit, ((unit/8:Nat):Int)*m1 a].all (fun x => decide (finite x)) = true := by decide +kernel

-- Per-element live-ins; neighbouring packed components may be different. Only
-- the specified element's three reciprocal seeds and one sqrt seed matter.
def laneRegs (rows : Fin 4 → Input) (r : Nat) : Int :=
  let a := rows ⟨r%4,Nat.mod_lt _ (by decide)⟩
  if 256≤r && r<260 then a.p else if 260≤r && r<264 then a.g
  else if 264≤r && r<268 then a.m else if 268≤r && r<272 then a.v else
    match r with
    | 16 => (unit/32:Nat) | 28 => (unit/2:Nat) | 18 => (3*unit/4:Nat) | 29 => (2*unit:Nat)
    | 26 | 30 => (unit/8:Nat) | 27 => (unit:Nat) | _ => 0

structure Choice where
  clip : Nat
  root : Nat
  bias : Int
  update : Int

private def oracle (c : Choice) (pc : Nat) (n d : Int) :=
  let s := if [0x1e10,0x1de4,0x2100,0x20bc].contains pc then (c.clip:Int)
    else if [0x1fc4,0x1f88,0x22a4,0x2268].contains pc then c.bias else c.update
  fixed n d s

def modeled (rows : Fin 4 → Input) (c : Choice) := eval (laneRegs rows) (fun _ => c.root) (oracle c)

set_option maxHeartbeats 3000000 in
private theorem expand (j : Fin 4) (rows : Fin 4 → Input) (c : Choice) :
    let a := rows j; let g := fixed a.g (2*unit) c.clip
    let m := mix (unit/2:Nat) a.m g; let v := mix (3*unit/4:Nat) a.v (rounded (g*g))
    let n := rounded (((unit/8:Nat):Int)*m); let b := fixed (rootAdjust v c.root) unit c.bias
    let d := rounded ((((unit/8:Nat):Int)+b)*unit)
    modeled rows c (AdamMath.param j) = rounded ((decay a-fixed n d c.update)*unit) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by
    have := j.isLt
    by_cases h0 : j.val=0; · exact Or.inl (Fin.ext h0)
    by_cases h1 : j.val=1; · exact Or.inr (Or.inl (Fin.ext h1))
    by_cases h2 : j.val=2; · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
    exact Or.inr (Or.inr (Or.inr (Fin.ext (by change j.val=3; omega))))
  rcases cases with rfl|rfl|rfl|rfl <;> rfl

theorem certified (i : Fin 13) (j : Fin 4) (rows : Fin 4 → Input) (row : rows j = input i) (c : Choice)
    (aligned : c.clip%grid=0) (cl : (c.clip-tol)*(2*unit) ≤ unit*unit)
    (ch : unit*unit ≤ (c.clip+tol)*(2*unit))
    (rl : (c.root-tol)^2 ≤ (v1 (input i)).toNat*unit)
    (rh : (v1 (input i)).toNat*unit ≤ (c.root+tol)^2) (hb : Admissible unit c.bias) :
    let a := input i; let b := fixed (rootAdjust (v1 a) c.root) unit c.bias
    Admissible (rounded ((((unit/8:Nat):Int)+b)*unit)) c.update →
    ∃ y, AdamMath.outputs.map (fun r => modeled rows c (r (256+j.val))) = some y ∧
      low a ≤ y ∧ y ≤ high a ∧ refOK a = true := by
  dsimp only; intro hf
  have g := beq_iff_eq.mp (List.all_eq_true.mp (clip_all i) c.clip (reciprocal_member (by decide) aligned cl ch))
  have eq := expand j rows c
  rw [row] at eq; dsimp only at eq; rw [g] at eq
  have r := parameter_range i c.root c.bias c.update rl rh hb hf
  refine ⟨_,?_,r.1,r.2,?_⟩
  · have h := congrArg (Option.map (modeled rows c)) (AdamMath.parameters j)
    simpa only [Option.map_map,Function.comp_def,Option.map_some,eq] using h
  · exact (domain i).2.2.2.2.2.2.2.2.2.2.2

-- The squared bounds enclose the *real* root, including irrational roots.
-- The target is monotone between the two rational endpoints (adjust ≥ 0).
theorem reference (i : Fin 13) (ly : low (input i) ≤ y) (hy : y ≤ high (input i)) :
    let a := input i; let v := (12*(unit:Int)*a.v+a.g*a.g).toNat
    ∃ r : Nat, r*r ≤ v ∧ v < (r+1)*(r+1) ∧ 0 ≤ 2*a.m+a.g ∧
      let h0 : Int := 2*r+(unit:Int); let h1 := h0+2; let adj := 8*(unit:Int)*(2*a.m+a.g)
      31*a.p*h1-adj ≤ 32*(y+tolerance)*h1 ∧ 32*(y-tolerance)*h0 ≤ 31*a.p*h0-adj := by
  let a := input i; let v := (12*(unit:Int)*a.v+a.g*a.g).toNat; let r := rootFloor v
  have h := (domain i).2.2.2.2.2.2.2.2.2.2.2
  change refOK a = true at h
  simp only [refOK,decide_eq_true_eq] at h
  refine ⟨r,h.1,h.2.1,h.2.2.1,?_,?_⟩
  · apply Int.le_trans h.2.2.2.1
    apply Int.mul_le_mul_of_nonneg_right _ (by have := Int.natCast_nonneg r; omega)
    exact Int.mul_le_mul_of_nonneg_left (Int.add_le_add_right ly _) (by decide)
  · apply Int.le_trans _ h.2.2.2.2
    apply Int.mul_le_mul_of_nonneg_right _ (by have := Int.natCast_nonneg r; omega)
    exact Int.mul_le_mul_of_nonneg_left (Int.sub_le_sub_right hy _) (by decide)

-- Resolve actual dword origins against the independent 13-value host pattern.
-- Disabled tail loads contribute their decoded zero, not an input tensor read.
private def source (s : Option WaveStore.Cell) (lane : Nat) : Option Int := do
  match ← s with
  | .number x => guard (x.atLane lane == 0); return 0
  | .input b off =>
    let a := input ⟨off.atLane lane/4%13,Nat.mod_lt _ (by decide)⟩
    match b with | 0 => return a.p | 1 => return a.m | 2 => return a.v | 3 => return a.g | _ => none
  | _ => none

def rowFrom (e : AdamInput.Effects) (lane : Nat) (j : Fin 4) : Option Input := do
  let atReg := fun r => source (e.values[r]?.join) lane
  return ⟨← atReg j.val,← atReg (4+j.val),← atReg (8+j.val),← atReg (12+j.val)⟩

private def tag (i : Nat) : Fin 13 := ⟨i%13,Nat.mod_lt _ (by decide)⟩

def classFlow (pid : Fin 2) (t : Fin 256) :=
  let w : Fin 4 := ⟨t.val/64,by omega⟩
  AdamInput.flow pid w (if t.val%64=0 then 0 else 1) (if t.val%64=0 then 0 else 63)

def writesThree (e : AdamInput.Effects) (lane ix j : Nat) : Bool :=
  let out := e.writes.map fun x => (x.1,x.2.1.atLane lane,x.2.2)
  [(0,4*ix,j),(1,4*ix,8+j),(2,4*ix,4+j)].all (out.contains ·)

set_option maxHeartbeats 5000000 in
theorem loaded_row (p : Fin 2) (t : Fin 256) (j : Fin 4) (valid : 1024*p.val+4*t.val+j.val < 1025) :
    ∃ e, classFlow p t = some e ∧ rowFrom e (t.val%64) j = some (input (tag (1024*p.val+4*t.val+j.val))) ∧
      writesThree e (t.val%64) (1024*p.val+4*t.val+j.val) j.val = true := by
  let first := if t.val%64=0 then 0 else 1
  let e := AdamInput.expected p (t.val/64) first
  have h : classFlow p t = some e := by
    have d := AdamInput.dispatch p ⟨t.val/64,by omega⟩ (decide (t.val%64 ≠ 0))
    by_cases z : t.val%64=0 <;> simpa [classFlow,e,first,z] using d
  refine ⟨e,h,?_⟩
  have props : ∀ p : Fin 2, ∀ t : Fin 256, ∀ j : Fin 4, 1024*p.val+4*t.val+j.val < 1025 →
      let ix := 1024*p.val+4*t.val+j.val; let l := t.val%64
      let exp := AdamInput.expected p (t.val/64) (if l=0 then 0 else 1)
      rowFrom exp l j = some (input (tag ix)) ∧
        writesThree exp l ix j = true := by decide +kernel
  exact props p t j valid

theorem exact_moments : ∀ i : Fin 13, let a := input i
    2*g0 a = a.g ∧ 2*m1 a = a.m+g0 a ∧ 4*(unit:Int)*v1 a = 3*(unit:Int)*a.v+g0 a*g0 a := by decide +kernel

private theorem moments_eval (j : Fin 4) (rows : Fin 4 → Input) (c : Choice) :
    let a := rows j; let g := fixed a.g (2*unit) c.clip
    modeled rows c (AdamMath.moment (.live 28) (.live (264+j.val)) (AdamMath.clip j)) = mix (unit/2:Nat) a.m g ∧
    modeled rows c (AdamMath.moment (.live 18) (.live (268+j.val)) (.mul (AdamMath.clip j) (AdamMath.clip j))) =
      mix (3*unit/4:Nat) a.v (rounded (g*g)) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by
    have := j.isLt
    by_cases h0 : j.val=0; · exact Or.inl (Fin.ext h0)
    by_cases h1 : j.val=1; · exact Or.inr (Or.inl (Fin.ext h1))
    by_cases h2 : j.val=2; · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
    exact Or.inr (Or.inr (Or.inr (Fin.ext (by change j.val=3; omega))))
  rcases cases with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

-- Per active element, from the v5 dispatch projection to all three addressed
-- dwords. The seed envelope is a machine premise, not measured register data.
theorem from_entry (p : Fin 2) (t : Fin 256) (j : Fin 4) (c : Choice) :
    let ix := 1024*p.val+4*t.val+j.val; let i := tag ix; let a := input i
    ix < 1025 → c.clip%grid=0 → (c.clip-tol)*(2*unit) ≤ unit*unit → unit*unit ≤ (c.clip+tol)*(2*unit) →
    (c.root-tol)^2 ≤ (v1 a).toNat*unit → (v1 a).toNat*unit ≤ (c.root+tol)^2 → Admissible unit c.bias →
    Admissible (rounded ((((unit/8:Nat):Int)+fixed (rootAdjust (v1 a) c.root) unit c.bias)*unit)) c.update →
    ∃ e y, classFlow p t = some e ∧ writesThree e (t.val%64) ix j = true ∧
      let rows := fun k => (rowFrom e (t.val%64) k).getD default; let val := modeled rows c
      AdamMath.outputs.map (fun r => val (r (256+j.val))) = some y ∧
      AdamMath.outputs.map (fun r => val (r (264+j.val))) = some (m1 a) ∧
      AdamMath.outputs.map (fun r => val (r (260+j.val))) = some (v1 a) ∧
      low a ≤ y ∧ y ≤ high a ∧ refOK a = true := by
  intro ix i a valid alg lo hi rl rh hb hd
  obtain ⟨e,flow,row,wr⟩ := loaded_row p t j valid
  let rows := fun k => (rowFrom e (t.val%64) k).getD default
  have selected : rows j = input i := by simp [rows,row,i,ix]
  obtain ⟨y,yp,yl,yh,ref⟩ := certified i j rows selected c alg lo hi rl rh hb hd
  refine ⟨e,y,flow,wr,yp,?_,?_,yl,yh,ref⟩
  all_goals
    have clipEq := beq_iff_eq.mp (List.all_eq_true.mp (clip_all i) c.clip (reciprocal_member (by decide) alg lo hi))
    have pair := moments_eval j rows c; dsimp only at pair; rw [selected,clipEq] at pair
  · have h := congrArg (Option.map (modeled rows c)) (AdamMath.words j).1
    simpa only [Option.map_map,Function.comp_def,Option.map_some,pair.1] using h
  · have h := congrArg (Option.map (modeled rows c)) (AdamMath.words j).2
    simpa only [Option.map_map,Function.comp_def,Option.map_some,pair.2] using h

end AdamAccuracy
