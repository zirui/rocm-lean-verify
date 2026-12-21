import RocmLeanVerify.Fused
import RocmLeanVerify.PackedOp

/-! Project a straight-line gfx950 FP region to rounded expressions. Unmodelled
arithmetic produces a fresh opaque value at its PC and kills its destinations;
it cannot silently preserve a value used by a later packed instruction. -/
namespace RocmLeanVerify.Packed

inductive Term where
  | live (reg : Nat) | opaqueAt (pc : Nat)
  | quotientAt (pc : Nat) (numerator denominator : Term)
  | bits (word : Nat) | sqrtSeed (pc : Nat) (x : Term) | neighbor (up : Bool) (x : Term)
  | test (kind : Nat) (a b : Term) | choose (lo hi flag : Term) | rootAt (seedPC : Nat) (x : Term)
  | one | scale (a d n : Term) | scaleFlag (d n : Term) | recip (seedPC : Nat) (a : Term)
  | post (flag x y z : Term)
  | neg (a : Term) | mul (a b : Term) | add (a b : Term) | fma (a b c : Term)
  deriving DecidableEq, Repr
abbrev Regs := Nat → Term -- 256+VGPR, otherwise SGPR
private def set (r : Regs) (d : Nat) (x : Term) : Regs := fun i => if i==d then x else r i

/-- Caller supplies the finite values in units 2^-149. Quotient results include
an opaque refinement input: no IEEE division accuracy is postulated here. -/
def eval (live : Nat → Int) (opaqueAt : Nat → Int) (quotientAt : Nat → Int → Int → Int) : Term → Int
  | .live i => live i | .opaqueAt pc => opaqueAt pc
  | .quotientAt pc a b => quotientAt pc (eval live opaqueAt quotientAt a) (eval live opaqueAt quotientAt b)
  | .bits w => Int.ofNat ((Rounding.magnitude (.ofNat 32 w)).getD 0) * (if w/2^31==0 then 1 else -1)
  | .sqrtSeed pc _ => opaqueAt pc
  | .rootAt pc x => Fused.rootAdjust (eval live opaqueAt quotientAt x) (opaqueAt pc)
  | .neighbor up a => (if up then Fused.upper else Fused.lower) (eval live opaqueAt quotientAt a)
  | .test kind a b =>
    let x := eval live opaqueAt quotientAt a; let y := eval live opaqueAt quotientAt b
    if (match kind with | 1 => decide (x>y) | 2 => decide (x≥y) | 3 => decide (x<y) | _ => false) then 1 else 0
  | .choose a b flag => if eval live opaqueAt quotientAt flag == 0 then eval live opaqueAt quotientAt a else eval live opaqueAt quotientAt b
  | .one => Fused.unit
  | .scale a _ _ => eval live opaqueAt quotientAt a -- normal no-scale domain only
  | .scaleFlag .. => 0
  | .recip pc a => quotientAt pc Fused.unit (eval live opaqueAt quotientAt a)
  | .post _ a b c => Fused.rounded (eval live opaqueAt quotientAt a * eval live opaqueAt quotientAt b + eval live opaqueAt quotientAt c*Fused.unit)
  | .neg a => -(eval live opaqueAt quotientAt a)
  | .mul a b => Fused.rounded (eval live opaqueAt quotientAt a * eval live opaqueAt quotientAt b)
  | .add a b => Fused.rounded ((eval live opaqueAt quotientAt a + eval live opaqueAt quotientAt b)*Fused.unit)
  | .fma a b c => Fused.rounded (eval live opaqueAt quotientAt a * eval live opaqueAt quotientAt b + eval live opaqueAt quotientAt c*Fused.unit)

-- Exact register/data dependencies, including the scale flag and BOTH quotient
-- corrections. DIV_FIXUP alone cannot establish a divide macro.
private def corr (n d r q : Term) (post : Option Term) : Term :=
  let residual := Term.fma (.neg d) q n
  match post with | some f => .post f residual r q | none => .fma residual r q

private def division (seedPC : Nat) (n d : Term) : Term :=
  let den := Term.scale d d n; let num := Term.scale n d n
  let seed := Term.recip seedPC den
  let r := corr .one den seed seed none; let q := Term.mul num r
  corr num den r (corr num den r q none) (some (.scaleFlag d n))

private theorem corr_eval (live unknown quotient) (n d r q : Term) (p : Option Term) :
    let f := eval live unknown quotient
    f (corr n d r q p) = Fused.correction (f n) (f d) (f r) (f q) := by
  let f := eval live unknown quotient
  have h : -(f d)*f q + f n*Fused.unit = f n*Fused.unit-f d*f q := by rw [Int.neg_mul]; omega
  cases p <;> change Fused.rounded (Fused.rounded (-(f d)*f q+f n*Fused.unit)*f r+f q*Fused.unit) = _ <;> rw [h] <;> rfl

theorem division_eval (live unknown quotient) (pc : Nat) (n d : Term) :
    let f := eval live unknown quotient
    f (division pc n d) = Fused.divide (f n) (f d) (quotient pc Fused.unit (f d)) := by
  simp only [division,corr_eval,eval,Fused.divide]

private def rootShape (pc : Nat) (x : Term) :=
  let small := Term.test 1 (.bits 0x0f800000) x
  let scaled := Term.choose x (.mul (.bits 0x4f800000) x) small
  let seed := Term.sqrtSeed pc scaled
  let l := Term.neighbor false seed; let h := Term.neighbor true seed
  let err := fun v => Term.fma (.neg v) seed scaled
  let down := Term.choose seed l (.test 2 (.bits 0) (err l))
  let corrected := Term.choose down h (.test 3 (.bits 0) (err h))
  let back := Term.choose corrected (.mul (.bits 0x37800000) corrected) small
  Term.choose back scaled (.test 4 scaled (.bits 0x260))

private theorem flags (p q : Prop) [Decidable p] [Decidable q] (x y z : Int) :
    (if (if decide p then (1:Int) else 0) == 0 then
      (if (if decide q then (1:Int) else 0) == 0 then x else y) else z) =
      (if p then z else if q then y else x) := by
  by_cases hp : p <;> by_cases hq : q <;>
    simp only [decide_eq_true_eq,if_pos,hp,hq] <;> rfl

theorem root_eval (live unknown quotient) (pc : Nat) (x : Term)
    (normal : (2^53:Int) ≤ eval live unknown quotient x) :
    eval live unknown quotient (rootShape pc x) = Fused.rootAdjust (eval live unknown quotient x) (unknown pc) := by
  let f := eval live unknown quotient
  let v := f x; let s := unknown pc
  have th : f (.bits 0x0f800000) = 2^53 := rfl
  have zero : f (.bits 0) = 0 := rfl
  have flag : f (.test 1 (.bits 0x0f800000) x) = 0 := by
    change (if decide (f (.bits 0x0f800000) > f x) then 1 else 0) = _
    rw [th]; simp only [decide_eq_true_eq]; exact if_neg (Int.not_lt.mpr normal)
  let scaled := Term.choose x (.mul (.bits 0x4f800000) x) (.test 1 (.bits 0x0f800000) x)
  have keep : f scaled = v := by change (if f (.test 1 (.bits 0x0f800000) x) == 0 then f x else _) = _; rw [flag]; rfl
  have residual (z : Int) : -z*s+v*Fused.unit = v*Fused.unit-z*s := by rw [Int.neg_mul]; omega
  let seed := Term.sqrtSeed pc scaled
  let err := fun up => Term.fma (.neg (.neighbor up seed)) seed scaled
  let down := Term.choose seed (.neighbor false seed) (.test 2 (.bits 0) (err false))
  let fix := Term.choose down (.neighbor true seed) (.test 3 (.bits 0) (err true))
  change (if f (.test 1 (.bits 0x0f800000) x) == 0 then f fix else _) = _
  rw [flag]; change (if (if decide (f (.bits 0) < Fused.rounded (-Fused.upper s*s+f scaled*Fused.unit)) then (1:Int) else 0) == 0 then
    (if (if decide (f (.bits 0) ≥ Fused.rounded (-Fused.lower s*s+f scaled*Fused.unit)) then (1:Int) else 0) == 0 then s else Fused.lower s)
    else Fused.upper s) = Fused.rootAdjust v s
  rw [zero,keep,residual,residual]; unfold Fused.rootAdjust
  exact flags _ _ _ _ _

-- Match the sqrt correction by dataflow, not adjacency. Only the normal
-- path is evaluated by rootAdjust; the scale and class branches are checked too.
private def select (a b pred : Term) : Option Term := do
  let t := Term.choose a b pred
  let .test 4 arg (.bits 0x260) := pred | return t
  let .choose x _ _ := arg | none
  let .choose fixed _ _ := a | none
  let .choose _ (.neighbor true (.sqrtSeed pc _)) _ := fixed | none
  guard (t == rootShape pc x)
  return .rootAt pc x

private def packed (w lo : Nat) (r : Regs) : Option Regs := do
  let op ← PackedOp.decode w lo
  let component := fun high => do
    let src := (op.operands high).map fun (i,neg) =>
      let a := if i==242 then Term.one else r i
      if neg then Term.neg a else a
    match op.kind,src with
    | .mul,[a,b] => some (Term.mul a b) | .add,[a,b] => some (.add a b)
    | .fma,[a,b,c] => some (.fma a b c) | _,_ => none
  return set (set r (256+op.dst) (← component false)) (257+op.dst) (← component true)

def replay (pc : Nat) (r : Regs) : List Nat → Option Regs
  | [] => some r
  | w :: ws => do
    if w/65536 == 0xbf80 then return ← replay (pc+4) r ws -- s_nop
    if w &&& 0xff80ff00 == 0xbe800100 then -- s_mov_b64
      let d := w/65536%128
      let a := w%256
      let r' := if a < 101 && a%2==0 then set (set r d (r a)) (d+1) (r (a+1))
        else set (set r d (.opaqueAt pc)) (d+1) (.opaqueAt (pc+1))
      return ← replay (pc+4) r' ws
    let d := 256+w/2^17%256
    if w/2^25 == 0x3e then -- VOPC e32 writes VCC only
      guard (w%512 != 255 && w%512 != 249 && w%512 != 250)
      let kind ← match w/2^17 with | 0x3e44 => some 1 | 0x3e10 => some 4 | _ => none
      let pred := Term.test kind (r (w%512)) (r (256+w/512%256))
      return ← replay (pc+4) (set (set r 106 pred) 107 pred) ws
    if w/2^25 < 0x3e || w/2^25 == 0x3f then -- VOP2/VOP1: only audited vector-only destinations
      guard ([0,1,5,52,59].contains (w/2^25) ||
        (w/2^25 == 0x3f && [1,34,39].contains (w/512%256)))
      guard (w%512 != 249 && w%512 != 250)
      let x := r (w%512); let y := r (256+w/512%256)
      let value ← if w/2^25==0 then select x y (r 106)
        else if w/2^25==5 then pure (Term.mul (if w%512==255 then .bits (ws.headD 0) else x) y)
        else if w/2^25==59 && w%512!=255 then pure (.fma x y (r d))
        else if w/2^25==52 && (w%512==129 || w%512==193) then pure (.neighbor (w%512==129) y)
        else if w/2^25==0x3f && w/512%256==34 then pure (.recip pc x)
        else if w/2^25==0x3f && w/512%256==39 then pure (.sqrtSeed pc x)
        else if w/2^25==0x3f && w/512%256==1 && w%512==255 then pure (.bits (ws.headD 0)) else pure (.opaqueAt pc)
      let r' := set r d value
      if w%512 == 255 then
        let _ :: rest := ws | none
        replay (pc+8) r' rest
      else replay (pc+4) r' ws
    else
      let lo :: rest := ws | none
      let vd := 256+w%256; let sd := w/256%128
      let op := w/65536
      if [0xd3b0,0xd3b1,0xd3b2].contains op then replay (pc+8) (← packed w lo r) rest
      else if w/256 == 0xd1de00 && lo < 2^27 then
        let est := r (lo%512); let n := r (lo/2^18%512); let d := r (lo/512%512)
        let .post _ _ (.fma _ (.recip seed _) _) _ := est | none
        guard (est == division seed n d)
        replay (pc+8) (set r vd (.quotientAt pc n d)) rest
      else if op == 0xd1e0 && lo < 2^27 then
        let n := r (lo/2^18%512); let den := r (lo/512%512); let flag := Term.scaleFlag den n
        replay (pc+8) (set (set (set r vd (.scale (r (lo%512)) den n)) sd flag) (sd+1) flag) rest
      else if w/256 == 0xd1cb00 && (lo/2^27==4 || lo/2^27==0) then
        let c := lo/2^18%512; let a := r (lo%512)
        replay (pc+8) (set r vd (.fma (if lo/2^27==4 then .neg a else a) (r (lo/512%512)) (if c==242 then .one else r c))) rest
      else if w/256 == 0xd1e200 && lo < 2^27 then
        guard (r 106 == r 107)
        replay (pc+8) (set r vd (.post (r 106) (r (lo%512)) (r (lo/512%512)) (r (lo/2^18%512)))) rest
      else if [0xd046,0xd044,0xd041,0xd010].contains op then
        guard (w/256%256==0 && lo<2^18)
        let kind := match op with | 0xd044 => 1 | 0xd046 => 2 | 0xd041 => 3 | _ => 4
        let pred := Term.test kind (if lo%512==128 then .bits 0 else r (lo%512)) (r (lo/512%512))
        replay (pc+8) (set (set r (w%256) pred) (w%256+1) pred) rest
      else if w/256==0xd10000 && lo<2^27 then
        let p := lo/2^18%512; guard (r p == r (p+1))
        replay (pc+8) (set r vd (← select (r (lo%512)) (r (lo/512%512)) (r p))) rest
      else none

end RocmLeanVerify.Packed
