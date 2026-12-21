import HoldoutWords
import RocmLeanVerify.Packed
import RocmLeanVerify.DivideBound

open RocmLeanVerify Packed Fused
namespace AdamMath

-- The live FP registers at +0x484: s16=lrwd, s18=beta2, s28=beta1,
-- s29=*scale. DIV_FIXUP's refinement is opaque, never assumed exact.
def clip (j : Fin 4) : Term := .quotientAt (#[0x1e10,0x1de4,0x2100,0x20bc][j.val]!)
  (.live (260+j.val)) (.live 29)

def moment (beta old x : Term) := Term.fma beta old (.fma (.neg beta) x x)

def entryRegs (i : Nat) := if i==31 then Term.bits 0x0f800000 else Term.live i
def outputs := replay 0x1d84 entryRegs adamMath

theorem words : ∀ j : Fin 4,
    outputs.map (· (264+j.val)) = some (moment (.live 28) (.live (264+j.val)) (clip j)) ∧
    outputs.map (· (260+j.val)) = some (moment (.live 18) (.live (268+j.val)) (.mul (clip j) (clip j))) := by decide +kernel

structure Update where
  decay : Term
  num : Term
  den : Term
  fixPC : Nat

def update (j : Fin 4) : Update :=
  let p := Term.live (256+j.val); let g := clip j
  let m := moment (.live 28) (.live (264+j.val)) g
  let v := moment (.live 18) (.live (268+j.val)) (.mul g g)
  let root := Term.rootAt (#[0x1e58,0x1eb8,0x2138,0x2198][j.val]!) v
  let bias := Term.quotientAt (#[0x1fc4,0x1f88,0x22a4,0x2268][j.val]!) root (.live 27)
  ⟨.fma (.neg (.live 16)) p p, .mul (.live 26) m, .add (.live 30) bias, #[0x2074,0x202c,0x234c,0x230c][j.val]!⟩

def param (j : Fin 4) :=
  let u := update j
  Term.add u.decay (.neg (.quotientAt u.fixPC u.num u.den))

theorem parameters : ∀ j : Fin 4, outputs.map (· (256+j.val)) = some (param j) := by decide +kernel

-- In the normal, positive-denominator domain, compare to any independent
-- reference endpoint p0 - n0*U/d0. The RHS is built from local roundoff and
-- upstream discrepancies; the stored parameter itself is not an input to it.
theorem parameter_error (j : Fin 4) (live rootSeed : Nat → Int) (rcp : Nat → Int → Int)
    (p0 n0 d0 : Int) :
    let value := eval live rootSeed (fun pc n d => DivideBound.fixed n d (rcp pc d))
    let a := update j; let dec := value a.decay; let n := value a.num; let d := value a.den
    let s := rcp a.fixPC d; let q := DivideBound.fixed n d s
    let E := DivideBound.envelope n.natAbs d.natAbs s.natAbs (d*s-(unit:Int)*unit).natAbs
    0 < d → ∃ y, outputs.map (fun r => value (r (256+j.val))) = some y ∧
      2*((y-p0)*d0+n0*unit).natAbs*unit ≤ spacing ((dec-q)*unit)*d0.natAbs +
        2*((dec-p0).natAbs*d0.natAbs + E + (n-n0).natAbs*unit + q.natAbs*(d-d0).natAbs)*unit := by
  dsimp only
  intro pos
  let value := eval live rootSeed (fun pc n d => DivideBound.fixed n d (rcp pc d))
  let a := update j
  refine ⟨_,?_,DivideBound.update_error (value a.decay) p0 (value a.num) (value a.den) n0 d0 (rcp a.fixPC (value a.den)) pos⟩
  have h := congrArg (Option.map value) (parameters j)
  simpa only [Option.map_map,Function.comp_def,Option.map_some,param,value,eval,Int.sub_eq_add_neg] using h

-- Replacing a refinement FMA by a non-negated one must not silently become
-- a quotient leaf with unchanged numerator/denominator.
theorem bad_refinement : (replay 0x1d84 entryRegs (adamMath.set ((0x1da8-0x1d84)/4) 0x03ca2f16)).isNone = true := by decide +kernel

theorem bad_root : (replay 0x1d84 entryRegs (adamMath.set ((0x1e58-0x1d84)/4) 0x7e324f05)).isNone = true := by decide +kernel

-- Quantities are signed fixed units U=2^149 per 1.0. The first reference
-- is in units U²; the second includes the exact (unrounded) square, hence U³.
theorem computed (j : Fin 4) (live : Nat → Int) (unknown : Nat → Int) (divResult : Nat → Int → Int → Int) :
    let value := eval live unknown divResult
    let g := value (clip j)
    let oldM := live (264+j.val); let oldV := live (268+j.val)
    let β := live 28; let γ := live 18
    ∃ m v, (outputs.map (fun r => value (r (264+j.val)))) = some m ∧
      (outputs.map (fun r => value (r (260+j.val)))) = some v ∧
      2*(m*unit - (β*oldM + ((unit:Int)-β)*g)).natAbs ≤ mixBudget β oldM g ∧
      2*(v*unit*unit - (γ*oldV*unit + ((unit:Int)-γ)*(g*g))).natAbs ≤
        mixBudget γ oldV (rounded (g*g))*unit + ((unit:Int)-γ).natAbs*spacing (g*g) := by
  dsimp only
  have hm := congrArg (Option.map (eval live unknown divResult)) (words j).1
  have hv := congrArg (Option.map (eval live unknown divResult)) (words j).2
  refine ⟨_,_,?_,?_,mix_error _ _ _,variance_error _ _ _⟩
  · simpa [Option.map_map,Function.comp_def,eval,moment,mix] using hm
  · simpa [Option.map_map,Function.comp_def,eval,moment,mix] using hv

-- Remove only neg_hi on the first pair's inner first-moment FMA. The odd
-- component's computed expression changes; its even neighbour is untouched.
theorem sign_control :
    let bad := replay 0x1d84 entryRegs (adamMath.set ((0x1e5c-0x1d84)/4) 0xd3b0400c)
    bad.map (· 264) = outputs.map (· 264) ∧ bad.map (· 265) = some
      (.fma (.live 28) (.live 265) (.fma (.live 28) (clip 1) (clip 1))) := by decide +kernel

theorem boundary :
    let b := (unit:Int)-2^125; let g := (unit:Int)+2^126
    mix b 0 g = 2^125+2^102 ∧ mix b 0 (-g) = -(2^125+2^102) ∧
    mix b 0 (2^23) = 0 ∧ mix b 0 (2^23+1) = 1 ∧
    mix b 0 (rounded (g*g)) = 2^125+2^103 := by decide +kernel

end AdamMath
