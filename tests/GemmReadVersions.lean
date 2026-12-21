import GemmGuarded
import TransposeHandoff
import RocmLeanVerify.Memory

namespace GemmReadVersions
open RocmLeanVerify Memory Ingress GemmLaunch

-- Compute the conflicting byte from the real lane events. Do not substitute a
-- generic handoff trace for the two actual prologues. The LDS state is cut
-- after publication of the previous generation; next is the first refill.
private def bytePair (safe : Bool) (side : Nat) : Option (Nat × Nat) := do
  let block := side/272
  let (_,we,_) ← launch side side 384 block block 0 0 safe
  let (_,re,_) ← launch side side 384 block block 1 0 safe
  let traffic : List Act → List Act := fun es => es.filter fun (e : Act) => match e with | .zero .. | .first .. => false | _ => true
  let Act.fill _ width base _ _ _ ← (traffic we)[if safe then 78 else 76]? | none
  let Act.read _ bytes _ a ← (traffic re)[52]? | none
  guard (width>0 && bytes>0)
  return (base,a)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem actual : ∀ side ∈ [256,272], ∀ safe, bytePair safe side = some (0,0) := by
  intro side hs b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> cases b <;> decide +kernel

private def next (time : Nat) : Write := ⟨⟨.lds 0,0,0,0,time⟩,[1]⟩
private def readAt (time : Nat) : Access := ⟨.lds 0,0,1,0,time⟩
private def old (sp : Space) (a : Nat) := if sp==.lds 0 && a==0 then some (0:UInt8) else none

theorem exposed_byte (side : Nat) (h : side ∈ [256,272]) : bytePair false side = some (0,0) ∧
    ∃ e : Execution (Fin 4) expectedTrace,
      ReadsByte (· < ·) [next (e.complete 0 76)] old (readAt (e.issue 1 52)) 0 1 := by
  obtain ⟨e,early⟩ := GemmLaunch.exposed
  refine ⟨actual side h false,e,.store (next (e.complete 0 76)) (by simp) rfl (Nat.not_lt_of_ge (Nat.le_of_lt early)) ?_⟩
  intro w hw; simp only [List.mem_singleton] at hw; subst w; simp

theorem guarded_byte (side : Nat) (h : side ∈ [256,272]) (e : Execution (Fin 4) safeTrace)
    (t : Nat) (sample : t≤e.complete 1 52) (b : UInt8) : bytePair true side = some (0,0) ∧
    (ReadsByte (· < ·) [next (e.complete 0 78)] old (readAt t) 0 b ↔ b=0) := by
  have drain := GemmGuarded.order e 1 0 0 0
  have later : t < e.complete 0 78 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt sample drain) (e.issue_complete 0 78 true (by decide +kernel))
  refine ⟨actual side h true,?_,?_⟩
  · intro witness; cases witness with
    | initial value _ => exact (Option.some.inj (show some 0=some b from value)).symm
    | store w member _ possible _ => simp only [List.mem_singleton] at member; subst w; exact False.elim (possible later)
  · rintro rfl; apply ReadsByte.initial rfl
    intro w member _; simp only [List.mem_singleton] at member; subst w; exact Nat.not_lt_of_ge (Nat.le_of_lt later)

-- Full 16×16 transpose. Each writer's 16 bytes are independently arbitrary;
-- the disjoint spill region is outside the tile (TransposeHandoff.owner).
private def slot (w : Fin 256) := 16*(20*(w.val/16)+w.val%16)
private def srcLane (r : Fin 256) : Fin 256 := ⟨TransposeHandoff.writer r.val,by unfold TransposeHandoff.writer; omega⟩
private def wave (x : Fin 256) : Fin 4 := ⟨x.val/64,by omega⟩
private def opTrace := Handoff.trace (TransposeHandoff.ops 0 0 0)
private def tileWrite (e : Execution (Fin 4) opTrace) (data : Fin 256 → Fin 16 → UInt8) (w : Fin 256) : Write :=
  ⟨⟨.lds 0,slot w,w.val/64,⟨w.val%64,Nat.mod_lt _ (by decide)⟩,e.complete (wave w) 1⟩,List.ofFn (data w)⟩
private def tileRead (e : Execution (Fin 4) opTrace) (r : Fin 256) : Access :=
  ⟨.lds 0,16*(20*(r.val%16)+r.val/16),r.val/64,⟨r.val%64,Nat.mod_lt _ (by decide)⟩,e.issue (wave r) 7⟩
private theorem tileByte (e) (data) (r w : Fin 256) (k : Fin 16) :
    (tileWrite e data w).byte (.lds 0) ((tileRead e r).addr+k.val) = if w==srcLane r then some (data w k) else none := by
  have guide := (TransposeHandoff.owner 20 r.val w.val (by decide) r.isLt w.isLt).1
  have eq : slot w=(tileRead e r).addr ↔ w=srcLane r := by
    simp only [slot,tileRead,srcLane,Fin.ext_iff]; omega
  by_cases match_ : w=srcLane r
  · subst w; have loc := eq.mpr rfl
    simp only [Write.byte,tileWrite,loc,beq_self_eq_true,Nat.le_add_right,true_and,guard,ite_true,pure,bind,Option.bind,Nat.add_sub_cancel_left,List.getElem?_ofFn,k.isLt, dite_true]
  · have ne := mt eq.mp match_; simp only [slot,tileRead] at ne
    by_cases before : (tileRead e r).addr+k.val<slot w
    · simp [Write.byte,tileWrite,guard,match_,Nat.not_le_of_lt before]
    · have far : 16≤(tileRead e r).addr+k.val-slot w := by dsimp [tileRead,slot] at *; omega
      simp [Write.byte,tileWrite,guard,match_,Nat.le_of_not_lt before,far]

theorem transpose_value (e : Execution (Fin 4) opTrace) (data : Fin 256 → Fin 16 → UInt8) (r : Fin 256) (k : Fin 16) (v : UInt8) :
    ReadsByte (· < ·) ((List.finRange 256).map (tileWrite e data)) init (tileRead e r) k.val v ↔ v=data (srcLane r) k := by
  let w := srcLane r
  have hit : (tileWrite e data w).byte (.lds 0) ((tileRead e r).addr+k.val) = some (data w k) := by simp [tileByte,w]
  have ordered := TransposeHandoff.ordered 0 0 0 e (wave w) (wave r)
  have mem : tileWrite e data w ∈ (List.finRange 256).map (tileWrite e data) :=
    List.mem_map.mpr ⟨w,(by decide +kernel : ∀ x : Fin 256, x ∈ List.finRange 256) w,rfl⟩
  constructor
  · intro obs; cases obs with
    | initial _ first =>
      have present := congrArg Option.isSome hit
      exact False.elim (first _ mem present ordered)
    | store v' member values _ _ =>
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
      change (tileWrite e data i).byte (.lds 0) ((tileRead e r).addr+k.val) = some v at values
      rw [tileByte] at values; split at values <;> simp_all [w]
  · rintro rfl; apply ReadsByte.store (tileWrite e data w) mem
    · exact hit
    · exact Nat.not_lt_of_ge (Nat.le_of_lt ordered)
    intro v' member possible _ right; obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    change ((tileWrite e data i).byte (.lds 0) ((tileRead e r).addr+k.val)).isSome = true at possible
    rw [tileByte] at possible; split at possible <;> simp_all [w]

#print axioms transpose_value
#print axioms exposed_byte
#print axioms guarded_byte
end GemmReadVersions
