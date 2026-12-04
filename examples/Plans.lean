import RocmLeanVerify

namespace Examples
open RocmLeanVerify

inductive Counter where | vm | lds deriving DecidableEq
inductive Op where
  | load | put | get | store | wait (counter : Counter) | barrier
  deriving DecidableEq, BEq

def event : Op → Event Counter
  | .load | .store => .issue .vm
  | .put | .get => .issue .lds
  | .wait c => .waitZero c
  | .barrier => .barrier

/-- One workgroup; one 16-byte vector per lane; dense output in lane order. -/
structure Plan (n : Nat) where
  source : Fin n → Nat
  putAt : Fin n → Nat
  getAt : Fin n → Nat
  body : List Op

abbrev Protocol (body : List Op) :=
  let s := body.map event
  let pos := body.idxOf
  body.filter (fun | .wait _ | .barrier => false | _ => true) = [.load, .put, .get, .store] ∧
  Ready s (pos .load) (pos .put) ∧ Published s (pos .put) (pos .get) ∧ Ready s (pos .get) (pos .store)

abbrev Correct (p : Plan n) (spec : Fin n → Nat) :=
  0 < n ∧ (∀ i, Legal (16*n) 16 16 (p.source i)) ∧
  Storage (16*n) 16 16 p.putAt p.getAt p.source spec ∧ Protocol p.body

/-- Join the storage witness to cross-wave publication in this actual schedule. -/
theorem published_payload {p : Plan n} (h : Correct p spec) (waveOf : Fin n → Wave)
    (e : Execution Wave (p.body.map event)) (r : Fin n) :
    ∃ w, p.getAt r = p.putAt w ∧ spec r = p.source w ∧
      e.complete (waveOf w) (p.body.idxOf .put) < e.issue (waveOf r) (p.body.idxOf .get) := by
  obtain ⟨_, _, storage, protocol⟩ := h
  obtain ⟨w, atRead, payload⟩ := storage.2 r
  exact ⟨w, atRead, payload, published_before_consume e protocol.2.2.1 (waveOf w) (waveOf r)⟩

/-- The implicit output assignment covers every byte exactly once. -/
theorem dense_output (b : Fin (16*n)) :
    ∃ i : Fin n, 16*i.val ≤ b.val ∧ b.val < 16*i.val+16 ∧
      ∀ j : Fin n, 16*j.val ≤ b.val → b.val < 16*j.val+16 → j = i := by
  refine ⟨⟨b.val/16, by have := b.isLt; omega⟩, ?_, ?_, ?_⟩
  · dsimp; omega
  · dsimp; omega
  · intro j lo hi; apply Fin.ext; dsimp; omega

def stagedBody : List Op := [.load, .wait .vm, .put, .wait .lds, .barrier, .get, .wait .lds, .store]

/-- Swap which wave loads each half; gather it back in output order. -/
def exchange : Plan 128 where
  source := fun i => 16*((i.val+64)%128)
  putAt := fun i => 16*i.val
  getAt := fun i => 16*((i.val+64)%128)
  body := stagedBody

/-- One B tile, producer wave 0, first 64 consumers, from HEIR reference_plan.json. -/
def fragment : Plan 64 where
  source := fun l => 2*((l.val/4)*32 + 8*(l.val%4))
  putAt := fun l => 2*((l.val/4)*32 + 8*(l.val%4))
  getAt := fun l => 2*((l.val%16)*32 + 8*(l.val/16))
  body := stagedBody

-- Contracts use only the output index, not candidate addresses or schedule.
def identitySource (outLane : Fin 128) := 16*outLane.val
def transposeSource (outLane : Fin 64) := 16*(4*(outLane.val%16) + outLane.val/16)

end Examples
