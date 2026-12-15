import Plans

namespace Examples
open RocmLeanVerify

-- Keep the proofs linear in tile size: supply the matching writer, don't search all pairs.
theorem exchange_checked : Correct exchange identitySource := by
  refine ⟨by decide, ?_, ⟨⟨by decide, ?_, ?_⟩, ?_⟩, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · intro p q ne; have h : p.val ≠ q.val := fun eq => ne (Fin.ext eq)
    by_cases lt : p.val < q.val
    · left; dsimp [exchange]; omega
    · right; dsimp [exchange]; omega
  · intro r; refine ⟨⟨(r.val+64)%128, by omega⟩, rfl, ?_⟩
    have := r.isLt; dsimp [exchange, identitySource]; omega

theorem fragment_checked : Correct fragment transposeSource := by
  refine ⟨by decide, ?_, ⟨⟨by decide, ?_, ?_⟩, ?_⟩, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · intro p q ne; have h : p.val ≠ q.val := fun eq => ne (Fin.ext eq)
    by_cases lt : p.val < q.val
    · left; dsimp [fragment]; omega
    · right; dsimp [fragment]; omega
  · intro r; refine ⟨⟨4*(r.val%16)+r.val/16, by have := r.isLt; omega⟩, ?_, ?_⟩ <;>
      dsimp [fragment, transposeSource] <;> omega

/-- Concrete lanes witness falsity of the full candidate obligation, not a failing tactic. -/
theorem overrun_rejected : ¬Correct {exchange with source := fun i => 16*(i.val+1)} identitySource := by
  intro h; exact (by decide : ¬ Legal 2048 16 16 (16*(127+1))) (h.2.1 127)

theorem misaligned_rejected : ¬Correct {exchange with putAt := fun i => 16*i.val+1} identitySource := by
  intro h; exact (by decide : ¬ Legal 2048 16 16 1) (h.2.2.1.1.2.1 0)

theorem collision_rejected : ¬Correct {fragment with putAt := fun _ => 0} transposeSource := by
  intro h
  have conflict := h.2.2.1.1.2.2 0 1 (by decide)
  exact (by decide : ¬(0+16 ≤ 0 ∨ 0+16 ≤ 0)) conflict

theorem wrong_source_rejected : ¬Correct {exchange with source := fun i => 16*i.val} identitySource := by
  intro h
  have bad := producer_payload h.2.2.1 64 0 (by decide)
  exact (by decide : 16*64 ≠ 0) bad

theorem wrong_gather_rejected : ¬Correct {fragment with getAt := fragment.putAt} transposeSource := by
  intro h
  have bad := producer_payload h.2.2.1 1 1 rfl
  exact (by decide : 16 ≠ 64) bad

theorem missing_wait_rejected : ¬Correct {exchange with body := stagedBody.erase (.wait .vm)} identitySource :=
  fun h => (by decide +kernel : ¬Protocol (stagedBody.erase (.wait .vm))) h.2.2.2

def wrongCounter := stagedBody.map (fun op => if op == .wait .vm then .wait .lds else op)

theorem wrong_wait_rejected : ¬Correct {fragment with body := wrongCounter} transposeSource :=
  fun h => (by decide +kernel : ¬Protocol wrongCounter) h.2.2.2

theorem missing_barrier_rejected : ¬Correct {exchange with body := stagedBody.erase .barrier} identitySource :=
  fun h => (by decide +kernel : ¬Protocol (stagedBody.erase .barrier)) h.2.2.2

-- Empty maps have no accesses, but their interval parameters must still be meaningful.
private abbrev emptyStorage (width alignment : Nat) := Storage (P := 0) (R := 0) 0 width alignment
  (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)

theorem empty_storage_legal : emptyStorage 8 4 := by decide

theorem empty_zero_width_rejected : ¬emptyStorage 0 4 := by decide

theorem empty_zero_alignment_rejected : ¬emptyStorage 8 0 := by decide

theorem zero_lane_rejected (p : Plan 0) (spec : Fin 0 → Nat) : ¬Correct p spec :=
  fun h => Nat.lt_irrefl 0 h.1

private def swz (bytes : Nat) := let s := bytes / 16; 16 * (s ^^^ (s / 16))

def swizzled : Plan 64 := { fragment with
  putAt := swz ∘ fragment.putAt, getAt := swz ∘ fragment.getAt }

theorem swizzled_checked : Correct swizzled transposeSource := by
  refine ⟨fragment_checked.1, fragment_checked.2.1, ⟨?_, ?_⟩, fragment_checked.2.2.2⟩
  · decide +kernel
  · intro r
    obtain ⟨w, addr, payload⟩ := fragment_checked.2.2.1.2 r
    exact ⟨w, congrArg swz addr, payload⟩

theorem one_sided_rejected : ¬Correct {fragment with putAt := swizzled.putAt} transposeSource := by
  intro h
  have bad := producer_payload h.2.2.1 17 4 (by decide)
  exact (by decide : 16*17 ≠ 16*16) bad

end Examples
