import RocmLeanVerify.Memory
import RocmLeanVerify.Packets
import RocmLeanVerify.TimingProjection

namespace ReadVersions
open RocmLeanVerify Memory

-- One byte of a reused LDS slot: already published tile is zero; refill writes one.
private def refill (stamp : Nat) : Write := ⟨⟨.lds 0, 16, 0, 0, stamp⟩,[1]⟩
private def sample (stamp : Nat) : Access := ⟨.lds 0, 16, 1, 0, stamp⟩
private def initial : Space → Nat → Option UInt8 := fun sp addr => if sp == .lds 0 && addr == 16 then some 0 else none

private def unguarded : List (Event Bool) := [.issue false, .issue false]

-- The same reads-from relation used for immutable global input permits the
-- replacement when refill completes even before the reader issues.
theorem wrong_tile : ∃ e : Execution Bool unguarded,
    ReadsByte (· < ·) [refill (e.complete false 1)] initial (sample (e.issue true 0)) 0 1 := by
  obtain ⟨e,h⟩ := overtake (s:=unguarded) id false true rfl rfl (show 0 ≤ 1 by decide)
    (by decide : ∀ i : Fin unguarded.length, 0 ≤ i.val → i.val ≤ 1 → unguarded[i] ≠ .barrier)
  refine ⟨e, .store (refill (e.complete false 1)) (by simp) rfl (Nat.not_lt_of_ge (Nat.le_of_lt h)) ?_⟩
  intro v hv; simp only [List.mem_singleton] at hv; subst v; simp

private def guarded : List (Event Bool) := [.issue false, .waitZero false, .barrier, .issue false]

-- For *any* sample between issue and completion, a drained and rendezvoused
-- reader cannot see the refill; zero is both possible and unique.
theorem protected_tile (e : Execution Bool guarded) (t : Nat) (_lo : e.issue true 0 ≤ t)
    (hi : t ≤ e.complete true 0) (b : UInt8) :
    ReadsByte (· < ·) [refill (e.complete false 3)] initial (sample t) 0 b ↔ b = 0 := by
  have order := retired_before_reuse (c:=false) e true false
  have issue := e.issue_complete false 3 false rfl
  have later : t < e.complete false 3 := by omega
  constructor
  · intro h; cases h with
    | initial v _ => exact (Option.some.inj (show some 0 = some b from v)).symm
    | store w mem _ possible _ => simp only [List.mem_singleton] at mem; subst w; exact False.elim (possible later)
  · rintro rfl; apply ReadsByte.initial rfl
    intro w hw; simp only [List.mem_singleton] at hw; subst w; exact fun _ => Nat.not_lt_of_ge (Nat.le_of_lt later)

-- This is a value theorem about the handoff protocol, not the whole GEMM.
example : Nonempty (Execution Bool guarded) := ⟨lockstep Bool guarded⟩
-- The PC-indexed cut also follows for every ordinal/counter schedule; the
-- witness at reads-from is the same byte, not a parallel abstract ordering.
theorem ordinal_guarded (sched : Retirement.Timing Bool [.ds,.waitDS,.meet,.ds]) (s : Nat)
    (lo : sched.issue true 0 ≤ s) (hi : s ≤ sched.ds true 1) (b : UInt8) :
    ReadsByte (· < ·) [refill (sched.ds false 2)] initial (sample s) 0 b ↔ b=0 :=
  protected_tile (Retirement.project sched) s lo hi b

-- Two overlapping packets. The second replaces only the high byte of the
-- first; reversing the trace list cannot reverse the visibility edges.
private def low : Write := ⟨⟨.global,32,0,0,1⟩,[7,8]⟩
private def high : Write := ⟨⟨.global,33,1,0,2⟩,[9]⟩

theorem final_overlay (ws : List Write) (members : ∀ w, w ∈ ws ↔ w=low ∨ w=high) :
    FinalByte (· < ·) ws .global 33 none (some b) ↔ b=9 := by
  constructor
  · intro obs; cases obs with
    | stored w mem hit last =>
      rcases (members w).mp mem with rfl|rfl
      · exact False.elim (last high ((members _).mpr (.inr rfl)) rfl (by decide))
      · exact Option.some.inj hit.symm
  · rintro rfl; apply FinalByte.stored high ((members _).mpr (.inr rfl)) rfl
    intro v mem _; rcases (members v).mp mem with rfl|rfl <;> decide

example (b : UInt8) (pick : b=8 ∨ b=9) : FinalByte (fun _ _ => False) [low,high] .global 33 none (some b) := by
  rcases pick with rfl|rfl
  · exact .stored low (by simp) rfl (by simp)
  · exact .stored high (by simp) rfl (by simp)

#print axioms final_overlay
#print axioms Memory.final_read
#print axioms Memory.final_exists
#print axioms ordinal_guarded
#print axioms wrong_tile
#print axioms protected_tile
end ReadVersions
