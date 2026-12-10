import RocmLeanVerify.Gfx950
import ObjectWords
import Source

open RocmLeanVerify.Gfx950

theorem object_checked : Checked objectWords source := by decide +kernel

theorem object_result (input initial : Nat → BitVec 32) (order : List (Fin 64))
    (full : ∀ i, i ∈ order) : run objectWords input initial order = some (fun j =>
      if hj : j < 64 then input (source ⟨j,hj⟩) else initial j) := by
  simpa only [if_pos (full _)] using run_checked object_checked input initial order
