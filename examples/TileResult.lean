import TileRoute

open RocmLeanVerify TileEntry

theorem object_checked : ∀ i : Fin 128,
    (observed i >>= route) = some (requiredRoute i) ∧
    (observed i).map events = (observed 0).map events ∧ src (get i) = expected i := by decide +kernel

theorem object_result (input scratch initial : Nat → α) (puts stores : List (Fin 128))
    (hp : ∀ i, i ∈ puts) (hs : ∀ i, i ∈ stores) (j : Nat) :
    image (fun i => (observed i >>= route).getD default) input scratch initial puts stores j =
      if h : j < 128 then input (expected ⟨j,h⟩).val else initial j := by
  rw [image_dense _ src get (fun i => by rw [(object_checked i).1]; rfl) _ _ _ _ _ hp hs]
  simp only [(object_checked _).2.2]
