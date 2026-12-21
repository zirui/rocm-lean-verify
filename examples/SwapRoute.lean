def src (i : Fin 128) : Fin 128 := ⟨(i.val + 64)%128, Nat.mod_lt _ (by decide)⟩
def get := src
def expected (i : Fin 128) := i
