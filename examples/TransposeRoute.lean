def src (i : Fin 128) := i
def get (i : Fin 128) : Fin 128 := ⟨8*(i.val%16)+i.val/16, by have := i.isLt; omega⟩
def expected (i : Fin 128) := get i
