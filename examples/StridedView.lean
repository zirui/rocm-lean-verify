namespace StridedView

/-- Address in a backed FP32 view; stride is in elements, backing in bytes from base. -/
def fp32Address {n : Nat} (base backing stride : Nat) (i : Fin n) : Option Nat := do
  let off := 4*i.val*stride
  guard (base%4 == 0 && stride > 0 && off+4 ≤ backing && base+backing ≤ 2^64)
  return base+off

example : fp32Address 0 507 2 (63 : Fin 64) = none ∧
    fp32Address 0 508 2 (63 : Fin 64) = some 504 ∧ fp32Address 0 256 0 (0 : Fin 64) = none ∧
    fp32Address 2 4 1 (0 : Fin 1) = none ∧ fp32Address (2^64-4) 8 1 (0 : Fin 1) = none := by decide

end StridedView
