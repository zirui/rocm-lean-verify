"""Join the 20 generated certificates without a native oracle or a live-in premise."""
ks = (384, 512, 640, 1024)
print('import GemmEndToEnd')
for m in (256, 272):
    for x in range((m+255)//256):
        for y in range((m+255)//256):
            for k in ks: print(f'import Route{m}_{k}_{x}_{y}')
print('''namespace Gfx950Gemm
theorem checked (m k x y : Nat) (side : m=256 ∨ m=272) (depth : k=384 ∨ k=512 ∨ k=640 ∨ k=1024)
    (hx : 256*x<m) (hy : 256*y<m) : GemmEndToEnd.Result m k x y := by
  rcases side with rfl|rfl''')
for m in (256,272):
    if m==256:
        print('''  · have xx : x=0 := by omega
    have yy : y=0 := by omega
    subst x; subst y; rcases depth with rfl|rfl|rfl|rfl''')
    else:
        print('''  · have xx : x=0 ∨ x=1 := by omega
    have yy : y=0 ∨ y=1 := by omega
    rcases xx with rfl|rfl <;> rcases yy with rfl|rfl <;> rcases depth with rfl|rfl|rfl|rfl''')
    for x in range((m+255)//256):
        for y in range((m+255)//256):
            for k in ks:
                print(f'    · exact GemmEndToEnd.dispatch Route{m}_{k}_{x}_{y}.valid (by decide) hx hy (by decide) (by decide)')
print('end Gfx950Gemm')
