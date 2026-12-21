import AdamInput
import RocmLeanVerify.WaveStore

open RocmLeanVerify.WaveStore
namespace AdamFrame

-- Post-arithmetic ABI of this build. A value register is named by its source
-- at this cut: p=v0:3, m=v8:11, v=v4:7. No pointer is assigned to grad.
def flow (code : List Nat) (n start : Nat) (t : Fin 256) :=
  let group := t.val/64
  let count := fun j => min 64 ((n-(start+256*group+j)+3)/4)
  let masks : Masks := fun s => match s with
    | 0 => some 64 | 8 => some (if start+1024 ≤ n then 64 else 0)
    | 6 => some (count 0) | 4 => some (count 1) | 2 => some (count 2) | 10 => some (count 3) | _ => none
  let regs : Regs := fun i => match i with
    | 24 => some (.pointer 0 0) | 20 => some (.pointer 1 0) | 14 => some (.pointer 2 0)
    | 22 => some (.number start) | 272 => some (.number (start+4*t.val : Nat))
    | 274 => some (.number (4*t.val : Nat)) | 276 => some (.number (4*(start+4*t.val) : Nat))
    | 25 | 21 | 15 | 23 | 273 | 275 | 277 => some (.upper (i-1))
    | _ => if 256 ≤ i && i < 268 then some (.payload (i-256)) else none
  run code.toArray ⟨t.val%64,Nat.mod_lt _ (by decide)⟩ 110 0 64 false masks regs

def expected (n start tid : Nat) : List Write :=
  [(0,0),(1,8),(2,4)].flatMap fun (base,reg) => (List.range 4).filterMap fun j =>
    let idx := start+4*tid+j
    if idx < n then some (base,4*idx,reg+j) else none

private def writesAt (xs : List Access) (lane : Nat) : List Write :=
  xs.map fun x => (x.1,x.2.1.atLane lane,x.2.2)

-- Instantiate the complete affine dispatch trace at a concrete lane.
theorem stores (p : Fin 2) (t : Fin 256) :
    let hi := decide (t.val%64 != 0); let w : Fin 4 := ⟨t.val/64, by omega⟩
    (AdamInput.flow p w (if hi then 1 else 0) (if hi then 63 else 0)).map (fun e => writesAt e.writes (t.val%64)) =
      some (expected 1025 (1024*p.val) t.val) := by
  dsimp only
  rw [AdamInput.dispatch p ⟨t.val/64, by omega⟩ (decide (t.val%64 != 0))]
  have h : ∀ pid : Fin 2, ∀ i : Fin 256,
      writesAt (AdamInput.expected pid (i.val/64) (if i.val%64 != 0 then 1 else 0)).writes (i.val%64) =
        expected 1025 (1024*pid.val) i.val := by decide +kernel
  by_cases zero : t.val%64=0 <;> simpa [zero] using h p t

theorem misdirected : flow (adamStores.set 21 0xdc708004) 1025 1024 0 =
    some [(0,4100,0),(1,4096,8),(2,4096,4)] := by decide +kernel

-- No write can target grad, the guard words or a neighbour's element.
theorem member {n start t base addr reg : Nat} (h : (base,addr,reg) ∈ expected n start t) :
    base < 3 ∧ addr%4=0 ∧ addr/4 < n ∧ start+4*t ≤ addr/4 ∧ addr/4 < start+4*t+4 := by
  simp only [expected,List.mem_flatMap,List.mem_filterMap,List.mem_range] at h
  obtain ⟨⟨b,r⟩,hb,j,hj,hs⟩ := h
  split at hs <;> simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at hs
  · obtain ⟨rfl,rfl,rfl⟩ := hs
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

end AdamFrame
