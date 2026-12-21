import RocmLeanVerify.Ingress
import RocmLeanVerify.Offset

namespace IntegerProjection
open RocmLeanVerify Ingress

/-- Unmodified e32 and e64 encode the same operation on *all* ordinary VGPR
triples, including aliases. The independent encoder uses manual bit widths. -/
theorem encodings (op : Nat) (d a b : Fin 256)
    (inScope : (6≤op ∧ op≤9) ∨ (12≤op ∧ op≤21) ∨ (52≤op ∧ op≤54) ∨ op=61) :
    let e32 := op*2^25 + d.val*2^17 + b.val*512 + 256+a.val
    let e64 := 0xd1000000 + op*65536+d.val
    let fields := (256+b.val)*512+256+a.val
    IntALU.decode e32 [] = some ⟨op,d.val,256+a.val,256+b.val⟩ ∧
    IntALU.decode e64 [fields] = some ⟨op,d.val,256+a.val,256+b.val⟩ := by
  dsimp only
  let x := op*2^25 + d.val*2^17 + b.val*512+256+a.val
  let y := 0xd1000000+op*65536+d.val
  let z := (256+b.val)*512+256+a.val
  have valid : ((6≤op && op≤9) || (12≤op && op≤21) || (52≤op && op≤54) || op==61) := by simpa [or_assoc] using inScope
  have x0 : x/2^24 ≠ 0xd1 := by dsimp [x]; omega
  have x1 : x/2^25=op := by dsimp [x]; omega
  have x2 : x/2^17%256=d.val := by dsimp [x]; omega
  have x3 : x/512%256=b.val := by dsimp [x]; omega
  have x4 : x%512=256+a.val := by dsimp [x]; omega
  have y0 : y/2^24=0xd1 := by dsimp [y]; omega
  have y1 : y/65536%256=op := by dsimp [y]; omega
  have y2 : y/256%256=0 := by dsimp [y]; omega
  have y3 : y%256=d.val := by dsimp [y]; omega
  have z0 : z%512=256+a.val := by dsimp [z]; omega
  have z1 : z/512%512=256+b.val := by dsimp [z]; omega
  have z2 : z<2^18 := by dsimp [z]; omega
  change IntALU.decode x [] = _ ∧ IntALU.decode y [z] = _
  simp [IntALU.decode,x0,x1,x2,x3,x4,y0,y1,y2,y3,z0,z1,z2,valid,guard,
    show 256+a.val ≠ 255 by omega, show 102≤256+a.val by omega]

-- An accepted bounded offset projection of V_ADD_U32 agrees with the
-- machine's ALU even before choosing any concrete lane pattern.
theorem add_projection (h : Offset.binary .add x y = some out) :
    IntALU.eval 52 (x.eval f l) (y.eval f l) = some (out.eval f l) := by
  rw [Offset.binary_sound h]; simp [IntALU.eval,Offset.value,BitVec.toNat_add,Nat.add_mod_mod,Nat.mod_add_mod]

theorem or_projection (h : Offset.binary .bor x y = some out) :
    IntALU.eval 20 (x.eval f l) (y.eval f l) = some (out.eval f l) := by
  rw [Offset.binary_sound h]; simp [IntALU.eval,Offset.value,BitVec.toNat_or]
  exact (Nat.or_mod_two_pow (n:=32)).symm

theorem shift_projection (h : Offset.binary .shl x y = some out) :
    IntALU.eval 18 (y.eval f l) (x.eval f l) = some (out.eval f l) := by
  rw [Offset.binary_sound h]; simp [IntALU.eval,Offset.value,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]

-- Use the real step, not an independent reimplementation of writeback.
-- A sparse EXEC must preserve the old destination in disabled lanes.
private def sample (x y : Offset.Form) (f : Fin 64 → Nat → Nat) (old : RF) (mask : BitVec 64) : State :=
  {r:=fun _ => none, exec:=mask, v:=fun reg k =>
    let lane : Fin 64 := ⟨k%64,Nat.mod_lt _ (by decide)⟩
    if reg==2 then some (x.eval f lane) else if reg==4 then some (y.eval f lane) else old k}

private def after (s : State) (code : List Nat) (lane : Fin 64) := do
  let (_,_,s') ← step (fun _ => none) 0 s code
  s'.v 6 lane.val

theorem machine_add (h : Offset.binary .add x y = some out) (lane : Fin 64) (old : RF) (mask : BitVec 64) :
    let s := sample x y f old mask
    let expected := if mask.getLsbD lane.val then some (out.eval f lane) else old lane.val
    after s [0x680c0902] lane = expected ∧ after s [0xd1340006,0x00020902] lane = expected := by
  have spec := add_projection (f:=f) (l:=lane) h
  have eq : after (sample x y f old mask) [0x680c0902] lane =
      (if mask == -1 || mask.getLsbD lane.val then IntALU.eval 52 (x.eval f lane) (y.eval f lane) else old lane.val) := by
    change (if (mask == -1 || mask.getLsbD lane.val) = true then _ else _) = _
    simp [sample,Nat.mod_eq_of_lt lane.isLt]
  have eq64 : after (sample x y f old mask) [0xd1340006,0x00020902] lane =
      (if mask == -1 || mask.getLsbD lane.val then IntALU.eval 52 (x.eval f lane) (y.eval f lane) else old lane.val) := by
    change (if (mask == -1 || mask.getLsbD lane.val) = true then _ else _) = _
    simp [sample,Nat.mod_eq_of_lt lane.isLt]
  have active : (mask == -1 || mask.getLsbD lane.val) = mask.getLsbD lane.val := by
    by_cases allOn : mask=(-1 : BitVec 64)
    · subst mask; exact (by decide +kernel : ∀ l : Fin 64, (true || (-1 : BitVec 64).getLsbD l.val) = (-1 : BitVec 64).getLsbD l.val) lane
    · rw [beq_eq_false_iff_ne.mpr allOn]; rfl
  dsimp only; rw [eq,eq64,spec,active]; exact ⟨rfl,rfl⟩

#print axioms machine_add
#print axioms or_projection
#print axioms shift_projection
#print axioms encodings
#print axioms add_projection
end IntegerProjection
