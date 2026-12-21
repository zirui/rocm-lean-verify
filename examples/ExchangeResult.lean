import ExchangeProfile
import RocmLeanVerify.Packets

open RocmLeanVerify Examples ExchangeISA

-- Bind the ELF, PC-relative loads, every lane's addresses, publication and
-- spill slots. They start beyond the 2048-byte stage and are lane-private.
theorem object_checked : objectWords = blocks.flatten ∧ tableAddr + 1536 ≤ entryPC ∧
    entryPC + 316 < 2^32 ∧ tableWords.size = 384 ∧
    (∀ i, off 0 i = exchange.source i ∧ off 1 i = exchange.putAt i ∧ off 2 i = exchange.getAt i ∧
      Legal 18432 16 16 (2048+16*i.val)) ∧ Published trace 20 27 ∧ Ready trace 9 12 ∧
    Ready trace 15 20 ∧ Ready trace 27 30 ∧ Ready trace 30 32 ∧ Ready trace 32 34 := by
  decide +kernel

-- These scalar sequences have no live-ins. No fixed PC displacements or
-- assumed table pointers are supplied to the instruction evaluator.
theorem table_pointers : ∀ bias ∈ [0, 2^32-entryPC, 2^40],
    columnBase bias 2 4 = some (bias+tableAddr) ∧
    columnBase bias 17 0 = some (bias+tableAddr+4) ∧
    columnBase bias 39 0 = some (bias+tableAddr+8) := by
  intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> decide +kernel

theorem indexed_pointers : ∀ i : Fin 128,
    tablePointer objectWords i 2 4 7 2 = some (tableAddr + 12*i.val) ∧
    tablePointer objectWords i 17 0 29 0 = some (tableAddr + 12*i.val + 4) ∧
    tablePointer objectWords i 39 0 52 0 = some (tableAddr + 12*i.val + 8) := by decide +kernel

-- Decode the actual producer-to-consumer bytes independently of the block tags.
-- At the window boundary v3 is the stage address and v[0:1] points to the
-- immutable gather-table word. Its low four bits are cleared after the wait.
theorem decoded_handoff : ∀ i : Fin 128,
    windowOps i = some [.put (exchange.putAt i) 6, .event (.waitZero false),
        .event (.waitZero false), .event .barrier, .event (.issue true), .event (.waitZero true),
        .event .other, .get (exchange.getAt i) 6] := by decide +kernel

-- Per-lane scratch forwarding is an ISA assumption: the first write/read pair
-- is issued in order to the same address without an intervening LGKM=0 wait.
theorem scratch_disjoint (i j : Fin 128) (ne : i ≠ j) :
    2048+16*i.val+16 ≤ 2048+16*j.val ∨ 2048+16*j.val+16 ≤ 2048+16*i.val := by
  have h : i.val ≠ j.val := fun e => ne (Fin.ext e); omega

structure PacketState (α : Type) where
  reg : Option α := none       -- v[6:9]
  spill : Option α := none     -- this lane's private LDS slot
  staged : Option α := none
  output : Option α := none

/-- Replay packet instructions within a phase. Address/control words have no
packet effect; the complete encoding and phase boundary are checked separately. -/
private def packetStep (input gathered : Option α) (st : PacketState α) : List Nat → PacketState α
  | [0xdc5c8000,0x06040001] => {st with reg := input}
  | [0xd9be0800,0x00000602] => {st with spill := st.reg}
  | [0xd9fe0800,0x06000002] => {st with reg := st.spill}
  | [0xd9be0000,0x00000603] => {st with staged := st.reg}
  | [0xd9fe0000,0x06000000] => {st with reg := gathered}
  | [0xdc7c8000,0x00060600] => {st with output := st.reg}
  | _ => st

private def phase (ops : List (List Nat)) (x y : Option α) (st : PacketState α) :=
  ops.foldl (packetStep x y) st

def exchangeOutput (code : List Nat) (input initial scratch : Nat → α) (order : List (Fin 128)) (j : Nat) :=
  if code != blocks.flatten then none else
  if h : j < 128 then
    let before := fun i => phase (blocks.take 23) (some (input (off 0 i / 16))) none {}
    let r : Fin 128 := ⟨j,h⟩
    let y := scatter (off 1) (fun i => (before i).staged) (fun a => some (scratch a)) order (off 2 r)
    (phase (blocks.drop 24) none y (before r)).output
  else some (initial j)

theorem object_result (input old : Nat → α) (order : List (Fin 128)) (full : ∀ i, i ∈ order)
    (e : Execution (Fin 2) trace) (r : Fin 128) :
    scatter (off 1) (fun i => input (off 0 i)) old order (off 2 r) = input (16*r.val) ∧
    ∃ w, off 1 w = off 2 r ∧ e.complete (⟨w.val/64, by have := w.isLt; omega⟩ : Fin 2) 20 <
      e.issue (⟨r.val/64, by have := r.isLt; omega⟩ : Fin 2) 27 := by
  obtain ⟨_, _, _, _, binding, pub, _⟩ := object_checked
  have hs := funext (fun i => (binding i).1)
  have hp := funext (fun i => (binding i).2.1)
  have hg := funext (fun i => (binding i).2.2.1)
  rw [hs, hp, hg]
  have storage := exchange_checked.2.2.1
  obtain ⟨w, addr, _⟩ := storage.2 r
  exact ⟨scatter_read storage input old order full r, w, addr.symm, published_before_consume e pub _ _⟩

theorem exchange_final (input initial scratch : Nat → α) (order : List (Fin 128)) (full : ∀ i, i ∈ order)
    (e : Execution (Fin 2) trace) (j : Nat) : exchangeOutput objectWords input initial scratch order j =
    some (if j < 128 then input j else initial j) := by
  by_cases h : j < 128
  · simp only [exchangeOutput, object_checked.1, bne_self_eq_false, Bool.false_eq_true, if_false, dif_pos h, if_pos h]
    have val := (object_result (fun a => some (input (a/16))) (fun a => some (scratch a)) order full e ⟨j,h⟩).1
    change scatter (off 1) (fun i => some (input (off 0 i / 16))) _ order _ = some (input j)
    simpa [Nat.mul_comm 16] using val
  · simp [exchangeOutput, object_checked.1, h]
