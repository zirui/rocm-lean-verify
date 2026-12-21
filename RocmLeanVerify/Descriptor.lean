import Std

namespace RocmLeanVerify.Descriptor

abbrev Regs := Nat → Option (BitVec 32)

private def src (r : Regs) (i : Nat) : Option (BitVec 32) :=
  if i < 102 then r i else if 128 ≤ i && i ≤ 192 then some (.ofNat 32 (i-128))
  else if i == 193 then some (-1) else none

/-- Replay a *bound reaching-definition slice*, not an arbitrary sublist of an ELF.
    The binder must establish its live-ins, instruction boundaries and absence of clobbers.
    Terminal instructions set RAW word 3 and use that SRD for buffer_load_dwordx4 ... lds. -/
def length (r : Regs) (scc : Option Bool) : List Nat → Option Nat
  | [mov, config, load, args] => do
    guard (config == 0x20000 && load == 0xe05d1000)
    let base := (args / 65536 % 32) * 4
    guard ((args / 2^24 < 102 || args / 2^24 == 128) && args / 2^21 % 8 == 0 && args / 256 % 256 == 0 && base+3 < 102)
    guard (mov == 0xbe8000ff + (base+3)*65536) -- s_mov_b32 s[base+3], literal
    return (← r (base+2)).toNat
  | w :: rest => do
    let a ← src r (w % 256)
    let b ← src r (w / 256 % 256)
    if w / 65536 == 0xbf06 then length r (some (a == b)) rest -- s_cmp_eq_u32
    else
      let dst := w / 65536 % 128
      guard (dst < 102)
      let v : BitVec 32 ← match w / 0x800000 with
        | 0x103 => some (a-b)                                      -- sub_i32
        | 0x11c => some (a <<< (b.toNat % 32))                      -- lshl_b32
        | 0x124 => some (a*b)                                      -- mul_i32 (low)
        | 0x12c => some (BitVec.ofNat 32 (a.toNat*b.toNat / 2^32)) -- mul_hi_u32
        | 0x10a => scc.map (fun flag => if flag then a else b)     -- cselect_b32
        | _ => none
      -- Conservatively forget SCC: only an explicit compare may feed a select.
      length (fun i => if i == dst then some v else r i) none rest
  | [] => none

/-- Required interval is relative to the SRD base, in mathematical bytes. -/
def firstMissing (bytes start count : Nat) : Option Nat :=
  if count = 0 ∨ start+count ≤ bytes then none else some (max bytes start)

/-- `none`: unknown encoding/live-in; `some (n, none)`: covered; otherwise a byte witness. -/
def check (r : Regs) (words : List Nat) (start count : Nat) : Option (Nat × Option Nat) :=
  (length r none words).map fun n => (n, firstMissing n start count)

theorem covered : firstMissing n lo size = none ↔ ∀ b, lo ≤ b → b < lo+size → b < n := by
  unfold firstMissing; split
  · simp only [true_iff]; omega
  · simp only [reduceCtorEq, false_iff]; intro all
    have := all (max n lo) (by omega) (by omega); omega

theorem witness (h : firstMissing n lo size = some b) : lo ≤ b ∧ b < lo+size ∧ n ≤ b := by
  unfold firstMissing at h
  split at h
  · contradiction
  · cases h
    exact ⟨Nat.le_max_right .., by omega, Nat.le_max_left ..⟩

end RocmLeanVerify.Descriptor
