import Std

/-! A straight-line gfx950 transfer fragment. Offsets are bytes relative to two
aligned, disjoint allocations. v0 initially holds the local x ID; other VGPRs
are undefined. Only instruction forms with an explicit rule are accepted. -/
namespace RocmLeanVerify.Gfx950

/-- Evaluate address arithmetic on 32-bit VGPRs, then one waited dword copy.
The suffix loads from input+v1 into v1 and stores v1 to output+v0. -/
private def body (regs : Nat → Option (BitVec 32)) : List Nat → Option (Nat × Nat)
  | [0xbf8cc07f, 0xdc508000, 0x01000001, 0xbf8c0f70, 0xdc708000, 0x00020100, 0xbf810000] => do
    return ((← regs 1).toNat, (← regs 0).toNat)
  | w :: rest => do
    -- VOP2 e32: opcode, vdst, vsrc1, inline unsigned constant (0..64).
    let k := w % 512
    guard (128 ≤ k && k ≤ 192 && w / 0x20000 % 256 < 2)
    let x ← regs (w / 512 % 256)
    let y ← match w / 0x2000000 with
      | 21 => some (x ^^^ BitVec.ofNat 32 (k-128)) -- v_xor_b32
      | 18 => some (x <<< ((k-128) % 32))         -- v_lshlrev_b32
      | _ => none
    body (fun r => if r = w / 0x20000 % 256 then some y else regs r) rest
  | [] => none

/-- The leading SMEM instruction reads both base pointers from kernarg+0 into s[0:3]. -/
def offsets (code : List Nat) (localX : Nat) : Option (Nat × Nat) :=
  match code with
  | 0xc00a0000 :: 0 :: rest => body (fun r => if r = 0 then some (.ofNat 32 localX) else none) rest
  | _ => none

/-- One full wave, one initialized input tile and one dense output tile. -/
abbrev Checked (code : List Nat) (source : Fin 64 → Nat) :=
  ∀ i, source i < 64 ∧ offsets code i.val = some (4 * source i, 4 * i.val)

/-- Word memory after the issued stores retire, in any lane order. `none`
means an unsupported instruction, undefined register, or illegal access. -/
def run (code : List Nat) (input initial : Nat → α) : List (Fin 64) → Option (Nat → α)
  | [] => some initial
  | i :: rest => do
    let (src, dst) ← offsets code i.val
    guard (src % 4 == 0 && dst % 4 == 0 && src < 256 && dst < 256)
    let mem ← run code input initial rest
    return fun j => if j = dst / 4 then input (src / 4) else mem j

/-- Every modeled access succeeds. Only words of participating lanes change. -/
theorem run_checked (h : Checked code source) (input initial : Nat → α) (order : List (Fin 64)) :
    run code input initial order = some (fun j => if hj : j < 64 then
      if (⟨j,hj⟩ : Fin 64) ∈ order then input (source ⟨j,hj⟩) else initial j else initial j) := by
  induction order with
  | nil => simp [run]
  | cons i rest ih =>
    obtain ⟨bound,addr⟩ := h i
    have hs : source i * 4 < 256 := by omega
    have hd : i.val * 4 < 256 := by have := i.isLt; omega
    simp [run, addr, hs, hd, ih, Nat.mul_comm 4, guard]
    funext j
    by_cases eq : j = i.val
    · subst j; simp
    · by_cases hj : j < 64
      · have ne : (⟨j,hj⟩ : Fin 64) ≠ i := fun e => eq (congrArg Fin.val e)
        simp [hj, eq, ne]
      · simp [hj, eq]

end RocmLeanVerify.Gfx950
