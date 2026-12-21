import Std

/-! Provenance for one active lane in a straight-line gfx950 global copy window.
A loaded word is a source address, never an integer usable as an address operand.
This checks the mapping assuming completed loads, not their timing. -/
namespace RocmLeanVerify.Copy

abbrev Bits := BitVec 32
private abbrev Regs := Nat → Option (Bits ⊕ Nat)  -- SGPR n, VGPR 256+n
abbrev Moves := List (Nat × Nat)          -- (destination byte address, source byte address) per dword

private def put (r : Regs) (i : Nat) (x : Option (Bits ⊕ Nat)) : Regs :=
  fun j => if i == j then x else r j

private def bits (r : Regs) (i : Nat) : Option Bits := do
  if 128 ≤ i && i ≤ 192 then return .ofNat 32 (i-128)
  guard (i < 102 || (256 ≤ i && i < 512))
  let .inl x ← r i | none
  return x

private def pair (r : Regs) (i : Nat) : Option (BitVec 64) := do
  guard (i < 101 || (256 ≤ i && i < 511))
  return (← bits r (i+1)) ++ (← bits r i)

private def putPair (r : Regs) (i : Nat) (v : BitVec 64) :=
  put (put r i (some (.inl (v.truncate 32)))) (i+1) (some (.inl ((v >>> 32).truncate 32)))

private def run (r : Regs) : List Nat → Option Moves
  | [0xbf810000] => some []
  | w :: ws => do
    if w == 0xbf8cc07f || w == 0xbf8c0f71 then return ← run r ws
    let d := 256 + w / 2^17 % 256
    let a := w % 512
    let b := 256 + w / 512 % 256
    if w / 2^23 == 0x11c then -- s_lshl_b32
      let dst := w / 65536 % 128
      guard (dst < 102)
      let x ← bits r (w % 256); let k ← bits r (w / 256 % 256)
      return ← run (put r dst (some (.inl (x <<< (k.toNat % 32))))) ws
    if w / 2^25 == 18 || w / 2^25 == 17 then -- v_lshlrev_b32 / v_ashrrev_i32
      let k := (← bits r a).toNat % 32; let x ← bits r b
      let v := if w / 2^25 == 18 then x <<< k else x.sshiftRight k
      return ← run (put r d (some (.inl v))) ws
    if w / 2^25 == 63 then -- VOP1 mov_b32 / mov_b64
      match w / 512 % 256 with
      | 1 => return ← run (put r d (some (.inl (← bits r a)))) ws
      | 56 => guard (d < 511); return ← run (putPair r d (← pair r a)) ws
      | _ => none
    let arg :: rest := ws | none
    let op := w / 65536; let dst := 256 + w % 256
    if op == 0xd200 || op == 0xd208 || op == 0xd1e9 then
      guard (arg < 2^27)
      let i := arg % 512; let j := arg / 512 % 512; let k := arg / 2^18 % 512
      if op == 0xd1e9 then -- v_mad_i64_i32; scalar carry pair is no longer known
        let carry := w / 256 % 256
        guard (carry < 101 && carry % 2 == 0 && dst < 511)
        let x := (← bits r i).signExtend 64; let y := (← bits r j).signExtend 64
        let v := x*y + (← pair r k)
        return ← run (putPair (put (put r carry none) (carry+1) none) dst v) rest
      guard (w / 256 % 256 == 0)
      let shift := (← bits r j).toNat
      if op == 0xd200 then -- v_lshl_or_b32
        let v := ((← bits r i) <<< (shift % 32)) ||| (← bits r k)
        return ← run (put r dst (some (.inl v))) rest
      guard (dst < 511 && shift == 0) -- reviewed v_lshl_add_u64 unshifted form
      return ← run (putPair r dst ((← pair r i) + (← pair r k))) rest
    let load := w / 4096 == 0xdc5c8
    guard (load || w / 4096 == 0xdc7c8) -- global_{load,store}_dwordx4, nonnegative displacement
    guard (arg / 65536 % 256 == 127) -- off: address in VGPR pair
    let addr := ((← pair r (256 + arg % 256)) + BitVec.ofNat 64 (w % 4096)).toNat
    guard (addr % 4 == 0 && addr + 16 ≤ 2^64)
    let data := arg / 256 % 256; let dest := arg / 2^24
    if load then
      guard (data == 0 && dest ≤ 252)
      let r' := (List.range 4).foldl (fun t n => put t (256+dest+n) (some (.inr (addr+4*n)))) r
      return ← run r' rest
    guard (dest == 0 && data ≤ 252)
    let moves ← (List.range 4).mapM fun n => do
      let .inr src ← r (256+data+n) | none
      return (addr+4*n, src)
    return moves ++ (← run r rest)
  | [] => none

/-- Replay every word from a reviewed boundary through endpgm. Only loads, not
caller-provided live-ins, may introduce provenance tags. `none` means unknown. -/
def replay (live : Nat → Option Bits) (words : List Nat) : Option Moves :=
  run (fun i => (live i).map Sum.inl) words

/-- Independent specification maps output address to the required input address. -/
def wrong (source : Nat → Option Nat) (moves : Moves) :=
  moves.find? fun (dst, src) => source dst != some src

theorem wrong_iff (source : Nat → Option Nat) (moves : Moves) :
    wrong source moves = none ↔ ∀ p ∈ moves, source p.1 = some p.2 := by
  simp [wrong, List.find?_eq_none]

end RocmLeanVerify.Copy
