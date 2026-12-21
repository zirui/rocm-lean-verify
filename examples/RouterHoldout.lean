import HoldoutWords

namespace RouterHoldout

-- Bit-sliced replay of the 64-way source network for two distinct score levels.
-- One bit per expert: 1 is higher, 0 lower. Each mask records which wires swap.
private def leftMask (stride : Nat) : BitVec 64 := .ofNat 64 ((2^64-1)/(2^stride+1))

def picks (high : BitVec 64) : List Nat := Id.run do
  let mut keys := high
  let mut swaps : List (Nat × BitVec 64) := []
  for stage in List.range 6 do
    let desc := if stage == 5 then -1 else ~~~leftMask (2^(stage+1))
    for j in (List.range (stage+1)).reverse do
      let d := 2^j; let left := leftMask d
      let gt := keys &&& ~~~(keys >>> d) &&& left
      let swap := (gt ||| (gt <<< d)) ^^^ desc
      let peer := ((keys &&& left) <<< d) ||| ((keys >>> d) &&& left)
      keys := keys ^^^ ((keys ^^^ peer) &&& swap)
      swaps := (d,swap)::swaps
  return (List.range 6).map fun i => swaps.foldl (fun k (d,mask) => if mask.getLsbD k then k ^^^ d else k) i

theorem equal_scores : picks 0 = [32,33,35,34,38,39] := by decide +kernel

theorem sentinel : (picks (2^33-1)).all (· < 33) = true := by decide +kernel

-- Last scatter of the E=33 entry. v0 is the returned expert ID, s33 the
-- row start, and VCC guards the selected rank, not the expert ID. Only the
-- active rank's byte offset is returned, never a physical address.
def maskStore (id rowStart : BitVec 32) (rankEnabled : Bool) : List Nat → Option Nat
  | [0xd1fe0000,0x02084300,0x0000010e,0x7e020281,0xe0701000,0x80050300,0xe0701000,0x800c0100,0xbf810000] =>
    if rankEnabled then some (((id+rowStart) <<< 2).toNat) else none
  | _ => none

theorem scatter_witness : (picks 0).map (fun j => maskStore (.ofNat 32 j) 0 true routerTail) =
    [some 128,some 132,some 140,some 136,some 152,some 156] := by decide +kernel

-- V5 compatible firmware starts at +256; the software fallback reads the
-- same dwords into SGPRs starting at s2, drains LGKM and branches there.
def preload (pc dest : Nat) : List Nat → Option Nat
  | 0xbf8cc07f :: branch :: _ => if branch/65536 == 0xbf82 && pc+2+branch%65536 == 64 then some (dest-2) else none
  | w :: offset :: rest => do
    let words ← match w/0x40000 with
      | 0x3000 => some 1 | 0x3001 => some 2 | 0x3002 => some 4 | 0x3003 => some 8 | _ => none
    guard (w == 0xc0020000 + (Nat.log2 words)*0x40000 + 64*dest && offset == 4*(dest-2))
    preload (pc+2) (dest+words) rest
  | _ => none

theorem preload_paths : preload 0 2 adamPrefix = some adamCount ∧ preload 0 2 routerPrefix = some routerCount ∧
    (adamCount,routerCount) = (14,13) := by decide +kernel

end RouterHoldout
