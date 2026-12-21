import RocmLeanVerify.Copy
import CopyWords

namespace FP4Shuffle
open RocmLeanVerify.Copy

-- Two disjoint virtual allocations, not absolute addresses from one device run.
private def x := 2^40
private def y := 2^41

-- At entry+0xcc: pointer pairs, packed row width (low dword), row within tile,
-- tile-row and tile-column. The prefix/EXEC is reviewed separately.
private def live (width row nb kb : Nat) : Nat → Option Bits := fun i => do
  let v ← match i with
    | 0 => some (x % 2^32) | 1 => some (x / 2^32)
    | 2 => some (y % 2^32) | 3 => some (y / 2^32)
    | 6 => some width | 266 => some row | 268 => some nb | 269 => some kb
    | _ => none
  return .ofNat 32 v

-- Independent inverse layout: output is [M/16, N/32, 2, 16, 16 bytes],
-- input is [M, N bytes]. No machine-width arithmetic or lane ID in this spec.
private def source (m n dst : Nat) : Option Nat := do
  guard (n > 0 && n % 32 == 0 && y ≤ dst && dst+4 ≤ y+m*n && dst % 4 == 0)
  let d := dst-y; let tile := d/512
  let row := tile/(n/32)*16 + d%256/16
  let col := tile%(n/32)*32 + d/256%2*16 + d%16
  return x + row*n + col

private def checkLane (w : List Nat) (m n row nb kb : Nat) := do
  guard (row < 16 && nb*16+15 < m && kb*32+31 < n)
  let moves ← replay (live n row nb kb) w
  guard (moves.length == 8)
  return wrong (source m n) moves

-- All active lanes of a 16×32 tile; both 16-byte halves per row.
theorem small : (List.range 16).all (fun r => checkLane copyWords 16 32 r 0 0 == some none) = true := by decide +kernel

-- Each row supplies its four dwords in both contiguous half-tiles.
theorem small_coverage : ∀ row : Fin 16,
    (replay (live 32 row 0 0) copyWords).map (List.map Prod.fst) =
    some ((List.range 8).map fun j => y+(j/4)*256+row.val*16+(j%4)*4) := by decide +kernel

-- Not just the tile at the origin.
theorem interior : checkLane copyWords 32 96 13 1 2 = some none := by decide +kernel

-- Search the active lanes of tile zero; the first mismatch is not hard-coded in the search.
private def firstBad (n : Nat) := do
  let rows ← (List.range 16).mapM fun r => do
    let bad ← checkLane copyWords 16 n r 0 0
    return bad.map (r, ·)
  return rows.findSome? id

theorem wide : firstBad (2^32+32) = some (some (1, y+16, x+32)) ∧
    source 16 (2^32+32) (y+16) = some (x+2^32+32) := by decide +kernel

-- Change only the displacement of the second vector load: lane zero reads the
-- first half twice. All addresses still fit, but the second store has wrong data.
example : checkLane (copyWords.set 12 0xdc5c8000) 16 32 0 0 0 = some (some (y+256,x)) := by decide +kernel
example : checkLane (copyWords.set 12 0) 16 32 0 0 0 = none := by decide +kernel
example : checkLane (copyWords.dropLast) 16 32 0 0 0 = none := by decide +kernel
-- Store from address registers rather than loaded payload; never invent a source tag.
example : checkLane (copyWords.set 28 0x007f0808) 16 32 0 0 0 = none := by decide +kernel

end FP4Shuffle
