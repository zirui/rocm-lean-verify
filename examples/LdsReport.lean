import Checks
import RocmLeanVerify.Lds

open Examples RocmLeanVerify

private def layoutCost (p : Plan 64) :=
  (b128Excess (fun l => p.putAt l / 16), b128Excess (fun l => p.getAt l / 16))

example : layoutCost fragment = (0, 4) ∧ layoutCost swizzled = (0, 0) := by decide +kernel

-- Reviewed byte-address registers v6/v7/v8 at the three DS sites of the pinned
-- Primus-Turbo Bytes16 entry, divided by 16. One full 16×16 tile, four waves.
private def waveCosts (slot : Nat → Nat) := (List.range 4).map fun w =>
  b128Excess fun l => slot (64*w + l.val)

def main (args : List String) : IO UInt32 := do
  IO.println "Advisory half-wave model; known MI355X mismatches. Zero is not a silicon guarantee."
  IO.println s!"fragment (put,get): original={layoutCost fragment} swizzled={layoutCost swizzled}"
  if args.isEmpty then return 0
  let [some pc, some pitch] := args.map String.toNat? | return 20
  IO.println s!"Bytes16: one full tile (16,16), batch=1, pitch={pitch} packets"
  for (off, kind, slot) in [ (0x270, "write", fun t => 16*pitch+t),
                             (0x278, "write", fun t => pitch*(t/16)+t%16),
                             (0x294, "read",  fun t => pitch*(t%16)+t/16) ] do
    IO.println s!"pc={pc+off} {kind} b128 model excess/wave={waveCosts slot}"
  return 0
