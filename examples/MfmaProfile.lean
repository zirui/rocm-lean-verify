import ObjectWords
import RocmLeanVerify.Diagnostic

-- Kernarg pointer pair; byte strides 8 and 16. Load 8 bytes of A and B
-- (offsets 0/512), wait, signed i8 MFMA with zero C and modifiers, delay
-- for the accumulator dependency, store four consecutive i32 words, exit.
def mfmaWords (bOffset : Nat) : List Nat :=  [0xc00a0000,0,0x24020083,0x24000084,0xbf8cc07f,0xdc548000,0x02000001,
  0xdc548000+bOffset,0x04000001,0xbf8c0f70,0xd3d70002,0x02020902,0xbf800007,0xdc7c8000,0x00020200,0xbf810000]

def bOffset (code : List Nat) := (code[7]?.getD 0) % 4096

def main : IO UInt32 := do
  let off := bOffset objectWords
  let status ← RocmLeanVerify.checkWords entryPC objectWords (mfmaWords off)
  if status != 0 then return status
  if off != 512 then
    IO.eprintln s!"refuted: B load lane=0 pc={entryPC+28} expectedBytes=512 actualBytes={off}"
    return 21
  return 0
