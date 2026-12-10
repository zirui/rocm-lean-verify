import RocmLeanVerify.Gfx950
import ObjectWords
import Source

open RocmLeanVerify.Gfx950

def main : IO UInt32 := do
  for i in List.finRange 64 do
    match decode objectWords i.val with
    | .error whereAt =>
      IO.eprintln s!"unsupported: lane={i} pc={entryPC+whereAt}"
      return 20
    | .ok (src,dst) =>
      if source i ≥ 64 || src != 4*source i || dst != 4*i.val then
        let read := src != 4*source i || source i ≥ 64
        let word := objectWords.length - (if read then 6 else 3)
        IO.eprintln s!"refuted: lane={i} pc={entryPC+4*word} expectedBytes={(4*source i,4*i.val)} actualBytes={(src,dst)}"
        return 21
  return 0
