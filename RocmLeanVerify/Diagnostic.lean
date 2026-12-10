import Std

namespace RocmLeanVerify

/-- Report the first mismatched encoding word (PC is an ELF virtual address). -/
def checkWords (pc : Nat) (actual expected : List Nat) : IO UInt32 := do
  if actual == expected then return 0
  let i := ((actual.zip expected).takeWhile (fun (a,b) => a == b)).length
  IO.eprintln s!"unsupported: pc={pc+4*i} expectedWord={expected[i]?} actualWord={actual[i]?}"
  return 20

end RocmLeanVerify
