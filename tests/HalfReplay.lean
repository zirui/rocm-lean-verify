import RocmLeanVerify.Ingress
import BiasWords

open RocmLeanVerify.Ingress

private def value (w : List Nat) (dst : Nat) (reg : RF) (mode : BitVec 8) : Option (Option Nat) := do
  let s : State := {r:=fun _ => none,v:=fun i _ => reg i,fpMode:=some mode}
  let (_,_,out) ← step (fun _ => none) 0 s w
  return out.v dst 0

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected IEEE oracle")
  let [lo,hi] := halfFrameTail.take 2 | throw (IO.userError "missing widening pair")
  let some pk := halfFrameTail.find? (fun row => row.headD 0 /256 == 0xd26700) | throw (IO.userError "missing pack")
  unless pk==[0xd2670002,0x0002170a] do throw (IO.userError "unexpected pack operands")
  let mut nw := 0; let mut nn := 0
  for line in (← IO.FS.readFile path).trim.splitOn "\n" do
    let [kind,wx,wy] := line.splitOn "\t" | throw (IO.userError line)
    let some x := wx.toNat? | throw (IO.userError line)
    let expected := wy.toNat?
    if kind=="w" then
      let reg := fun i => if i==2 then some (x + 65536*(x ^^^ 0x8000)) else none
      unless value lo 10 reg 0xf0 == some expected && value hi 11 reg 0xf0 == some (expected.map (· ^^^ 0x80000000)) do
        throw (IO.userError line)
      nw := nw+1
    else
      let some y := expected | throw (IO.userError line)
      let reg := fun i => if i==10 then some x else if i==11 then some (x ^^^ 0x80000000) else none
      unless kind=="n" && value pk 2 reg 0xf0 == some (some (y+65536*(y ^^^ 0x8000))) do throw (IO.userError line)
      nn := nn+1
  unless nw==65536 && nn==190464 do throw (IO.userError "incomplete input")
  IO.println s!"{nw} half encodings in both source positions; {nn} RN midpoint/neighbor packs"
  return 0

-- Adjacent even/odd midpoints, a carry into the exponent, signed zero,
-- and excluded inputs exercise the BF16 path separately from IEEE half.
theorem bf_rounding : value [0xd2680003,0x00020b04] 3 (fun i => if i==4 then some 0x3f808000 else some 0xbf818000) 0xf0 = some (some 0xbf823f80) ∧
    RocmLeanVerify.Rounding.narrowBF 0x3fff8000 = some 0x4000 ∧
    RocmLeanVerify.Rounding.narrowBF 0x80000000 = some 0x8000 ∧
    RocmLeanVerify.Rounding.narrowBF 1 = none ∧ RocmLeanVerify.Rounding.narrowBF 0x7fc12345 = none := by decide +kernel

-- Flush and preserve settings differ only on the appropriate side of conversion.
example : RocmLeanVerify.Rounding.widen 1 false = some 0 ∧
    RocmLeanVerify.Rounding.widen 0x8001 true = some 0xb3800000 ∧
    RocmLeanVerify.Rounding.narrow 0xb3800000 false = some 0x8000 := by decide +kernel
