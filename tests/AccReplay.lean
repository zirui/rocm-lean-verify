import AccWords
import RocmLeanVerify.Ingress

open RocmLeanVerify.Ingress

private def simulate (mask : Nat) (rows := accWords) := do
  let empty : State := {r:=fun _ => none,v:=fun i lane => if i==0 then some lane else none,acc:=some (fun _ _ => none)}
  let args := fun off => if off==0 then some (mask%2^32) else if off==4 then some (mask/2^32) else none
  let (pc,_,out) ← runRows false args 0 0 empty rows
  guard (pc==0x74 && out.exec == -1)
  return out

private def masks := [0,2^64-1,0x8000000000000001,0x55aaaa5533cccc33]

theorem transfers : ∀ mask ∈ masks, (simulate mask).any fun s => (List.finRange 64).all fun l =>
    let on := mask.testBit l.val; let x := 0x71230000+l.val
    s.v 2 l.val == some (if on then x else 0xabc00000+l.val) &&
    s.v 3 l.val == some (if on then x else 0xffffffff) && s.v 4 l.val == some (if on then x else 0) := by
  intro mask h; simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

-- Same-sized edit but a different AGPR source: a6 no longer inherits a3.
example : (simulate (2^64-1) (accWords.map fun row => if row==[0x7e0ca503] then [0x7e0ca506] else row)).any
    (fun s => s.v 4 0==some 0 && s.v 3 0==some 0x71230000) := by decide +kernel

-- An acc read writes an architectural destination. Reject WAW with an outstanding VM result.
example : (step (fun _ => none) 0
    {r:=fun _ => none, v:=fun _ _ => none, acc:=some (fun _ _ => some 9), vmQueue:=[⟨2,1,fun _ => some 0⟩]} [0xd3d84002,0x18000106]).isNone := by decide +kernel

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected acc results")
  let lines := (← IO.FS.readFile path).trim.splitOn "\n"
  unless lines.length==256 do throw (IO.userError "incomplete device result")
  for (mask,w) in masks.zipIdx do
    let some s := simulate mask | throw (IO.userError "unsupported probe")
    for lane in List.range 64 do
      let line := lines[64*w+lane]!
      let some [m,l,v,a,b] := (line.splitOn "\t").mapM String.toNat? | throw (IO.userError line)
      unless m==mask && l==lane && [s.v 2 l,s.v 3 l,s.v 4 l]==[some v,some a,some b] do throw (IO.userError line)
  IO.println "256 MI355X lanes agree on both AGPR reads and the masked VGPR destination"
  return 0

#print axioms transfers
