import RocmLeanVerify.Ingress
open RocmLeanVerify.Ingress

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected scalar ALU oracle")
  let mut count := 0
  for line in (← IO.FS.readFile path).trim.splitOn "\n" do
    let [_,code,x,old,carry,y,flag] := line.splitOn "\t" | throw (IO.userError line)
    let some ws := (code.splitOn ",").mapM String.toNat? | throw (IO.userError line)
    let some [x,old,carry,y,flag] := [x,old,carry,y,flag].mapM String.toNat? | throw (IO.userError line)
    let r := fun i => match i with
      | 4 => some (old%2^32) | 5 => some (old/2^32) | 8 => some (x%2^32) | 9 => some (x/2^32) | _ => none
    let s : State := {r:=r, v:=fun _ _ => none,scc:=some (carry==1),exec:=0}
    let some (pc,none,t) := step (fun _ => none) 0 s ws | throw (IO.userError s!"rejected {line}")
    unless pc==4*ws.length && t.r 4==some (y%2^32) && t.r 5==some (y/2^32) && t.scc==some (flag==1) &&
        t.r 8==r 8 && t.r 9==r 9 && t.exec==0 do throw (IO.userError s!"mismatch {line}: {repr (t.r 4,t.r 5,t.scc)}")
    count := count+1
  unless count==3712 do throw (IO.userError "incomplete scalar oracle")
  IO.println s!"{count} SOP1/SOPC/SOPK steps, including SCC and untouched neighboring SGPRs"
  return 0

-- Taking a false CMOV neither destroys a known destination nor needs a known source.
example : ((step (fun _ => none) 0 {r:=fun i => if i==4 then some 37 else none, v:=fun _ _ => none,scc:=some false}
    [0xbe840208]).bind fun (_,_,s) => s.r 4) = some 37 := by decide +kernel
