import RocmLeanVerify.Ingress

open RocmLeanVerify.Ingress

-- Two active lanes across the EXEC halves, a disabled lane and a non-destination.
-- Integer ALU in this fragment must not change VCC, SCC or EXEC.
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected integer cases.tsv")
  let mut count := 0
  for line in (← IO.FS.readFile path).trim.splitOn "\n" do
    let [_,_,code,a,b,y] := line.splitOn "\t" | throw (IO.userError line)
    let some words := (code.splitOn ",").mapM String.toNat? | throw (IO.userError line)
    let some [a,b,y] := [a,b,y].mapM String.toNat? | throw (IO.userError line)
    let s : State := {r:=fun _ => none, v:=fun i _ => if i==2 then some a else if i==4 then some b else some 23,
                      exec:=0x8000000000000001, vcc:=some true, scc:=some false}
    let some (pc,none,out) := step (fun _ => none) 0 s words | throw (IO.userError s!"unsupported {line}")
    unless out.v 6 0==some y && out.v 6 63==some y && out.v 6 1==some 23 && out.v 2 63==some a &&
        pc==4*words.length && out.exec==s.exec && out.vcc==s.vcc && out.scc==s.scc do throw (IO.userError line)
    count := count+1
  unless count==2214 do throw (IO.userError s!"wrong case count {count}")
  IO.println s!"{count} integer ALU steps checked"
  return 0

-- Source modifiers, omitted literals and extra nonzero SRC2 cannot fall through
-- to plain addition. The third check uses the full machine step.
example : (IntALU.decode 0xd1340106 [0x20902]).isNone ∧ (IntALU.decode 0x680c08ff []).isNone ∧
    (step (fun _ => none) 0 {r:=fun _ => none,v:=fun _ _ => none} [0xd1340006,0x60902]).isNone := by decide +kernel

#print axioms IntALU.renamed
