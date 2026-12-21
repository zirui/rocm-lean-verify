import RocmLeanVerify.Ingress
import Sop2Words

open RocmLeanVerify.Scalar

example : eval 0 0xffffffff 1 none = some (0,some true) ∧
    eval 2 0x7fffffff 1 none = some (0x80000000,some true) ∧
    eval 4 0 1 none = none ∧ eval 5 0 0 (some true) = some (0xffffffff,some true) ∧
    eval 42 0x80000000 1 none = some (0x7fffffff,some true) ∧ eval 41 0 0 none = none := by decide

private def replay (op a b carry : Nat) : Option (Nat × Option Bool) := do
  let [cmp,alu,select] ← probes.find? (fun t => (t[1]?.map (·/2^23%128)) == some op) | none
  let reg := fun i => match i with
    | 3 => some carry | 8 => some (a%2^32) | 9 => some (a/2^32) | 10 => some (b%2^32) | 11 => some (b/2^32) | _ => none
  let (_,_,s) ← RocmLeanVerify.Ingress.run (fun _ => none) 0 0 {r := reg,v := fun _ _ => none} [[cmp],[alu],[select]]
  let lo ← s.r 4
  let value ← if dst64 op then (s.r 5).map (fun hi => lo+2^32*hi) else pure lo
  guard (s.r 0 == s.scc.map Bool.toNat)
  return (value,s.scc)

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected a captured hardware TSV")
  let mut ok := 0; let mut skipped := 0; let mut tie := 0; let mut bad := 0
  let mut counts := Array.replicate 53 0
  let mut seen : Std.HashSet (Nat × Nat × Nat × Nat) := {}
  for line in (← IO.FS.readFile path).trim.splitOn "\n" do
    let some [op,a,b,carry,word,flag] := (line.splitOn "\t").mapM String.toNat? | throw (IO.userError line)
    unless integer op && carry<2 && flag<2 && !seen.contains (op,a,b,carry) do throw (IO.userError line)
    seen := seen.insert (op,a,b,carry)
    counts := counts.modify op (·+1)
    match replay op a b carry with
    | none =>
      let n := if dst64 op then 64 else 32
      unless 37≤op && op≤40 && b%n+(b/65536)%128>n do throw (IO.userError s!"unexpected refusal: {line}")
      skipped := skipped+1
    | some (v,f) =>
      if v==word && f==some (flag==1) then ok := ok+1
      else if (op==8 || op==9) && a%2^32==b%2^32 && v==word && f.isNone then tie := tie+1
      else bad := bad+1; IO.println s!"mismatch {line}, Lean {v} {f}"
  unless (List.range 53).all fun i => counts[i]! == (if integer i then 22 else 0) do throw (IO.userError "incomplete cases")
  IO.println s!"matched={ok} max_tie_value_only={tie} restricted={skipped} mismatched={bad}"
  return if bad==0 then 0 else 1
