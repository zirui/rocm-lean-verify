import RocmLeanVerify.Ingress

open RocmLeanVerify.Ingress
private def empty : State := {r:=fun _ => none,v:=fun _ _ => none}
private def noArgs : RF := fun _ => none

-- Sign-extended -3, add 1, compare and branch back until zero. SCC from
-- signed CMPK is different from unsigned for sign-extended immediates.
example : (match execute noArgs (image [[0xb003fffd],[0xb7030001],[0xbf068003],[0xbf84fffd],[0xbf810000]]) 0 16 0 empty with
  | .halted 20 s _ => s.r 3==some 0 && s.scc==some true | _ => false : Bool) = true := by decide +kernel

-- A jump into the literal word is not a legal fetch. Fuel exhausted during a
-- finite prefix is not a fault; the self-branch separately has an infinite path.
example : (match execute noArgs (image [[0xbf820001],[0xbe8000ff,42],[0xbf810000]]) 0 4 0 empty with
  | .badPC 8 => true | _ => false : Bool) = true := by decide

theorem spins (fuel : Nat) : execute noArgs (image [[0xbf82ffff]]) 0 fuel 0 empty = .fuel 0 := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    change (match execute noArgs (image [[0xbf82ffff]]) 0 n 0 empty with
      | .halted p s es => Outcome.halted p s es | other => other) = Outcome.fuel 0
    rw [ih]

-- An unused third operand is not an extra source register, and 255 is
-- not a literal value when no literal dword is present.
example : (step noArgs 0 empty [0xd2850002,0x40605]).isNone ∧
    (step noArgs 0 empty [0xd1ff0002,0xff]).isNone ∧
    (step noArgs 0 {empty with readVM:=some (fun _ => none)} [0xd1e00203,0xff]).isNone := by decide +kernel

#print axioms spins
