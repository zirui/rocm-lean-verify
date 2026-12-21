import RocmLeanVerify.Ingress
import RocmLeanVerify.WaveStore

namespace MaskProjection
open RocmLeanVerify

/-- WaveStore's `min exec count` in its saveexec branch is precisely the prefix
representation of the architectural bitwise intersection, not a general mask. -/
theorem prefix_and (a b i : Nat) :
    ((2^a-1) &&& (2^b-1)).testBit i = decide (i < min a b) := by
  simp [Nat.lt_min,Bool.and_comm]

private def sparse : Ingress.State where
  r i := if i==2 then some 5 else if i==3 then some 0 else none
  v i l := if i==0 then some l else if i==1 then some 99 else none

-- Disjoint lanes 0 and 2 write; restore the saved EXEC before inspecting all
-- lanes. A prefix-count approximation would overwrite lane 1 instead of 2.
example : (Ingress.runRows false (fun _ => none) 0 0 sparse
    [[0xbe842002],[0x7e020280],[0xbefe0104]]).any (fun (_,_,s) => s.exec == -1 &&
      (List.range 64).all fun i => s.v 1 i == some (if i==0 || i==2 then 0 else 99)) := by decide +kernel

-- The shift field is constrained even on a lane that will not write. Never
-- interpret 5..63 as ordinary shifts of a 64-bit address (ISA VOP3 520).
example : (WaveStore.walk #[0xd2080000,0x02110b00,0xbf810000] 0 0 none 3 0
    {r:=fun _ => some (.number 0),m:=fun _ => none,exec:=0}).isNone := by decide

#print axioms prefix_and
end MaskProjection
