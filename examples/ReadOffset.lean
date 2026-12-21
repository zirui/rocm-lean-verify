import RocmLeanVerify.Offset

/-! Byte offset and SRD register group of the final raw buffer dword load in a
straight-line window, for one active lane. The SRD's identity/configuration
and the live-in column and predicate bit are reviewed premises. -/
namespace ReadOffset
open RocmLeanVerify

private abbrev Regs := Nat → Option Offset.Form

def replay (colReg col pred : Nat) (words : List Nat) : Option (Nat × Nat) :=
  go (fun i => if i == 256+colReg then some (.const col) else none) words
where
  go (regs : Regs) : List Nat → Option (Nat × Nat)
    | [] => none
    | w :: ws => do
      let forget := fun d i => if i == d then none else regs i
      if w/4096 == 0xe0501 then -- buffer_load_dword offen, immediate soffset zero
        let arg :: rest := ws | none
        guard (arg/2^21 == 0x400)
        if rest.isEmpty then
          let .const off ← regs (256+arg%256) | none
          return (4*(arg/65536%32), off+w%4096)
        return ← go (forget (256+arg/256%256)) rest
      if w/256 == 0xd10000 then -- v_cndmask_b32, known true for this lane
        let arg :: rest := ws | none
        guard (arg/2^18 == pred && pred%2==0 && pred<101 && arg%512≥256 && arg/512%512≥256)
        return ← go (fun i => if i==256+w%256 then regs (arg/512%512) else regs i) rest
      if w &&& 0xfe01ffff == 0x7e005881 then -- v_bfrev_b32 vD, 1
        return ← go (forget (256+w/2^17%256)) ws
      if w/2^23 == 0x102 || w &&& 0xff80ff00 == 0xbe800000 then
        -- Scalar arithmetic/moves cannot change the column. Reject predicate clobbers.
        let d := w/65536%128
        guard (d < 102 && d != pred && d != pred+1 && w%256 < 102 && (w/2^23 != 0x102 || w/256%256 < 102))
        return ← go (forget d) ws
      guard (w/2^25 == 18)
      go (← VMWindow.aluWith Offset.Form.const Offset.binary w [] regs) ws

end ReadOffset
