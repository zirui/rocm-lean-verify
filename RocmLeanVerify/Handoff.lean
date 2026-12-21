import RocmLeanVerify

/-! One full-EXEC lane from an LDS producer to the first consumer. Values at the
window boundary and read-only global memory are inputs. No entry/CFG inference. -/
namespace RocmLeanVerify.Handoff

abbrev Regs := Nat → Option (BitVec 32)
inductive Op where
  | put (address dataReg : Nat) | get (address destReg : Nat)
  | event (e : Event Bool)
  deriving DecidableEq

def trace (ops : List Op) := ops.map fun op => match op with
  | .put .. | .get .. => Event.issue false
  | .event e => e

/-- Only fall-through instructions with known effects. `fullPair s` asserts
s[s:s+1] is all ones. A saveexec updates that fact for the saved pair. -/
def replay (regs : Regs) (fullPair : Nat → Bool) (ro : Nat → Option (BitVec 32)) :
    List Nat → Option (List Op)
  | [] => some []
  | w :: ws => do
    let next := fun op tail => List.cons op <$> tail
    match w with
    | 0xbf8cc07f => next (.event (.waitZero false)) (replay regs fullPair ro ws)
    | 0xbf8c0f70 => next (.event (.waitZero true)) (replay regs fullPair ro ws)
    | 0xbf8a0000 => next (.event .barrier) (replay regs fullPair ro ws)
    | 0xbf800000 => next (.event .other) (replay regs fullPair ro ws) -- s_nop 0
    | _ =>
      if w / 65536 == 0xd9be || w / 65536 == 0xd9fe then
        let lo :: rest := ws | none
        let a := (← regs (lo % 256)).toNat + w % 65536
        guard (w % 65536 == 0 || a < 2^32)
        if w / 65536 == 0xd9be then
          guard (lo / 256 ≤ 252)
          next (.put a (lo / 256)) (replay regs fullPair ro rest)
        else
          guard (lo / 256 % 65536 == 0 && lo / 2^24 ≤ 252 && rest.isEmpty)
          return [.get a (lo / 2^24)]
      else if w == 0xdc508000 then -- global_load_dword (vaddr pair, off); consume only after vmcnt(0)
        let lo :: 0xbf8c0f70 :: rest := ws | none
        guard (lo / 256 % 65536 == 0x7f00 && lo % 256 < 255 && lo < 2^32)
        let v := lo % 256
        let x ← ro ((← regs v).toNat + 2^32 * (← regs (v+1)).toNat)
        let tail ← replay (fun r => if r == lo / 2^24 then some x else regs r) fullPair ro rest
        return .event (.issue true) :: .event (.waitZero true) :: tail
      else if w / 2^25 == 19 && w % 512 == 208 then -- v_and_b32 -16, vsrc1
        let x := (← regs (w / 512 % 256)) &&& 0xfffffff0
        next (.event .other) (replay (fun r => if r == w / 2^17 % 256 then some x else regs r) fullPair ro ws)
      else if w / 65536 == 0x87fe && w % 256 == 126 && w / 256 % 256 < 101 && w / 256 % 2 == 0 then
        next (.event .other) (replay regs fullPair ro ws) -- full EXEC OR an SGPR pair is full
      else if w &&& 0xff80ff00 == 0xbe802000 then -- s_and_saveexec_b64, only full mask accepted
        let s := w % 256
        let d := w / 65536 % 128
        guard (s < 101 && d < 101 && s % 2 == 0 && d % 2 == 0 && fullPair s)
        next (.event .other) (replay regs (fun r => r == d || fullPair r) ro ws)
      else if w / 65536 == 0xbf88 then -- cbranch_execz falls through at full EXEC
        next (.event .other) (replay regs fullPair ro ws)
      else none

end RocmLeanVerify.Handoff
