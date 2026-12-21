import RocmLeanVerify
import RocmLeanVerify.Ingress
import RocmLeanVerify.Memory

/-! Full-wave dword load to VALU use. No intervening memory issues or control
flow. Forget unrelated arithmetic, never a clobber of the loaded register or
an early read. Row boundaries are reviewed against the bound entry. -/
namespace RocmLeanVerify.LoadUse

private def ordinary (a : Nat) := a<102 || (128≤a && a≤192) || a≥256

private def preserves (dest : Nat) (ready : Bool) (row : List Nat) := Id.run do
  let w :: ws := row | return false
  if let some op := Ingress.IntALU.decode w ws then
    return op.dst != dest && (ready || (op.a != 256+dest && op.b != 256+dest))
  match row with
  | [w] =>
    let a := w%512; let b := w/512%256; let vd := w/2^17%256
    if w &&& 0xfe01fe00 == 0x7e000200 then
      return vd != dest && ordinary a && (ready || a != 256+dest)
    if [0x102,0x11c,0x11e,0x124].contains (w/2^23) then
      return w/65536%128<102 && a%256<102 && (w/256%256<102 || (128≤w/256%256 && w/256%256≤192))
    if w/2^17==0x3ee3 then return a<101 && b<255 && (ready || (b != dest && b+1 != dest))
    return w/2^23==0x10f && w/65536%128<101 && w/65536%2==0 && w%256==106 && w/256%256<101
  | [w,arg] =>
    if w &&& 0xfe01ffff == 0x7e0002ff then return w/2^17%256 != dest -- literal move
    if w &&& 0xfe01ffff == 0x7e0002fa then -- DPP move, row_shr:8
      return w/2^17%256 != dest && arg/256==0xff0918 && (ready || arg%256 != dest)
    return w/256==0xd20800 && arg<2^27 && arg%512≥256 && arg%512<511 && arg/512%512==128 &&
      arg/2^18<101 && w%256<255 && w%256 != dest && w%256+1 != dest &&
      (ready || (arg%256 != dest && arg%256+1 != dest))
  | _ => return false

/-- Terminal MAX or FMAC consumes dest as both explicit sources. -/
def events (dest : Nat) (ready : Bool) : List (List Nat) → Option (List (Event Bool))
  | [[w]] => do
    guard (ready && (w/2^25==59 || w/2^25==11) && w%512==256+dest && w/512%256==dest)
    return [.other]
  | row :: rows => do
    if row == [0xbf8c0f70] then return .waitZero true :: (← events dest true rows)
    guard (preserves dest ready row)
    return .other :: (← events dest ready rows)
  | [] => none

def project (load : List Nat) (rows : List (List Nat)) : Option (List (Event Bool)) := do
  let dest ← Ingress.dwordDest load
  return .issue true :: (← events dest false rows)

-- Relate the machine's concrete little-endian VGPR value to reads-from.
-- The only initial register fact required is consistency with its address
-- tags; absent tags cannot be used to justify a later read value.
theorem retired_value (ps : List Ingress.PendingLoad) (init : Memory.Space → Nat → Option UInt8)
    (tags regs : Nat → Ingress.RF) (lane : Fin 64) (wave stamp reg addr : Nat) (value : UInt32)
    (holds : ∀ i l a, tags i l=some a → regs i l=(Memory.load32 init .global a).map UInt32.toNat)
    (tag : ps.foldl (Ingress.install some) tags reg lane.val=some addr)
    (backed : ∀ k : Fin 4, init .global (addr+k.val)=some (Memory.wordByte value k.val))
    (frame : ∀ w ∈ writes, ∀ k : Fin 4, Memory.Write.byte w .global (addr+k.val)=none) :
    ps.foldl (Ingress.install fun a => (Memory.load32 init .global a).map UInt32.toNat) regs reg lane.val=some value.toNat ∧
    ∀ observed, Memory.ReadsWord before writes init ⟨.global,addr,wave,lane,stamp⟩ observed ↔
      observed = fun k => Memory.wordByte value k.val := by
  refine ⟨?_,fun observed => Memory.immutable_word _ _ _ _ _ observed backed frame⟩
  rw [Ingress.install_sound ps _ tags regs holds reg lane.val addr tag,Memory.load_backed backed]; rfl

end RocmLeanVerify.LoadUse
