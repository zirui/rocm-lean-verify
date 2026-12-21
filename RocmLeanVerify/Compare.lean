import Std

/-! CDNA4 VOPC comparison relation, non-trapping mode. The low predicate
bits select less/equal/greater/unordered. No host float conversion is needed. -/
namespace RocmLeanVerify.Compare

def isClass (op : Nat) := 16 ≤ op && op < 22
def isFP (op : Nat) := isClass op || (32 ≤ op && op < 128)
def valid (op : Nat) := isFP op || (160 ≤ op && op < 256)
def writesExec (op : Nat) := if isClass op then op%2==1 else op.testBit 4

def width (op : Nat) := if isClass op then #[32,64,16][(op-16)/2]! else 16 <<< ((op/32-1)%4)

/-- IEEE class mask bit from §12.9. Distinguish both zero signs and the
signaling/quiet NaN bit even though numerical equality merges signed zeros. -/
def fpClass (w bits : Nat) := Id.run do
  let f := if w==16 then 10 else if w==32 then 23 else 52
  let magnitude := bits % 2^(w-1); let sign := bits.testBit (w-1)
  let inf := 2^(w-1) - 2^f
  if magnitude>inf then return (bits.testBit (f-1)).toNat
  if magnitude==inf then return if sign then 2 else 9
  if magnitude==0 then return if sign then 5 else 6
  if magnitude<2^f then return if sign then 4 else 7
  return if sign then 3 else 8

/-- No flags/traps. The class operation tests the actual bit pattern. The
numerical comparison optionally flushes subnormal inputs to signed zero. -/
def eval (op x y : Nat) (preserveDenorm : Bool) : Option Bool := do
  guard (valid op)
  let w := width op
  let a := x%2^w; let b := y%2^w
  if isClass op then return y.testBit (fpClass w a)
  let relation := Id.run do
    if isFP op then
      let ca := fpClass w a; let cb := fpClass w b
      if ca<2 || cb<2 then return 3
      let key := fun n c => Id.run do
        let mag : Nat := if !preserveDenorm && (c==4 || c==7) then 0 else n%2^(w-1)
        return if n.testBit (w-1) then -(mag : Int) else (mag : Int)
      let l := key a ca; let r := key b cb
      return if l<r then 0 else if l==r then 1 else 2
    let lt := if op.testBit 3 then a<b else (BitVec.ofNat w a).slt (.ofNat w b)
    return if lt then 0 else if a==b then 1 else 2
  return op.testBit relation

structure Fields where
  op : Nat
  dst : Nat -- VCC = 106, otherwise an ordinary SGPR pair
  a : Nat
  b : Nat
  selA : Option Nat := none
  selB : Option Nat := none

/-- SDWA source selection before the numerical predicate; sign extension here
is to a dword, not to the comparison format. The decoder rejects selector 7. -/
def select (word : Nat) : Option Nat → Nat
  | none => word
  | some m => Id.run do
    let sel := m%8
    let width := if sel<4 then 8 else if sel<6 then 16 else 32
    let off := if sel<4 then 8*sel else if sel==5 then 16 else 0
    let part := (word >>> off)%2^width
    return if m.testBit 3 && part.testBit (width-1) then part+2^32-2^width else part

/-- No abs/neg/clamp, GPR indexing, or SDWA selection on 64-bit compares. -/
def decode (w : Nat) (ws : List Nat) : Option Fields := do
  let base := w/2^25==0x3e
  guard (base || w/2^24==0xd0)
  let op := if base then w/2^17%256 else w/65536%256
  guard (valid op)
  let lo := ws.headD 0
  if base && w%512==249 then
    guard (ws.length==1 && lo<2^32 && width op≤32 && lo &&& 0x70700000 == 0)
    let sm := lo.testBit 15; let sd := lo/256%128
    guard ((sm && sd<101 && sd%2==0) || (!sm && sd==0))
    let ma := lo/65536%16; let mb := lo/2^24%16
    guard (ma%8<7 && mb%8<7 && (!isFP op || (ma<8 && mb<8)))
    let a := lo%256 + (if lo.testBit 23 then 0 else 256)
    let b := w/512%256 + (if lo.testBit 31 then 0 else 256)
    guard ((a<102 || a≥256) && (b<102 || b≥256) && (a≥256 || b≥256 || a==b))
    return ⟨op,if sm then sd else 106,a,b,some ma,some mb⟩
  let dst := if base then 106 else w%256
  let a := if base then w%512 else lo%512
  let b := if base then 256+w/512%256 else lo/512%512
  guard (if base then ws.length==(if a==255 then 1 else 0) else ws.length==1 && lo<2^18 && w/256%256==0)
  guard (dst%2==0 && (dst<101 || dst==106) && (!base || a != 255 || width op != 16 || lo<65536))
  let reg := fun i pair => (i<102 && (!pair || i%2==0)) || (256≤i && i+(if pair then 1 else 0)<512)
  let operand := fun i pair => reg i pair || (128≤i && i≤208)
  guard ((operand a (width op==64) || (base && a==255)) && operand b (width op==64 && !isClass op))
  return ⟨op,dst,a,b,none,none⟩

end RocmLeanVerify.Compare
