import Std

/-! Register/selector decode shared by symbolic FP evaluation, concrete wave
semantics and pending-register hazard checks. Ordinary SGPR/VGPR pairs only. -/
namespace RocmLeanVerify.PackedOp

inductive Kind where | fma | mul | add deriving DecidableEq, Repr
structure Op where
  kind : Kind
  dst : Nat -- VGPR index
  sources : List Nat -- unified index: 0..101 SGPR or 256+VGPR
  selLo : Nat
  selHi : Nat
  negLo : Nat
  negHi : Nat

def decode (w lo : Nat) : Option Op := do
  guard (w%256≤254 && w/32768%2==0 && lo<2^32) -- no clamp
  let kind ← match w/65536 with
    | 0xd3b0 => some Kind.fma | 0xd3b1 => some .mul | 0xd3b2 => some .add | _ => none
  let a := lo%512; let b := lo/512%512; let c := lo/2^18%512
  guard (kind==.fma || c==0)
  let src := if kind==.fma then [a,b,c] else [a,b]
  let low := w/2048%8; let high := lo/2^27%4+4*(w/16384%2)
  guard (src.zipIdx.all fun (i,j) => (i%2==0 && (i<101 || (256≤i && i<511))) ||
    (i==242 && !low.testBit j && !high.testBit j)) -- inline 1.0, low word selected twice
  return ⟨kind,w%256,src,low,high,lo/2^29,w/256%8⟩

/-- Selected physical register and sign modifier for one component. -/
def Op.operands (op : Op) (high : Bool) := op.sources.zipIdx.map fun (s,i) =>
  (s + ((if high then op.selHi else op.selLo).testBit i).toNat,
   (if high then op.negHi else op.negLo).testBit i)

end RocmLeanVerify.PackedOp
